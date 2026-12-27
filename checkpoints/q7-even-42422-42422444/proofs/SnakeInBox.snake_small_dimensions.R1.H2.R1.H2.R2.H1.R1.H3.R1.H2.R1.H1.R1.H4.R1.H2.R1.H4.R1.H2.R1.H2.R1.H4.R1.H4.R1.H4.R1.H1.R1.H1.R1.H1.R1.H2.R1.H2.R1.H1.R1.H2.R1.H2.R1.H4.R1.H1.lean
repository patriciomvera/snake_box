import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s40147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 116557293273172) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 864791191127326774) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69825498701855) (lf 8560199052099731406856) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 4899086345) (lf 3440973) (lf 4899086345) (lf 4899086345)) (node (lf 26940786663461) (lf 7379517370382741323804) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 954873080219074632) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 6125057704176870785044) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 100064014286888) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323533) (lf 126451891126374) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902862) (lf 7674737329858134196246) (lf 16040902862) (lf 16040902862))) (node (node (lf 1269787) (lf 94567329103916) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 954857686116761644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 828747002958528520) (lf 1728707) (lf 1728707)) (node (lf 1941725) (lf 7305703380186586021930) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335429) (lf 3391789) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 1035951068926492768) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 8265096208204882935862) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818464) (lf 7453151215494289850380) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1400971) (lf 3440987) (lf 1400971) (lf 1400971)) (node (lf 10994736874783047434250) (lf 8265060165114212745244) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15638012101) (lf 8486457149184428113996) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 7674638249566820237332) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 100064618266635) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605737) (lf 116555346772008) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731147) (lf 936836691678330912) (lf 7449731147) (lf 7449731147)) (node (lf 1657385143260282928) (lf 891813892027105312) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 15944730714125) (lf 9060565044) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222563498) (lf 94566456688684) (lf 104466222563498) (lf 104466222563498)) (node (lf 1827027) (lf 8781370829800298774536) (lf 1827027) (lf 1827027)) (node (lf 3252619) (lf 8781695110963702595632) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 8053932043) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 100064014712886) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345375905) (lf 8560081960708442816524) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112711552966797) (lf 3408231) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532859376786243596) (lf 1008892086491807772) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 113813212455107) (lf 112158642618444) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500509225) (lf 7674755343157132083220) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161240211) (lf 94567328481320) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 8456699944) (lf 3691421747) (lf 3691421747)) (node (lf 5436465225) (lf 7305541231908302716936) (lf 5436465225) (lf 5436465225)) (node (lf 2023651) (lf 7231889378995314442276) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682645) (lf 100064618807350) (lf 121506840682645) (lf 121506840682645)) (node (lf 69823216672799) (lf 981894675969933364) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101239497) (lf 8560036922513145774088) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 1071984267011932264) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 85770363011100) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893181639) (lf 1008911878103760960) (lf 13893181639) (lf 13893181639)) (node (lf 15906709669) (lf 7231799298206673846292) (lf 15906709669) (lf 15906709669))) (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 109955995041832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386436) (lf 116556689244244) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 892973) (lf 8560009908611962896406) (lf 892973) (lf 892973))) (node (node (lf 954848892909928580) (lf 123151745089543) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578662) (lf 819749698637578284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229322191048) (lf 8191020976244990836744) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798647) (lf 7674638259462424887334) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595991) (lf 1035937874518523976) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421857) (lf 116556688949300) (lf 106115691421857) (lf 106115691421857)) (node (lf 990912328639266970) (lf 1044936277747367944) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463)))) (node (node (node (node (lf 548869) (lf 3227941) (lf 548869) (lf 548869)) (node (lf 4362346525) (lf 1008926172627337306) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 8043681236124437119030) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 8781695088973470040072) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 900799099506311300) (lf 3211601) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128487) (lf 8264961085922410414108) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512069) (lf 981894677983346760) (lf 13490512069) (lf 13490512069)) (node (lf 135805726957799) (lf 7305649324896429572116) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 3288473609) (lf 3506557) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 918844280247222312) (lf 11745452199) (lf 11745452199)) (node (lf 8117504253868195217548) (lf 666607519493423112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407076245678) (lf 8781587010278994346006) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10671595675) (lf 109960223064116) (lf 10671595675) (lf 10671595675)) (node (lf 12886417590) (lf 8486484153190006341676) (lf 12886417590) (lf 12886417590)) (node (lf 1744981) (lf 8191047997842755108872) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 7305793452179133595690) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335431) (lf 3522861) (lf 1335431) (lf 1335431)) (node (lf 1008894837821505680) (lf 123154362990688) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613893) (lf 954863185017077814) (lf 1613893) (lf 1613893)) (node (lf 15101321437) (lf 8781316788803793485836) (lf 15101321437) (lf 15101321437))) (node (node (lf 42334217805837) (lf 3162463) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 918820094346887196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399305) (lf 8265123241897275113548) (lf 14027399305) (lf 14027399305)) (node (lf 9076843046387410583718) (lf 999900282278887444) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 85764591550471) (lf 1204243) (lf 1204243)) (node (lf 4362477609) (lf 1035947767908483112) (lf 4362477609) (lf 4362477609)) (node (lf 14027448523) (lf 1044949470611832912) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 7305793446681575456800) (lf 958563) (lf 958563))) (node (node (lf 1279038238836817932) (lf 8053489675) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104465551409306) (lf 981884780365135924) (lf 104465551409306) (lf 104465551409306)) (node (lf 2023647) (lf 7231862342004387381256) (lf 2023647) (lf 2023647)) (node (lf 3326211) (lf 936856486981271620) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3309887) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 9060728952) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 8486421113790339317824) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181459523) (lf 936849886958714892) (lf 7181459523) (lf 7181459523))) (node (node (lf 7527046286980976582794) (lf 3228009) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 85769960898588) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 981901274113589332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030211084363) (lf 8781695095570539806740) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 29139004465171) (lf 9328558120) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 954857684640104492) (lf 12282388643) (lf 12282388643)) (node (lf 6510223437) (lf 5534689829625983565832) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 7305703376888051138596) (lf 1859763) (lf 1859763))) (node (node (lf 121506572181645) (lf 100064014286859) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 109959619084340) (lf 12953575599) (lf 12953575599)) (node (lf 50033349713947) (lf 7305676339897124077576) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 8560181070686570725444) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73735) (lf 3293511) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 7822194192156302082076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503843527) (lf 105561170198592) (lf 15503843527) (lf 15503843527)) (node (lf 129757943185572) (lf 8559964871516177481748) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1302667) (lf 3424627) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488437388) (lf 123151745187880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1008926171754922074) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 7305658333195195957270) (lf 15906480301) (lf 15906480301))) (node (node (lf 116558702747780) (lf 7113867275) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015777091751) (lf 8043681230626878980140) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322158224) (lf 5903633718300100444168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264583272) (lf 891813892429758502) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375596055) (lf 954875280248963148) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 119854821228596) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853197) (lf 7305793433487435923464) (lf 14832853197) (lf 14832853197)) (lf 3490073)))) (node (node (node (node (lf 548875) (lf 3260711) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 119854821228551) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570617411) (lf 900819989488533558) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195727) (lf 6051198665889813790732) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 109960827576452) (lf 3375445) (lf 109960827576452) (lf 109960827576452)) (node (lf 57727112224777) (lf 8043645193033766928412) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 1035937872572366920) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805324288167) (lf 7305658332095684329492) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 109959619084328) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898083468) (lf 747672312786239496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944145) (lf 7305793443383040573466) (lf 7449944145) (lf 7449944145))) (node (node (lf 14698127515) (lf 116557561364532) (lf 14698127515) (lf 14698127515)) (node (lf 1573049) (lf 8486511174787770613804) (lf 1573049) (lf 1573049)) (node (lf 12544308434414017740820) (lf 828750301493461000) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544365527102) (lf 855785096081817648) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3375413) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 126450951569419) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 981884782378696758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025113761) (lf 7231844329804901122060) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017453136398098442) (lf 3318163) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 954848890963263516) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 981896877409255500) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 7305793440084505690132) (lf 8121032807) (lf 8121032807))) (node (node (lf 10134659219) (lf 900805696441352220) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 123152416636968) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 5682227753418909384712) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 8560181050895361425440) (lf 974931) (lf 974931))) (node (node (lf 103914654638235) (lf 864791193073483830) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559213) (lf 100063611633716) (lf 12953559213) (lf 12953559213)) (node (lf 2023575) (lf 6272640657369000624136) (lf 2023575) (lf 2023575)) (node (lf 3514795) (lf 1044943977549987910) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 819740897712603164) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 954868681233039424) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 7674728317161321299980) (lf 1859747) (lf 1859747))) (node (node (lf 385035) (lf 3457387) (lf 385035) (lf 385035)) (node (lf 103915728511141) (lf 819749693805658152) (lf 103915728511141) (lf 103915728511141)) (node (lf 981897982089117834) (lf 1008922871877861460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176133265261609002) (lf 6125039690877872898070) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3556941829) (lf 105562176487464) (lf 3556941829) (lf 3556941829)) (node (lf 1387172460461703204) (lf 94566456131628) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 101553310987325458780586000) (lf 6124985639985762959368) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958549) (lf 1071957877390688292) (lf 958549) (lf 958549))) (node (node (lf 8117414157133615939724) (lf 105560230330379) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 864796144030826654) (lf 112157300195380) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765696388194831515674) (lf 7674638242969750470664) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 8560226107782356140102) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122439) (lf 3162443) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 774704905868115996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 8043699260418551283784) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 6125039689778361270292) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 3424633) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 8456142888) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 119855224012890) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735143) (lf 7674638250666331865110) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282159251) (lf 8456044555) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 7822338316140471222316) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933443) (lf 6493929528659879837704) (lf 5704933443) (lf 5704933443)) (node (lf 1040507) (lf 1044936279760633894) (lf 1040507) (lf 1040507))) (node (node (lf 12819112095) (lf 112157300195339) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171361) (lf 123153356161076) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101304989) (lf 8560172030501967134728) (lf 15101304989) (lf 15101304989)) (lf 3277083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 119855828156506) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 918834386655871030) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 828743704692031500) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 352267) (lf 3490133) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 109959619362888) (lf 128106595147913) (lf 128106595147913)) (node (lf 127008828350631) (lf 6494019607249497178132) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 3539327) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622125) (lf 112157300195368) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 666609718919331852) (lf 6376005711) (lf 6376005711)) (node (lf 7315529777) (lf 828753601639006240) (lf 7315529777) (lf 7315529777))) (node (node (lf 8043492070650799079562) (lf 123151745187851) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259563) (lf 1035922480349102124) (lf 12819259563) (lf 12819259563)) (node (lf 14832804037) (lf 7453205256490795139080) (lf 14832804037) (lf 14832804037)) (node (lf 3187075) (lf 1071957878195994672) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 126453166309478) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1008906380545622070) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890896033) (lf 7453232280287582666764) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 981870488727535644) (lf 59926403915789) (lf 59926403915789)) (node (lf 58829979623499) (lf 1035940071595622476) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500754985) (lf 7453376399873705295892) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403111059) (lf 1008892087498440732) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 126451891093544) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714439) (lf 6272523563778688778248) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 7305658340891777351716) (lf 811091) (lf 811091))) (node (node (lf 103914386186381) (lf 981884783385329718) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956087) (lf 105560230330420) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108007568218308758) (lf 7305658325498614562824) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211529) (lf 999913478834339920) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 981870486713860124) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 981890279936835648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638225061) (lf 6051207677487115059220) (lf 15638225061) (lf 15638225061))) (node (node (lf 647199) (lf 3375473) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 1008900880973791272) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 1035944470581657684) (lf 44535388921869) (lf 44535388921869)) (node (lf 893035) (lf 7231844335302459260950) (lf 893035) (lf 893035))) (node (node (lf 46732801122309) (lf 109960491499560) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 7231790284410349322248) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 8781695104366632828964) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 918844284206678088) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 1008922871206674484) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610245001371) (lf 882806691161735176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 8781695128555888640080) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 1035913683047710748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 918844283602698312) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808365607) (lf 7305631310497920057364) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695919) (lf 3539321) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1008906378532012072) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301381) (lf 1035951068054077536) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324327) (lf 1071957876451164182) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214780937) (lf 1008900880973791239) (lf 2214780937) (lf 2214780937)) (node (lf 135802505322647) (lf 918828890037256236) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698586323) (lf 7453160220494521352200) (lf 14698586323) (lf 14698586323)) (node (lf 208915397509228) (lf 7674737338654227218470) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14966579355) (lf 1035944471588290644) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695649) (lf 126452293746740) (lf 141300197695649) (lf 141300197695649)) (node (lf 8265136760400524181660) (lf 8191246156226359771144) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3440925))))) (node (node (node (node (node (lf 90117) (lf 3277089) (lf 90117) (lf 90117)) (node (lf 53328528793629) (lf 116556688949259) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595480224) (lf 864791192066850870) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69825364451407) (lf 8191291192222633558024) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 4899282953) (lf 3457357) (lf 4899282953) (lf 4899282953)) (node (lf 22542605918217) (lf 7527091322972686172188) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532530700077023240) (lf 954873080621727816) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 131407277777123) (lf 6272631656766815633428) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 981890277923356712) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 126452293779558) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902830) (lf 8191246163922941165590) (lf 16040902830) (lf 16040902830))) (node (node (lf 10404098780955983101962) (lf 94566456066059) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 954857687056285740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 7305604282303086018568) (lf 1728659) (lf 1728659)) (node (lf 1941693) (lf 8560081977201117233194) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1597573) (lf 3440941) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 123154362876000) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 8486457137089800208438) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 7674512144379207122956) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1663115) (lf 3473755) (lf 1663115) (lf 1663115)) (node (lf 11745468587) (lf 8486421093999130017820) (lf 11745468587) (lf 11745468587)) (node (lf 13490495625) (lf 954875278302806092) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266394310) (lf 891813891221798932) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027071633) (lf 109960223064075) (lf 14027071633) (lf 14027071633)) (node (lf 3288703017) (lf 116556286296104) (lf 3288703017) (lf 3288703017)) (node (lf 6375989319) (lf 114361558278224) (lf 6375989319) (lf 6375989319)) (node (lf 1657385142991847472) (lf 936849888300892192) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 18143888187405) (lf 7113965579) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222563482) (lf 900819985864507444) (lf 104466222563482) (lf 104466222563482)) (node (lf 1728711) (lf 6125057697579801018376) (lf 1728711) (lf 1728711)) (node (lf 3260675) (lf 1044939579503476798) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 9329115242) (lf 12013854883) (lf 12013854883)) (node (lf 14295834821) (lf 100064014827574) (lf 14295834821) (lf 14295834821)) (node (lf 9445746397716005126304) (lf 882806691430170636) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 6346382602072256233604) (lf 3424615) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1008892086894460956) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 112158642733132) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196222757367775272) (lf 8191291198819703324692) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7748434236364146507923) (lf 3489988615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 819749693805723692) (lf 3557187619) (lf 3557187619)) (node (lf 6510223439) (lf 7453115184498247565320) (lf 6510223439) (lf 6510223439)) (node (lf 2023635) (lf 7305676355290286866468) (lf 2023635) (lf 2023635))) (node (node (lf 103914654638221) (lf 100063611633675) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732417495893667069982) (lf 1008916274136809524) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15034122440) (lf 8781397851398063046664) (lf 15034122440) (lf 15034122440)) (node (lf 3195149) (lf 7305793463174249873470) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 774704901304713244) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486189767) (lf 1035933474525855808) (lf 127007486189767) (lf 127007486189767)) (node (lf 15637979301) (lf 7305586274501646270484) (lf 15637979301) (lf 15637979301))) (node (node (lf 1302673) (lf 3506545) (lf 1302673) (lf 1302673)) (node (lf 8707655931444491223180) (lf 112155286732840) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386380) (lf 8486511200076538052698) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315497005) (lf 7305649325995941199894) (lf 7315497005) (lf 7315497005))) (node (node (lf 116558702747794) (lf 123154362794024) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015777091763) (lf 8043645201829859950636) (lf 105015777091763) (lf 105015777091763)) (node (lf 8265082710607389065360) (lf 8559955857719852957704) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 8560081975002093977638) (lf 2023655) (lf 2023655))) (node (node (lf 4228112411) (lf 109960223457352) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1008926169741606964) (lf 106115691389105) (lf 106115691389105)) (node (lf 999919527894007962) (lf 1071957875511640072) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326231)))) (node (node (node (node (lf 548871) (lf 3162407) (lf 548871) (lf 548871)) (node (lf 6509830173) (lf 1035947770391609434) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 8265042165009354391606) (lf 4765294659) (lf 4765294659)) (node (lf 12913288357932668928030) (lf 5534689831825006821388) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 900799099506311300) (lf 3244369) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112241161) (lf 8486322014807327686684) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 981894678385999944) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777095) (lf 7674584206371291693076) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1035937872303685672) (lf 12819226795) (lf 12819226795)) (node (lf 8707800064226900869260) (lf 666607519896076296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407076245678) (lf 828753601236353050) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407194837147) (lf 112159246352436) (lf 120407194837147) (lf 120407194837147)) (node (lf 12886417590) (lf 981879283881033772) (lf 12886417590) (lf 12886417590)) (node (lf 46734814781461) (lf 6051252706886319079432) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902529118) (lf 7674737340853250474026) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079196) (lf 123153356161035) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 46734412128323) (lf 8265123229802647207990) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321425) (lf 5903633720499123699724) (lf 15101321425) (lf 15101321425))) (node (node (lf 80999653353768227677749252) (lf 3211615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 8486484170782192386124) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 1044936278552674324) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 85771235426332) (lf 1543675923) (lf 1543675923)) (node (lf 3288670225) (lf 119853881704488) (lf 3288670225) (lf 3288670225)) (node (lf 14027448519) (lf 1071984262918291560) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 7674728328156437577760) (lf 958547) (lf 958547))) (node (node (lf 1279039888305586188) (lf 9329115188) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581245) (lf 1008906378532012084) (lf 1581245) (lf 1581245)) (node (lf 1826967) (lf 7674584199774221926408) (lf 1826967) (lf 1826967)) (node (lf 3350935) (lf 1044942878038360132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 8456699915) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931077) (lf 918839884214009920) (lf 13758931077) (lf 13758931077)) (node (lf 7181459491) (lf 1044936278015803404) (lf 7181459491) (lf 7181459491))) (node (node (lf 7527046286980775231620) (lf 3359083) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 85770363551772) (lf 130303739125925) (lf 130303739125925)) (node (lf 927853687049044106) (lf 981901275053113428) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076801099) (lf 5903651740395191353366) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 46732801122323) (lf 100059182333959) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 981879282806980652) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 5682263782215928414216) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 6936696433977169445004) (lf 900825487650652224) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575583) (lf 954875276826345524) (lf 12953575583) (lf 12953575583)) (node (lf 12765696389844703002698) (lf 828759097586614280) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 8560226106682844512324) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 8043555121041219354652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 105561572851776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127558517031076) (lf 828747003763834900) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 126450682724392) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1035947769116541018) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999))) (node (node (lf 3691175955) (lf 9329000488) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091735) (lf 8265042159511796252716) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229187940496) (lf 6051207670890045292552) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583272) (lf 909828290939273254) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375858207) (lf 981896878281670732) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 119855223881780) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832853149) (lf 7453367386077380771848) (lf 14832853149) (lf 14832853149)) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 6510092321) (lf 119855828107354) (lf 6510092321) (lf 6510092321)) (node (lf 6644359235) (lf 7822338321638029361206) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195679) (lf 6124985642184786214924) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 57727649128457) (lf 864776897476165660) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614601) (lf 1035937873511891016) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608413863) (lf 7674593213570546450452) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 954875276826345512) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 891787500862357512) (lf 1695823) (lf 1695823)) (node (lf 7449944113) (lf 6125057710773940551712) (lf 7449944113) (lf 7449944113))) (node (node (lf 10671579283) (lf 119855827861556) (lf 10671579283) (lf 10671579283)) (node (lf 12819341483) (lf 1008900881645305900) (lf 12819341483) (lf 12819341483)) (node (lf 1531287650685190164) (lf 7010483398720960593928) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17248821441) (lf 936849889374634032) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 126453166194790) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 981884782781349942) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345490593) (lf 7305649320498383061004) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 112709673787525) (lf 3342687) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 954848891365916700) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 1008918473831350348) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274569) (lf 7453367392674450538516) (lf 7047274569) (lf 7047274569))) (node (node (lf 10403094675) (lf 900805696709787676) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 123153356161064) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 5903588682303826657288) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 8781541979780278698016) (lf 974899) (lf 974899))) (node (node (lf 121506840682651) (lf 900819990092513334) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953559197) (lf 100064014286900) (lf 12953559197) (lf 12953559197)) (node (lf 14967005383) (lf 6494001586253917896712) (lf 14967005383) (lf 14967005383)) (node (lf 3547567) (lf 1071965575314260038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 900805692213231644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56629748359235) (lf 954868682172563520) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007363) (lf 7674737324360576057356) (lf 15504007363) (lf 15504007363))) (node (node (lf 647179) (lf 3506539) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 900814488306286632) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1008922872817385556) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 6493974572352735019030) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5704687637) (lf 105562444922920) (lf 5704687637) (lf 5704687637)) (node (lf 1387172460461703188) (lf 7379517379178834346028) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 114912858317001) (lf 6493920521460625080328) (lf 114912858317001) (lf 114912858317001)) (node (lf 958517) (lf 7305793448880598712356) (lf 958517) (lf 958517))) (node (node (lf 8117414155484147122316) (lf 105562176946240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 112158239719476) (lf 1581121) (lf 1581121)) (node (lf 104576584825607806998102042) (lf 8560081958509419560968) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 8781587036667273412678) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 819740897712701468) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 8265060189303468556360) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616135) (lf 6493974571253223391252) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 900819985864507432) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 119855224127578) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 891813891356016662) (lf 7449927727) (lf 7449927727))) (node (node (lf 819742003734659206) (lf 864785690750451719) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 8043699245025388494892) (lf 105015642841239) (lf 105015642841239)) (node (lf 5704933395) (lf 828744803935240200) (lf 5704933395) (lf 5704933395)) (node (lf 1007723) (lf 1071957877524906022) (lf 1007723) (lf 1007723))) (node (node (lf 14966595743) (lf 112159515033676) (lf 14966595743) (lf 14966595743)) (node (lf 106115557105825) (lf 123153758814260) (lf 106115557105825) (lf 106115557105825)) (node (lf 14832804045) (lf 8781532959386884407304) (lf 14832804045) (lf 14832804045)) (lf 3326235)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 119855223881739) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 918834387595395126) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 7010429357724455305228) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 3539285) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 7822320292945868685340) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027399365) (lf 109959619477576) (lf 14027399365) (lf 14027399365)) (node (lf 135805726941383) (lf 828755799856988180) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715081) (lf 85770966892555) (lf 10805715081) (lf 10805715081)) (node (lf 3288719405) (lf 112158239719464) (lf 3288719405) (lf 3288719405)) (node (lf 7449747535) (lf 936825696159399948) (lf 7449747535) (lf 7449747535)) (node (lf 7047094321) (lf 828759099197227040) (lf 7047094321) (lf 7047094321))) (node (node (lf 1286173) (lf 123154631229492) (lf 1286173) (lf 1286173)) (node (lf 12819259547) (lf 1035922480751755308) (lf 12819259547) (lf 12819259547)) (node (lf 14832803989) (lf 7674566185375712411656) (lf 14832803989) (lf 14832803989)) (node (lf 3195139) (lf 7305793455477668479024) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 126452293746699) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 1035927977907241014) (lf 13758931139) (lf 13758931139)) (node (lf 17248821457) (lf 7305676342096147333132) (lf 17248821457) (lf 17248821457))) (node (node (lf 95118293049477) (lf 3490145) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786292772) (lf 981870489130188828) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 99739700883462732043010058) (lf 1035940072535146572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032777) (lf 7674737328758622568468) (lf 8121032777) (lf 8121032777))) (node (node (lf 12013723795) (lf 85769020735499) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 126452293746728) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040845519) (lf 6493884492663606050824) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 7674593222366639472676) (lf 811059) (lf 811059))) (node (node (lf 121506572230797) (lf 1008906381149601846) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823350956079) (lf 105561169854516) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843413) (lf 7453232278088559411208) (lf 1843413) (lf 1843413)) (node (lf 3227913) (lf 1044949475108126800) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 1008892084880736284) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736542807803314182) (lf 981890280339488832) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906660549) (lf 6124994653782087483412) (lf 15906660549) (lf 15906660549))) (node (node (lf 647215) (lf 3408241) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 94565113888808) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 1035944470984310868) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 7305631311597431685142) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108525670547) (lf 112159514787880) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912724066449) (lf 7305577260705321746440) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 828755801064947750) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846487) (lf 918844284475113544) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 1035944469373550644) (lf 175926222913568) (lf 175926222913568)) (node (lf 999920078253867210) (lf 891813890416492552) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211543))) (node (node (node (lf 2751537157) (lf 3342667) (lf 2751537157) (lf 2751537157)) (node (lf 1035927981061849222) (lf 85769020932124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 8043735289215570313288) (lf 57729796874309) (lf 57729796874309)) (node (lf 56631493189671) (lf 7674566191972782178324) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7600842271574581133446) (lf 3187075) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1035927976698888232) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323589) (lf 123153356243040) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076833839) (lf 7305766419586253045782) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214764553) (lf 1008900883591462956) (lf 2214764553) (lf 2214764553)) (node (lf 7010591510958326464662) (lf 918828890439909420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 8560181054193896308774) (lf 2105581) (lf 2105581))) (node (node (lf 12819095703) (lf 116555346771979) (lf 12819095703) (lf 12819095703)) (node (lf 141300197630113) (lf 8053932084) (lf 141300197630113) (lf 141300197630113)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (lf 3473693))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 6509830175) (lf 116557561708628) (lf 6509830175) (lf 6509830175)) (node (lf 9445602264933327044768) (lf 7527172402059630149686) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69825364451359) (lf 8560226073697495678984) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 79791760605864921497911300) (lf 3490125) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 7822239228152575868956) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077006856) (lf 8265123239698251857992) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108608643271) (lf 6493992585651732906004) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 105560230330408) (lf 12819243183) (lf 12819243183)) (node (lf 130305886822541) (lf 126452293894246) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 8560181045397803286550) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 85232590831888008332066826) (lf 100064618266676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 954857687458938924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569923) (lf 7453178234893030866952) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 1044936280029069354) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1138823) (lf 3457325) (lf 1138823) (lf 1138823)) (node (lf 123708011454609) (lf 123152416636939) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 954863183674900534) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 8191020978444014092300) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 918820093004709916) (lf 11611234467) (lf 11611234467)) (node (lf 128106595131529) (lf 954875279242330188) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394278) (lf 909828289731313684) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027202705) (lf 112159246352395) (lf 14027202705) (lf 14027202705)) (node (lf 4362477613) (lf 116556688949288) (lf 4362477613) (lf 4362477613)) (node (lf 7449731143) (lf 114361558327376) (lf 7449731143) (lf 7449731143)) (node (lf 1657384043480219696) (lf 1044936279357980704) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10477894764999764770828) (lf 9329000500) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 104466222497946) (lf 918834384642424884) (lf 104466222497946) (lf 104466222497946)) (node (lf 1728663) (lf 6493992579054663139336) (lf 1728663) (lf 1728663)) (node (lf 3285391) (lf 891820490707484740) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3244351) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 8456585227) (lf 15235080355) (lf 15235080355)) (node (lf 13490495621) (lf 900825485704495168) (lf 13490495621) (lf 13490495621)) (node (lf 1859683) (lf 891813890684928012) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 3457383) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 1035913683316555804) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 8265123246295321624660) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638257865) (lf 8560226080294565445652) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 9060122664) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 900814488306352172) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395977) (lf 7674476113383164837896) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 8560054952304818077732) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682637) (lf 100064887242806) (lf 121506840682637) (lf 121506840682637)) (node (lf 96114251527134608588390430) (lf 109958276907060) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1794139) (lf 828755799051681800) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8781587032269226901566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 6715389547731715719196) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503794375) (lf 1035933475465379904) (lf 15503794375) (lf 15503794375)) (node (lf 15906414757) (lf 7674521155976508391444) (lf 15906414757) (lf 15906414757))) (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486540) (lf 116553870114856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 1008926170412744794) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941709) (lf 7674584207470803320854) (lf 1941709) (lf 1941709))) (node (node (lf 116558232961156) (lf 126452897726504) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 864785693569187884) (lf 101717107957927) (lf 101717107957927)) (node (lf 941365585509941392) (lf 8781316786604770230280) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781943) (lf 855785095410728998) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 109960491892808) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 1035947767908483124) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305051) (lf 7305766411889671651336) (lf 15101305051) (lf 15101305051)) (lf 3408153)))) (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 35736342732817) (lf 119855827992666) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033730115) (lf 900819988146356278) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357382577569822) (lf 5682263784414951669772) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 109960357789828) (lf 3260753) (lf 109960357789828) (lf 109960357789828)) (node (lf 26940786647049) (lf 819740901202378780) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 1008916275747618888) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407277777063) (lf 6494001592850987663380) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 109958276907048) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132620) (lf 675614718748180488) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 936849887898239002) (lf 7449976913) (lf 7449976913))) (node (node (lf 10537361555) (lf 112159514787892) (lf 10537361555) (lf 10537361555)) (node (lf 1515702) (lf 981879284820557868) (lf 1515702) (lf 1515702)) (node (lf 1531287650685304900) (lf 6125039683181291503624) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 14093884496544902529086) (lf 8191291210914331230250) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079184) (lf 123154363039840) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 8486484158687564480566) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821471) (lf 7305586270103599759372) (lf 17248821471) (lf 17248821471))) (node (node (lf 81000833945388945089052676) (lf 3244383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 8486457122796149047324) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012041) (lf 981896876067078220) (lf 15638012041) (lf 15638012041)) (node (lf 9076870067985174806694) (lf 1071957876316946452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 85770967089180) (lf 1812111379) (lf 1812111379)) (node (lf 4362477585) (lf 119854821228584) (lf 4362477585) (lf 4362477585)) (node (lf 14966989007) (lf 5460866824533992112136) (lf 14966989007) (lf 14966989007)) (node (lf 1007735) (lf 8781532972581023940640) (lf 1007735) (lf 1007735))) (node (node (lf 88521223397525) (lf 9060728884) (lf 88521223397525) (lf 88521223397525)) (node (lf 1548461) (lf 1035927976698888244) (lf 1548461) (lf 1548461)) (node (lf 2023623) (lf 8560027915313891016712) (lf 2023623) (lf 2023623)) (node (lf 3449251) (lf 1071964475802632260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 9329164408) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 918839885153534016) (lf 14295801989) (lf 14295801989)) (node (lf 1892579) (lf 1071957875780075532) (lf 1892579) (lf 1892579))) (node (node (lf 253969) (lf 3391851) (lf 253969) (lf 253969)) (node (lf 103915460059277) (lf 85770363666460) (lf 103915460059277) (lf 103915460059277)) (node (lf 981897982156300426) (lf 981901275455766612) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030076604459) (lf 7305604289999667413014) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3557007381) (lf 100064618266664) (lf 3557007381) (lf 3557007381)) (node (lf 1466531) (lf 94565113954348) (lf 1466531) (lf 1466531)) (node (lf 5436416017) (lf 5903624711100845686792) (lf 5436416017) (lf 5436416017)) (node (lf 135255098540210) (lf 8781442902787499622436) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8117288054694580748428) (lf 981890277923356679) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819292335) (lf 981896874993221684) (lf 12819292335) (lf 12819292335)) (node (lf 12765696389844703002650) (lf 7231916385199915925512) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 7674755370644922777670) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3424585) (lf 319495) (lf 319495)) (node (lf 88859811120682653817520134) (lf 8264916049926136627228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 105561572966464) (lf 1646665) (lf 1646665)) (node (lf 129757540286628) (lf 7305604288900155785236) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1695883) (lf 3375481) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 7113965608) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 1035947769519194202) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960551) (lf 8191102048734865047574) (lf 7449960551) (lf 7449960551))) (node (node (lf 3691241495) (lf 9060679720) (lf 3691241495) (lf 3691241495)) (node (lf 135802505339063) (lf 900814490588217388) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 6124994647185017716744) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 936849888703545382) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805829787) (lf 1008918475777507404) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744801) (lf 1035951066443415604) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305045) (lf 7674728314962298044424) (lf 15101305045) (lf 15101305045)) (lf 3195163)))) (node (node (node (node (lf 548883) (lf 3326247) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 119854821228555) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 8043699250522946633782) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 6272559594774731063308) (lf 14967070927) (lf 14967070927))) (node (node (lf 106507) (lf 3424597) (lf 106507) (lf 106507)) (node (lf 10920940888539839889416) (lf 864776898415689756) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15638012103) (lf 1035937873914544200) (lf 15638012103) (lf 15638012103)) (node (lf 131407143526599) (lf 8191102047635353419796) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 981896874993221672) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 909801899371872264) (lf 5436465227) (lf 5436465227)) (node (lf 7449747505) (lf 6493992592248802672672) (lf 7449747505) (lf 7449747505))) (node (node (lf 14698143899) (lf 119856096297012) (lf 14698143899) (lf 14698143899)) (node (lf 12819341467) (lf 1008900882584829996) (lf 12819341467) (lf 12819341467)) (node (lf 14295916741) (lf 7231844327605877866504) (lf 14295916741) (lf 14295916741)) (node (lf 17248813248) (lf 999900284157935664) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 126452897874022) (lf 2885984291) (lf 2885984291)) (node (lf 11953868503918561476612) (lf 1008906379203444790) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101305041) (lf 8560027917512914272268) (lf 15101305041) (lf 15101305041))) (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 8486484144393913319452) (lf 59926672416805) (lf 59926672416805)) (node (lf 58829174317131) (lf 1008918474770874444) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047274537) (lf 7674728321559367811092) (lf 7047274537) (lf 7047274537))) (node (node (lf 12013707411) (lf 954848891969896476) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 123153758814248) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 6051162634893771505672) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 6494001601647080685604) (lf 1007699) (lf 1007699))) (node (node (lf 86322065875085) (lf 900819990360948790) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 981890277923356724) (lf 12684992669) (lf 12684992669)) (node (lf 14161600663) (lf 828753600028393480) (lf 14161600663) (lf 14161600663)) (node (lf 3383707) (lf 936859785516154954) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 10773096719422698307588) (lf 918820090991149084) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630151028807) (lf 954868682575216704) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 8781695091172493295628) (lf 15504007331) (lf 15504007331))) (node (node (lf 385031) (lf 3539307) (lf 385031) (lf 385031)) (node (lf 130304007577765) (lf 918828887084204072) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 1008922873220038740) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288167125515646877738) (lf 828750302432985110) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 29139004465157) (lf 109960223064104) (lf 29139004465157) (lf 29139004465157)) (node (lf 11363716796102272647188) (lf 7527091331768779194412) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085573325) (lf 828743704423596040) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 7674728330355460833316) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615890572) (lf 105562176995392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356162593) (lf 112158642372660) (lf 35738356162593) (lf 35738356162593)) (node (lf 121510733439131) (lf 8781442887394336833544) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293455) (lf 8191291228506517274698) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3244363) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 900805692213329948) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 918844282260521032) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 828750302298767380) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433759) (lf 3473785) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 918834384642424872) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 1035951066711900256) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 936849887629803542) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214780949) (lf 900814492534374444) (lf 2214780949) (lf 2214780949)) (node (lf 100617327796375) (lf 8265060173910305767468) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586579) (lf 7231799291609604079624) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 7305793449980110340134) (lf 1007707) (lf 1007707))) (node (node (lf 10671579287) (lf 112159246712908) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 126450951569460) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832803997) (lf 7453376393276635529224) (lf 14832803997) (lf 14832803997)) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 119856096591962) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 918834387998048310) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155211) (lf 3359067) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 900805694495195164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 8043735291414593568844) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805726941351) (lf 828759098391920660) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 9060024331) (lf 11879456905) (lf 11879456905)) (node (lf 3288719401) (lf 112158642372648) (lf 3288719401) (lf 3288719401)) (node (lf 5302214727) (lf 936825696562053132) (lf 5302214727) (lf 5302214727)) (node (lf 1657385143260479568) (lf 7231916398394055458848) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 18143888236565) (lf 126452897726516) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819194011) (lf 94566053920812) (lf 12819194011) (lf 12819194011)) (node (lf 14295802005) (lf 8191075019440519381000) (lf 14295802005) (lf 14295802005)) (node (lf 3219847) (lf 7674728336952530599984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 126453166358630) (lf 12013838499) (lf 12013838499)) (node (lf 14295802051) (lf 1035927978309894198) (lf 14295802051) (lf 14295802051)) (node (lf 15101206689) (lf 8560054939110678544396) (lf 15101206689) (lf 15101206689))) (node (node (lf 112710479093893) (lf 3514795) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532859376786292748) (lf 8486511165991677591580) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 99740291179273090748661770) (lf 1035940072937799756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032745) (lf 8191246162823429537812) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161207443) (lf 85770967646236) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 8053932072) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125297862) (lf 828739306377019400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 8560036937906308562980) (lf 679987) (lf 679987))) (node (node (lf 88521223348365) (lf 100062672109579) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956063) (lf 918844280247222324) (lf 69823350956063) (lf 69823350956063)) (node (lf 1745097) (lf 7674593206973476683784) (lf 1745097) (lf 1745097)) (node (lf 3260681) (lf 1071971072872398928) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 85769020833820) (lf 1368103) (lf 1368103)) (node (lf 12027736546106405347334) (lf 1008911876761583680) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15235326117) (lf 6493929535256949604372) (lf 15235326117) (lf 15235326117))) (node (node (lf 81605370723245044590002182) (lf 3441009) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 94566053412904) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 116556286476372) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 7674566193072293806102) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525670533) (lf 116557292929064) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 819749697295401004) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556881) (lf 7453151213295266594824) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800679) (lf 828759099599880230) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128799) (lf 954873081225707592) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421881) (lf 116555346772020) (lf 106115691421881) (lf 106115691421881)) (node (lf 999920078253867162) (lf 909828288926007304) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227927))) (node (node (node (lf 4899020805) (lf 3375437) (lf 4899020805) (lf 4899020805)) (node (lf 1035927981531652230) (lf 85769960456220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 8265096218100487585864) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 8191075026037589147668) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 100062672109608) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 123153758896224) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 7305793441184017317910) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 153933775552532) (lf 94565113888779) (lf 153933775552532) (lf 153933775552532)) (node (lf 9076653869361651925158) (lf 8043735273822407524396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916691) (lf 8191029983444245594120) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 8781587019075087368230) (lf 2105565) (lf 2105565))) (node (node (lf 14966579351) (lf 116557561544788) (lf 14966579351) (lf 14966579351)) (node (lf 7121298999747529801888) (lf 8456585268) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69825498701915) (lf 8781541966586139164680) (lf 69825498701915) (lf 69825498701915)) (lf 3490077))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 53330676293663) (lf 1008926172358901850) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602263833815416992) (lf 7822320307239519846454) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12913153249393756454942) (lf 8781587002582412951560) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 79174032212100) (lf 3178833) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663433) (lf 8043600157037493141532) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 981894677043822664) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608643239) (lf 828752501322055700) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 2214731785) (lf 3473789) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 105561169854504) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132676) (lf 8456700010) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040706222) (lf 8560226081394077073430) (lf 16040706222) (lf 16040706222))) (node (node (lf 10404368998033136959498) (lf 105562176487476) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12886417590) (lf 8265123224305089069100) (lf 12886417590) (lf 12886417590)) (node (lf 14698569875) (lf 7674539163777948139528) (lf 14698569875) (lf 14698569875)) (node (lf 140753327849660) (lf 1071957877793341482) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 1204359) (lf 3506477) (lf 1204359) (lf 1204359)) (node (lf 864779649745649808) (lf 123153356161031) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 954863184614424630) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556703776) (lf 8559955859918876213260) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 42334217707533) (lf 3539291) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452195) (lf 918820093944234012) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 954875279644983372) (lf 15638077641) (lf 15638077641)) (node (lf 8781695141208057757862) (lf 936849887495585812) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7674638256168252833928) (lf 123154362793995) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288702993) (lf 1008926169741606952) (lf 3288702993) (lf 3288702993)) (node (lf 7449862223) (lf 127555697860712) (lf 7449862223) (lf 7449862223)) (node (lf 974965) (lf 1071957877122252832) (lf 974965) (lf 974965))) (node (node (lf 1279039888305635348) (lf 9060679732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103366039781530) (lf 954863182198259764) (lf 103366039781530) (lf 103366039781530)) (node (lf 1827015) (lf 828752500516749320) (lf 1827015) (lf 1827015)) (node (lf 3318163) (lf 909834889216999492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3277119) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 8456699911) (lf 12013887651) (lf 12013887651)) (node (lf 14295867589) (lf 900825486644019264) (lf 14295867589) (lf 14295867589)) (node (lf 7181492323) (lf 909828289194442764) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 1035913684256079900) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416439491) (lf 8486484175180238897236) (lf 120410416439491) (lf 120410416439491)) (node (lf 15638249672) (lf 8560289130689348747284) (lf 15638249672) (lf 15638249672))) (node (node (lf 3556941843) (lf 3489988619) (lf 3556941843) (lf 3556941843)) (node (lf 1499315) (lf 918828887084269612) (lf 1499315) (lf 1499315)) (node (lf 5436448841) (lf 8559919828922833928200) (lf 5436448841) (lf 5436448841)) (node (lf 1859795) (lf 828759099465662500) (lf 1859795) (lf 1859795))) (node (node (lf 103914386137229) (lf 100064618856502) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 109959216431156) (lf 12953575607) (lf 12953575607)) (node (lf 52232909840411) (lf 7231889363602151653384) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7674737355146901635140) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 7527046286976412385308) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503777987) (lf 1035933475868033088) (lf 15503777987) (lf 15503777987)) (node (lf 129757943185604) (lf 8191029990041315360788) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 1695889) (lf 3391859) (lf 1695889) (lf 1695889)) (node (lf 8707709974640019669132) (lf 119852807651368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531337228) (lf 1008926171352268890) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941677) (lf 828753600967917590) (lf 1941677) (lf 1941677))) (node (node (lf 954848892909928580) (lf 126453166161960) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 864785694508711980) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322190992) (lf 5682272789415183171592) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023607) (lf 882806693175001126) (lf 2023607) (lf 2023607))) (node (node (lf 4228112407) (lf 109960223506504) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744825) (lf 119853881704500) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832853205) (lf 7674701293364533772296) (lf 14832853205) (lf 14832853205)) (lf 3424537)))) (node (node (node (node (lf 286731) (lf 3227943) (lf 286731) (lf 286731)) (node (lf 53328528777233) (lf 119853881704459) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 900819989085880374) (lf 5033746499) (lf 5033746499)) (node (lf 15101321435) (lf 5903624713299868942348) (lf 15101321435) (lf 15101321435))) (node (node (lf 109960827576454) (lf 3342673) (lf 109960827576454) (lf 109960827576454)) (node (lf 57727649128485) (lf 819740902141902876) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027399367) (lf 1008916276150272072) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288199) (lf 828753600833699860) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 109959216431144) (lf 12819226791) (lf 12819226791)) (node (lf 8707854107422429315212) (lf 675614719150833672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976881) (lf 1044936278955327514) (lf 7449976881) (lf 7449976881))) (node (node (lf 120407060603027) (lf 116557292929076) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886417590) (lf 981879285223211052) (lf 12886417590) (lf 12886417590)) (node (lf 1531287650685304852) (lf 6493974564656153624584) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 14093884496544902398014) (lf 8781695107665167712298) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 1008911880453062800) (lf 123154631475296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 46734412128261) (lf 981884781439172662) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321377) (lf 7674521151578461880332) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000834017446539126980612) (lf 3277151) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 954848890023739420) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560226109437932765320) (lf 981896877006602316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 7305766418486741418004) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 85771235524636) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 119855223881768) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040730831) (lf 5534653800828964536328) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 7674737335355692335136) (lf 974947) (lf 974947))) (node (node (lf 88521223397517) (lf 8456142859) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548445) (lf 100062672109620) (lf 1548445) (lf 1548445)) (node (lf 1630359) (lf 8781388844198808289288) (lf 1630359) (lf 1630359)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338083) (lf 85765396955164) (lf 29140078338083) (lf 29140078338083)) (node (lf 7822338331541218279556) (lf 918839885556187200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 7305793435686459179020) (lf 1859779) (lf 1859779))) (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 94561490010152) (lf 130303739125901) (lf 130303739125901)) (node (lf 981896882577490058) (lf 8486511196778003169364) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176133265261609034) (lf 6051252714582900473878) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5704491029) (lf 100059182333963) (lf 5704491029) (lf 5704491029)) (node (lf 1466515) (lf 94566053478444) (lf 1466515) (lf 1466515)) (node (lf 6510223377) (lf 6051198663690790535176) (lf 6510223377) (lf 6510223377)) (node (lf 991349) (lf 1044936279626416164) (lf 991349) (lf 991349))) (node (node (lf 8117414157133615939732) (lf 1035933476472012864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292319) (lf 1008918473160097844) (lf 12819292319) (lf 12819292319)) (node (lf 12765696389844702937114) (lf 7305703361494888349704) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 8191264204709729747014) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3457353) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 774704904928591900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 7822338331533634011208) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757942939812) (lf 6051252713483388846100) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1302663) (lf 3408249) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 8053489704) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849541) (lf 119854821359706) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735147) (lf 7305703369191469744150) (lf 8523735147) (lf 8523735147))) (node (node (lf 10256632915856606773254) (lf 9329115176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 900814491527741484) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107603027) (lf 6272568599774962565128) (lf 6107603027) (lf 6107603027)) (node (lf 206716307144808) (lf 999900283486847014) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10805829783) (lf 1035940073810214988) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 123152416636980) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305037) (lf 8191237149027105013768) (lf 15101305037) (lf 15101305037)) (lf 3244315)))) (node (node (node (node (lf 548899) (lf 3457321) (lf 548899) (lf 548899)) (node (lf 87046201075363972919820304) (lf 119856096542810) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 8265060179407863906358) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 6493920523659648335884) (lf 14967070879) (lf 14967070879))) (node (node (lf 221195) (lf 3473749) (lf 221195) (lf 221195)) (node (lf 10920940892388331913224) (lf 864776898818342940) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13490512009) (lf 109959216709704) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526567) (lf 8560036929110215540756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 26941189365801) (lf 1008918473160097832) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465223) (lf 666609718516678668) (lf 5436465223) (lf 5436465223)) (node (lf 7315726417) (lf 6494001599448057430048) (lf 7315726417) (lf 7315726417))) (node (node (lf 14698111123) (lf 123151745187847) (lf 14698111123) (lf 14698111123)) (node (lf 12684976283) (lf 1008900882987483180) (lf 12684976283) (lf 12684976283)) (node (lf 14295916693) (lf 7305631303900850290696) (lf 14295916693) (lf 14295916693)) (node (lf 3162371) (lf 1044936280431722544) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 126451891093515) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 1008906380142968886) (lf 13490495683) (lf 13490495683)) (node (lf 15101304993) (lf 828753600296828940) (lf 15101304993) (lf 15101304993))) (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416781) (lf 981870487788011548) (lf 59926672416781) (lf 59926672416781)) (node (lf 50032947060803) (lf 1008918475173527628) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755017) (lf 8560172037099036901396) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161191059) (lf 954848892238331932) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961004) (lf 126450951569448) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966972615) (lf 6124949611188743929864) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 828753601907441700) (lf 1007667) (lf 1007667))) (node (node (lf 121506572230805) (lf 954863185621057590) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 1008911876090232884) (lf 1564735) (lf 1564735)) (node (lf 14966907031) (lf 7231871349203642138632) (lf 14966907031) (lf 14966907031)) (node (lf 3178761) (lf 1044946176573243466) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 954848888546983964) (lf 11611185315) (lf 11611185315)) (node (lf 12027628456416746422278) (lf 981890278997311552) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638225093) (lf 5903633724897170210836) (lf 15638225093) (lf 15638225093))) (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 981879282806915112) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162635) (lf 1035944469642133588) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 7010483406417541988374) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 109955994943499) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461588500) (lf 7822239236948668891180) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709085573321) (lf 7010429355525432049672) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 7674737337554715590692) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 105561572507659) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 981901273039798324) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245066907) (lf 855785093397463048) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 8781650092559614853200) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3260747) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 981870486713958428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 918844283200045128) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 7231844334202947633172) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695903) (lf 3506553) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 954863182198259752) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 1035951067651424352) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735087) (lf 1044936278686892054) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675913) (lf 918828891043889196) (lf 1543675913) (lf 1543675913)) (node (lf 105015642742935) (lf 918828889097732140) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 7305586267904576503816) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 7674728331454972461094) (lf 1007725) (lf 1007725))) (node (node (lf 12819095707) (lf 981901276059746388) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695665) (lf 126451891093556) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832738461) (lf 7674737322161552801800) (lf 14832738461) (lf 14832738461)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 1035951068658057312) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 8043735279319965663286) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818512) (lf 7305577262904345001996) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1269899) (lf 3391835) (lf 1269899) (lf 1269899)) (node (lf 10994736874783114616842) (lf 900805695434719260) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 114912455598217) (lf 8265096220299510841420) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143297191) (lf 7305703368091958116372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 9060122635) (lf 14026940553) (lf 14026940553)) (node (lf 4362477615) (lf 1008922871206674472) (lf 4362477615) (lf 4362477615)) (node (lf 6375989323) (lf 936830094608564244) (lf 6375989323) (lf 6375989323)) (node (lf 1657385143260479536) (lf 882806692772347936) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 18143888236557) (lf 7113965575) (lf 18143888236557) (lf 18143888236557)) (node (lf 12013887643) (lf 94566456573996) (lf 12013887643) (lf 12013887643)) (node (lf 990909030104334484) (lf 8560009900915381501960) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227907) (lf 7674737344151785357360) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 8053932039) (lf 15235063971) (lf 15235063971)) (node (lf 13758963909) (lf 100063612059702) (lf 13758963909) (lf 13758963909)) (node (lf 17248821409) (lf 7305703363693911605260) (lf 17248821409) (lf 17248821409))) (node (node (lf 112711552835717) (lf 3359079) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532857727317475340) (lf 1008892085552283676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99740291233317385788735498) (lf 112158239965260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047028777) (lf 8560181044298291658772) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013756563) (lf 85770362912779) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8456585256) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 7231754255613330292744) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 8781397866791225835556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638229) (lf 100063611633671) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823216672815) (lf 954873077803057204) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843401) (lf 8191102041038283653128) (lf 1843401) (lf 1843401)) (node (lf 3326217) (lf 1044957171689521246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 30239321546787) (lf 85769960357916) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027736546106338197510) (lf 1008911877701107776) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906709701) (lf 828744804740546580) (lf 15906709701) (lf 15906709701))) (node (node (lf 1187979) (lf 3457393) (lf 1187979) (lf 1187979)) (node (lf 6936768500368374268044) (lf 100059182432296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 116556689129556) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 8191075027137100775446) (lf 893005) (lf 893005))) (node (node (lf 85771907383428) (lf 119856096297000) (lf 85771907383428) (lf 85771907383428)) (node (lf 65424633159703) (lf 819749698234925100) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085524113) (lf 7674512142180183867400) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800631) (lf 7305703377987562766374) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375612447) (lf 1008916276754251848) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421873) (lf 116556286296116) (lf 106115691421873) (lf 106115691421873)) (node (lf 999920078253801626) (lf 936849886690279432) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277079))) (node (node (node (lf 2751602697) (lf 3391821) (lf 2751602697) (lf 2751602697)) (node (lf 8486322024707295297670) (lf 85770363109404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 954873079279550536) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798918) (lf 8560009907512451268628) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957193) (lf 3375485) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 100063611633704) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301325) (lf 123153759010912) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438324271) (lf 7674728322658879438870) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 153933775536136) (lf 94567328989228) (lf 153933775536136) (lf 153933775536136)) (node (lf 9076653869361651925142) (lf 8265096202707324796972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794259) (lf 8559964864919107715080) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 8781695105466144456742) (lf 2105533) (lf 2105533))) (node (node (lf 14966841503) (lf 116557293224020) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 8456699956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69825498701903) (lf 7674755336560062316552) (lf 69825498701903) (lf 69825498701903)) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p40147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac07d514d8a6a1c1a8a5c30d0e0d45263e887bb010944c607b80e32261451e31e85688faf1f5c06e514591d61e7a306c7890c19450e2ce85c2a283038c89fc0f5067144f636684bea2770a4c23c87a180d21e8289cc7a708b944de21d866ca26b1f3406e50a7a14e09aa473c90311ce1cfa899c23b05d144c631e848f0ad144be07b80f50e0d44b63dd882ea25719c4385512983ae038c07a8789078a0f4c19d50c1a18209ba893c7890789211e46b8846a24b0aac19a479d803203743ce879aa24722c440e485d91d62172890c4a1089d21ae425886aa23f0f8c19d480b9016037288ec05b0592446e11d825aa2331f3c06e47a581ba1e940c15117a2060f6a85dc239217544563dd87c4a13701d484d429b81320a6a879c74f21e5444e18282e0a2230c841ed510f8b7a2f72886c1210675442e447884b0f954426181833aa20f1d5c882c5fd1085440e478884ea20343f45ee90ff829e29ea87ec14d02a62aba87dc30304ed1dae3b590f98ef223bc4818900902f238440b476d8e9e15bc3b647b18f62226284dc303213543de2b58620a1eb1abc1268668a1e71d5c3b5489f9206227a820c32907ad23c647988f08fab1f5406e48939206224a40cc81920820cba84fc115213d43c62978706921b243c4869086a1df14bc07d47ab82261eaa876c3130e0d43ae11c825aa15301cc0fd90a8a1d323ec40c504780aa411a873c2370cfa09c2407c8eb101d1eee47587baa1cb0d6485fc06b217d438e091863d045943863a9835120fa1daa044c05301111f0e47e87c29ffb1cfc3bc8ffd11c91e3e3da878ea1bf1d3c3da9086a1bb1bb467850cf813201b411b90cf053a203486dc8fd10354306860880ea1b3088c20350bd80da433a409c1d9033e0374056880b8f9a23ec3e047ab813a014406147a790d603743d587d68f33202c40987990f4e1edc43490bca1af1f4406e47a181ba1f343e887990f421edc43290bda17a021286ac0dd08b21f44869c8eb10c9434640988b110d1433e11b826aa19b19f486450cb837a089a864c40f08bd407e02a901ea18f02ac19787c311fa20b2862c053010d430e051852901f51f7647587dca18323ac3e850bf81ba1f443d087dd02dd42f60048458a13f02740de909e8fb323ec3ec50bb861e01d41b482768fe3235c3f850afa15e202a85cc30f070142de47d880a8fdb23f43f6486191f6218243bc0dd0fa21e8443284568f4b1fb43cec8fd0f9d002e0c287ed0fe21e743d287cf10ee037400584baa16b1fc446b8876a167044c04350b1826205ca3efc7df11ae2042857c8fb0f6d42b63d38812a1572444466c903119942a61b58172a14f204c06e87a70fa94296251808ca14708dc13450a1865e037441588fb0f99427e02c80c2a13b01d4187909b847209da046c071011942662ce8164a12f01d4187823904f1237e38f87af8f5e237a84ac7570f1a3fb67f68768a127008c01b825aa017015c80550918eba41663c687b5921a1ed447fc8ff0ef1210e2a586bb20b11ece3d98842a11f090c122874ca0cb0ecc2fb90648edb163c44c876d0f631ec447b508d84161882845c0b70a2142263ac86b70ed1421e3ab907aa0fb23bc419c90310651eb647887ad109e0f5a311c7790c4641f44805085a05a00e2841c75f0f1d420610983d8907b243c41e507f8c3e224c83ec903116d41ee3b8878e906b20d41ec87ad109d41e6486890f106141de1a9902f8ef240bc41a50758e9e1db2839c34104c60d82474c8e90e7d225647988948fd31ec43f4489d921e2272838c89d121e23b2837c3a3074a0d34154506d8ff241ae4798834a0d317dc05b822103a1419e124830d0551419610f80b703a1418e1d98786a0c30c24154505f8be61b942238506a0bb1dc43c5871d20b7243448788d8a0b31da482bc61f0ad723c447988b88ac31584073856aa0ab1d7c1dc8360a0a7007c01a844ea0a308f411d83a6a09f0e8c1d3904d814208ec18582a8a09716dc2d98142a09301c408e8086a08f01c4256808ca08b04d40af4641883a1902821c0a30a621074268504191f620aa81fc3ad074d40f61d88786a077039c07b8228811301c408d8088a073219c81bc8d70fbd40d623590338d0a1a3c3a6503181da03cc01c502f91e62412816c23d047e1d32815c071024612a404450298a7603ea813c5ef0a19409608d902380e2021a810c11b00e2128c04448a991f622a2117c5ef0a2108ae11780e30455407e03884ab01154076318852d0ad1406e03884a501154066090901787ea0cea80ac55110c223ec4435013860e1c22320c0a30a62132231cc6410c721e1a804c0a3082e4022808c52b00ee121c20a846aa01f07cc318852d0c314036038852b092611aa805c071023e127c044500989d214a426450078ef20f5c4808903109940162fb83b50f0d400e2fb8786a0031dd425c86db0b963ffe3bc889d1ffb243c47f4ffb8eea1b6c25c86d29ff30aec7fbc779104a23844834ff58dd23fce2f787868ba71dd430185d30a421e2a7f8c775097217422afc69f1fc1155e2ab855f01f53fbe3a787570ee21aa435686af0dd61dac3c68fed91da3fae487890c9fd305040cc4fe78e9e1b043b74fe58e9e1d6c3b6457d8af615f401c4fe38dc20c943924fe184820c2413f4fdf8dbe13827eec3250dc20aea3b4c74f0ed13f6e2a3854b1969) (ReplayFast.packedGroup 6 0x7fc8c5502983fe40a28f8c40b08ad46c60fd8073236147be29d91d886f30de41b9874ca0530c4c81451eda1a2117227fc4df01590b76252808c85b70b7416d8786839304640e484ff018947ae1f38390a3d319c436351e78d161c228f2c8710fae1edc435808523c7002422b51e1902a21ac22d51df8c5615a28eed05104b5476e0cd8166a3b30c4c38451d783c204bc1c151d58052096a3e4c10905da0264157803d0f91474e85790a2a3a31eec042438786b20e1a8e7c677239b102c22c51cb8c7208b28e4c3e5070d471e0fd90b085c714e407d42df85c61e0c16f51c5910e15428e1c05b022a0b6c0e180c2a383046427e80c6a37f448c14e481981320ab411a8818a37b1de48ddc85507b1106e20d84190e9946e602d82dd0a0a031a8dbc1e510e146d61a88361107a20c28c7c7b50f1546360299022a30f241445d861ea2fb0bbc14090c78206011c15990c6a2cf2214482515f8ade10b42c651599022455e81b816e903b01640de881ca2a71d9c1c2513d8ece0df21c1c7dd02dd0dee1bd8745070544ee1379135a1a21162873c12f02dd002e04d800a90330bb440c50c7812a431a86fc095230d429e03690a6a18301b4860478f8ee21e3a409c101102540d603b9034a19f026c89d50c985de454a862c51d22f91e660378798a12b042c8b35083813644f2306c5270c193f7e17d915e921f01bc873490b8a3e4322484c77121bd241e03b918e920701dc8c649018a2e455a47ec09522b123ee17a90ce91e7017c12d48eb8ee24252474c7712105021603480848da71dcc36946d58ee61b52368c7730da11b3e3b986ce8b9f1dd42e745cb8eea172a0c1c097030509a60368268815f0254057429d81320a720c2c0970309061e04b818688b701bc22d445980de1162055c095015512f604d84bc88af01bc22b445f80de117a22ec06f08b909b6036826c84e301b4138426b80da09aa137c06d04dd05be035816e8977026c25d40ad812a02b2058c095016123862a48fde86ab1d4c1aa43538ea60d4a1abc75306ad164e3a885928b231d442c8458f8ea2163a1a8c75306a10a8604c82a0897f026c25f478b8ee21e2a2e8c7750ba117363ba85cc8edf1d3c3b7458d8ea216323c6c7710f191e463b88790853f026414f48d780e64312468c8f311d1230e47988c290db23cc436484191e621023f3c8f30fcd2326481890090ff240c43f4821920620823fbc9030fed1e7e475879e917b23ac464480991d62022438c8fb22691e5e47d879690af23ec438485590ae215241dc857107520a642b88288fff215c3ff48bb917a22ea452c8bd1149226645e8898910b22f444247fd917a1ff2465c8e111a1231647088c491072384441486f91c221ba39fc90f0e7d22fe48788ca9167243c45f484b909622ca447c84b111d217e425885e915f235c457480391ae200a3cdc8fd0f35216e47e885a900f23f4403477992161de2482c9090ef12406480877891cb241c3bc47a9920a1de239fc8e50e7d00663d480188f471e8c00c479f8f3e00623cdc79b00311e5e3cb8018a14701b485150fb80ea43ea833c0a120cd41860509060a367017c822501d82464072264c0a30991032e04e80ca818f0274063455f80ea157a13bc07504ed132e05184ca899f028c267427f80ea09fa13dc07504f509e603a827884fb01d413e42a981420aa2235c07708d505ce0398172811f01c404740c5813a0312061c09d0185032604e80c8811701c40454fe9813e3fa20ccc09f0331407e08f901ea043015c8104fe180ea3f828d8c31321dd206640c829ca16301cc85851af89fa15928bcc7950f0d2096470882491630fe4416c6e50f0d207608a809d018a030c113881d0dd20ec4170481d822a027406280c30452089c37482db0f263fca0e6c07303de05ca0e5c1cd0f0a072a40dc2f1021a0f5419747c9853a206c40e88fd116220b43e4832f01560f4c8bc4ff58f260ec47fa51ad81ca1c228d5c6e90a0d46a62369146a34f07cc3178228908b1f7442251a58b3605a28d1c619234315fc2f0519f82461592424c8b1109110163be878507fd0ff6202877f07f921ee425887aa33b1f043f5c8fb0fd5466e04a81030566011c055519985ce045c19d47d383de03ea06ec0dd0fa6235c4578606a32f01548245195861a1c2a8c9c07100aa022a2e4c5c91ff946463e980dca167014403890b2a04b0154812518f8932022a8c6c1250a5603ea8c5c125231314b407d5145803245143e24087805200840435187901602ba048c05701214616183833aa307187430351818f122cea432c099217d1f4606e87d111d621948a8517f90c21eda8bec06901361e9c8aa517b8fda218a8bcc19b044d45de26985648f9f037443987cea27b103c89e50c1a1820372851c2f5214545d60929170a2e7218c439c8fd10e545c6050830101f5133605184cc8f9b01a406e87cd11f61edc0428007214d45be0908228a2db0fd411344d1814613428b5c075060603ea8b4c7b911fa216c219516788fa15428afc1e3012e457a8b2c0e722c703e419c51618a760c44383515f825e45761ae90bea19b03743e888eb10ca43328a7d14f09a1456e06e87cd11f621642195159807a02ba89dc1090a3a44ea8aac51500d2103c8aa515780d2455623b8458a2a704242918677227545268a480dca2a301a423b845ca29f)) (q (ReplayFast.packedGroup 6 0x163a16bc2d701094e9e3a7926ca74b3e1472582af1f2d4e8e3628666a7431d843238ffca73f05142c7539d8a8e1c729cdc0a3013e17ac2ef53998a964da29cbc02f04ed4e5697b8620a7273fac3c6539182ca074a9c7c5f70a1927ce37189f2a71b41d4477938b8dc223229c4c4df09aa391a9c3c353107623e483a497f8db625fa946c14525194e1604e80a10dce0b929c1c341029a0d4a9bcc34106a512de1d9809d013e4de2259c4b3096e1e72963d2c70ef14e063ad937d8e9e4df29bfc8f126f54df687c937b8d7a1da29bcc5f104460742946c74f120a1ea444c928c93e71b744f9537189721b3a4c8c15326ed24de051809f0bce4dc2497c92f029e05344c8492f925e054c49b53778ade163a9bac58f26e70d4c41d889aa43b0274016801d013e48740e553718af217829b7c01d005e096a9b6c33b05bd4dae341874ca6d323949b3c7af0e39237e46f88e4a6cb0b9407580df0675495e28e9256a6c719343a65361a4ee1b429afc6d90dbe27ca9aec6df12094d1e41d9346a6b723dc7f253598ad214329abc5fd0b994686051809f23414d563d8858ea6a703ac06f8338a6a31ebc472534fa52a1ea29a6d2b90b194d2e3ba88c8a6931e14203534791f21da29a2c309048209e29a1c30326714d0602e80c685731d4c41988c905720d5a848c7710dba1be4848533f848e09243a6533d8efe0d343a68249074d4cee04c82ed0fa94ce611c8278a57f4afc1da80c4897f1474207845f22e612fa99bc06d04661e5a90ac41524294cd609083f506694cce290840f0cfa117a998c67d08b94cbe26584d10bd249f2996c09b0a3e21c2995c2931ee14ca617d81eb21ad4c9e081810d1a654c96141823304a54c8e3ae878ca64304840f880faa63f17bc2788786a63b048498dc1f301f54c661808338a62f14ac2b25315921a23b2989c56f0b994c4626c84d51c394c3e3a7930da1f23f92985c325200d4c2638f93078f5e23d2982c123022a388a981c51708ee45fe8bf845ca6030f941c352ff807a136405652fd8b8e12ea97dc05f02c94be63e080aaa5ef22ec48252f581420c2c07d52f3825604bc70652f18dce031a977c79b0f714bb60318038a5d7194c3b2874c846b0bb411a82ad05394ba6292867308b14b9e07c80e704f2008404552c98a624b22932c0a909ce49940d452e58da24b8e1db829907414b8645289171146232c37786cf0e5e1e2a96fc39b23f14b762dd85bf089d4b6e16c833d822e031a19bc33d01ca0cda96cd06b109d4b5e20081c10f0d4b561e3834707411bf630186fd0f154b4e2fb80c103a94b4629d9012a59f152c82e52cd8c4222ec48b416382d2007c0b14a378dde1e32518ca31146d4b2e3a888e4a593107423552c78ffe06a2962c6e70f0d4b0e3a988e490fb21f427252c191ca1ebc39252bf8232031a95ec05d09e6105c22752bb868220ec1a852b99132241295bc5fd0c411b4e36c86d2a56b15e42cf52b38dbe1ea2958c19103a54abe223859ea55b1d9c2dc52ab8ece0dfa954c8e511961b52953c7470cd2199c0318419089d28ee223866c94634a9c51d874f0ee2026c04c88ff117e28c4369c6ef0da54a9e36c8a30a54b088c20052a3876e0e8a94fc5eb253d21f645f887ca54322dc30f529f8322177294ec65100714a6e2fe85cea533226447b9074a52f15bc4509295912a163a949c75720e94a462f4882ca51f22dc45c8893251b23c42c7873120e94a2e1098626a513152436f84e2a50f05742cf52398ca248e2942c53f0c3d4a0e2c7858d028a10a40ea8511040214fc31352818af2176a93fc19124fb15fc2ee5103875a1e1a110d10307b1086e110821b01f549ee19282bca4f3055c0d452779196239293ac3b707b149ce3bc872d20e949c611d82a8a4df23c4467526da1f241d2935c8a124d323c483a52678ade1742932c8830ff5498e036886921a642b486b800f04d5498604e811501f5497e00f825aa4bb17dc83283b301f602740e8525b80ba031292cc7c310c5495e207847924ab11648bfd17f010946260f98123231140e6035890b207205ba929c2f107aa0f0a928c04302120a4c23f8084a49f0bc41ea87d510920f0a926c5f103a9492e02880c4a49304e40e652478c2a15fc2ed52458dd2143a2ebc5d71fd1490e07380e50e0d49061828338a47f047480dc057203548f60fa8172a4771d3481692398c9e00e291bc57f0bca183c2ed5235820a012426f80aea4670ce407c8564a197048491590caa46307bc1f4822ca45f18fc3c34fd5824a0ce27e7cfcf0a32148c7e64fcf9faa145c7e7522d8d2a1a6c3a6522b8242427c0de805905b203140b485f3244148a62fa8786a44f0474857c4a9011d107e210841f0e99072684f81bd00b20b640e447a590d6115a31cc09905ee1e9216bd0af04d507260e482d70c7248841155225860a0f8c90b52238836113a910c3fb07e61e1a90fc52b08d548760b285f503a1486e182812107d20cd290cc80f04d145b6090916ca3db47b41365217824a0cea90ac48b08d5484e28c8870a42323cc019815ea41f0fbc3c3516d83de45b2906c01f204547e61e883af23f1482e18383388fa701cc3e9520987d2481e182910ca40b17140c3520385b21e1a900c5f30f0d47fe4038254a3fb078c0c151fb87a247e61a383a6a3ef0f8c182833aa3eb0f2c07d51f3860a) (q (ReplayFast.packedGroup 6 0x355c88f8d5286bf435c869845f002a104c20890bf06be1892355c67d05fa435c869845f002a104c20890bf06be0d6c312c7690e7e23b2069c0710c36152c35580d31f86357a069c61b0d56152c23680f301c201dc03880d30ad237da069c6ab0a9611b4a4894990c4a19f406954998dd601dc03a86af0ce61a9ca4bca350d822592a48c46d01e603c407080710ad21c1c703548788e237b2a42d4970f0d189607980e100ea01c42b48dbc81a71bac2a586ab01a611b407980e100ee01d403886250ad2380c6d586c70b52196435646258dd6152c03b80750d4e521a069c6ab0a96034c31288b90fce05fa069c6ab08da03cc070856901a550f632686689f3b50f46e0491b8cfa1c2470340d380e2152c701824d08da450c6f6840b009e11c4702891b01a637446c38f798d8e19343364d8781e20384373833881a701cc0388d7b03b601d46de8233050204340698f54923701c404a80971a8a361c10581b512353d5617780670faa42b4a2e826881a701d40388dbd05de01cc6bd80f301de019c06984550a3a09ac6ff880d0f3604bc6c38e518bb21862355c54b08da01cca4286ab22863d547bc84731ca23ddea0d81791dfd204e04b88129ca3450c07980f101de038403a85691e563ddc80c948b045206f41418f9d07a6066ca4c8e509ef303cc07880ef01c201dc03a94910ad23de479782832032522c11481bd1f3e0f4c0cd8e5329330bbc863549782be524e1d98390a92303cc070807700e615a40bc8f009eab1aac23694850b86166ca48854b01e6038403b807300523d54239949311e60e4433083b10f0e0fe42b494959e0205e4797549381e6038403b85691ead3d56355846d2286152c07980e11eaa11b4a4285c32922152c32c861f071a22dc9e98833067e0d5404189449eab15a47aa54918d56152c2369491292611fc07980e100ee450c2b48fc6a92711b407980e100ee15a47e854918a9611b407980e108e611e4a4885691f955246355948988da450aa43d48714691aae2a5846d01e60384a4486ab08f2523e2b48ec4a91b20cc1ab46ab8a9611b407980e100ee5232353c6ab0e821a9aa44c54b08da03cc0708077291252362b48ebaa913152c23684732836522475a548b81de0384116548980ea3a4c35786631d160a0c4b69487a0ae1dbaa42c54b08da03cc07094850ad23a9aa42c54b2909520ea0d9482a90b11b407980e100ee170c2ce856929073ebca40c4731f513f0e236941a838f071c0614f119f863f7c788547f8cbe1e1a76dc07700e63b6c0bb8e78a55f15dc2f992aea83f1d8ca0f547d8eae1e2aa3dc6e901821442a3cc7a708bd51de1f2822ca8eb103c25d547381de009c801819887bb03c407783dd07a151c6477883306a151be07780e1045a5142492c071012a026c4928d3d09e63772a36d45b1bb526ee2a589baa8d701dc0388ddb08ea3782a34c07700e2358c23a8d5aa8cf005c00392549aff01dc03980711afe11d46bb546580ee01c46cf84751b2d50ee1d7943aa8c711f477e546180e23762a2fc07728be11dc23e8eb0a8bf01dc0388d5b08de3562a28c07300e25142a2ec16d02d61e72a2dc47708fa3e92a2cc7b710c2115a92cd2590159515e0a98592929b0d744a64f5f86520f6a79cc07700ea01c46dc8f39051a3d7aa2ac94502a62572a28d44f28a23554039807128a705d46b9545180e6513c0388d90a89f513c0bc817b1cbd513e73a81771da945668ac8270a89b35ec0ba8d5ea897009c00d8164a89305dc77a544781de038411683b3045139f60bb81791cf9511603980711afa36740ba8d60a8871bc43c5544187ae50fe42a8918a87b0a046e952d3876a4b4aa1dc5eb0322073aa1cc83306a550de4ef8213139550d60bc817b1cc950ce83588b8a86317dc114542f81e2038419d542d8756100aa15c07500e239fc738828b1a9950a61a38384a84f0a1c1418f46a84b429ca11c01708bd5086373866ea83f01dc03a941d8c9a1aa2a0dc0f301c215a2a0cc4ad011d505e811802104ed494e0ee9252a82b1d9c20f541385de429aa08c79904d5503e3a3874b049550361a393f7875a0e8a8cec10503ca06842e384ff233a4fdaa05c23328130bf413551d18aa2474444553e580a24f92852c0572149501e42e8874a80b40c423554038a7211aaa00c69326714ffe07b80e704594ff618482c706714fee27993f9882e13229fbc12d034206129fad08f04ed4fce06180c720070ebc80153f18b8e061a873c1e121cd4fbe03581e90fa94fb62c084250e994fae17a8270a7d3079c0b753e78bd2130c92353e58226022a9f1c44d00be19b29f0c2210edd4f7e29a84250995228e46588a2a5ab0eac96a53dda7ba24b40a98934a7bb053c0a6898ea7b701d413c802f01f54f661d58786a7af1d643b453d58dc613829e9c57727a31d9c3a6503d8f2640f29e7c05301194dd6398873326e94f362f88642a79715fc2ed92c90b714f260f892f4a78f1b642fe93c70e721cc436790ab0f154f1e2fe86d925c24efa9e2c7830f0207440e78059018d4e8e32693a2a7871b8c05493c191ca220c27353bf8bfa172a8b3d16711c14ef637686470d9d4eee1da86e901820b929dcc437088a00e29dbc3b907b14ed602e80caa76736d47b384731ed14ec61318f70a75f28e435a896ea75b193423286a8a7571b9c17353a98e6a) (ReplayFast.packedGroup 6 0x1dc03a8f7500e63bf407780e1045a08a41f281ad1e2118a623680f301c215a403b807d0c1601cc77e863d02f23ca2305c60b08ee11cc03e890b0c1611cc03e80730c7a18a473081791ced18a6684860b8c1611dc239807d08da01cc6a486291eee03bc070941b1e565264a5388b10459352623680772905249e98387229217342475a4629a8363ad2312c5fb0c49182e23b847300fa11b430580f301c2159475a460b81a617ec305862588da01dc0398d090b86165c2dc87631d85182e23c847708e601f423680f301c23adc7e58d090ac501f600d846d005601f4751844f0b2a034c2fd807700e615362dc8767071901f6013801b213201f2208c07300e2077c0f48d6880fb034c3148ea30a9a18946a4807d082211e4762863d02f239fa208c1e90a4603cc078807500e2019c6af8d510c16358c27484fd0c7a19dc6ae8d2d1a9a242c08090d321ae0bf43838d6480fb034c3148ea30a9a189430d852300e201f46af860b09fa18f46968d4d020210443318d4e80fb3a8c06986290a9a18946a481e90bde148c03a8e59124e399427e84f31d263a84760809b081e01f2732ce230c7a396e0bc8e0e924f134c2f78d4903d23964493863d01fe00f40f4807500ce198c72d808302f239c422a8e6e9cb705e47394927924e3a8272ccd871d5d35262f784d308da03c40398e651bd613f431e863b1c16395c3c381df1a9251a472e4d4980e601c46a480ff007a11e473480751cb6019c14384550cc63962312c54d01a618a42918ea308da01d4039862508f239b4a0d8e651d2607a47448e230a0613cc2828ec1081e3abc750809b00fb0bbc143810900ce435c03e90d31eaa117c0098265217d3a26236941b09a6249c7508d871d123abea178e9f87ee483a744c5990b85249e07f803d00ea3a4c033828708aa249a736c0f301c2523a312c07101e60384312454d81a618a42918ea308da01c423b84751ac6111c2a68d0b8c36170a2a6c0710c16198c6a7854d0821182e04a809b1a5a13cc6ae441180e201d46a88233082201cc6a481e900ce435c3eb880f1096182c68590a704e20a041ae8d53296a355a685c0f301e201c433886f10e123592314cea301a601dca588d0b1d76152c03b80711ab6120475f8e9f00e6398c0f48519021601d474880670c524fec86b880f0cc63a24141823302f209a473c835906ba0e2c1f28eae8c5301dc0388d5b00e6398c31485c500ee01c46ad8e9f00e6398c0f485190216019c73680dc9d730fc40d882269cdb038403b801b012a026c04b8e1f1d7239b40d784f301893a7e03a80771d220bbc17d8e9f1d5e52d61f1942ea7f703cc03b80950136387c9fd8eb88f631ec43b754b380ee01cc3a387410b7152c67e18d0b00ee01c431e80731ab618a473154af81de009ca55c3af0331512e41d83569d473a8ca55944a9d473a8c23680f301c215a431e9450a9573a8c23694aaa95b18f4a0d54ab81e603842dd85689d4701dc03894ab0b3a355475184771d4d52aea558d0b1d4d52aea56807108ee52aaa56c0771a163a8aa55d44b1aa952a63d8858ca94f03bc07081c1045152963b4907da0fa0d4aa51c237214d5226013801b2911528611982ab04a942f617a90bc9bd703cc0708deaa93f01dc03981791df95276013801b02bd526e18a82871e714c5698a90f2a933009c00d81bf02bd52462f7844e88ab0bbc11982b308a9071e070801b038d115686f80af08aa1f14407826aa9130ed40af546987de485a8efc281282537ae27d85649b8f145c038806723be371c04c82f510e21f0407980e100e200ac00d86e50dce198406384cb1b5234fc6f582b109b202ba8efc0f100521b9c15451438322104e1a383a281a7104c68480d29d8f00ac00d86e5089d3a2e79484771e55342e2ce944a9a1316eca2549ed8dca1592069c0d31a12034c68589ed143e28a435b841308da03cc07080711d8e52247454ec793da3b0e23686c693db104c236914301a6104c6858ec31a1211b403885c30b363b1ca0d89ed1bd93b1e03b876301a6342c684807508de193435686eb29213b0e6848a2908da03cc070807129121aec745cdf108de15a47024d0b9a16358623685c29a17342c6b04e7d876a25ea733c767285135862098d6101a601dc0388a2908da1aec6fd859b01e603842b48df713db151c4f686e5004e006c0148f7904b651ec0af4d61a912104a6a5c73306a51aae477883326f1104e355841300ee01c46ad8d0b81a63422355c41300e201dc6ad80731cc63af4317862982f239e2209c46d01e60384209847708f218a476291df1d8d18a620980d308da18a4a0d847308ee1aac75a4d098106258a355c6ab124f198c74546ab80ea3a4c14189628c53104c23b80730c523b0c733863d1cf918a6039862b0c5e50d473d441380e2358406984128c4b15a46af441380e201d46a880731a923554015801b0b4216a4209860f0c5e18a4315862d1a9a357c0ed810f28be51a428b92dd0822197ca3987871a96025c0978fdf217e355c1ac83dc882701c46aa846d14523f0c6af94690a2e11d431286ab23d2249c2098a1e8d5703bc0708071021e04446a68d5307ea08b2312c07300e2352407780e103ce076c6ab94771a99104e0388d550822342c03a8d5100e6352468480670d560d7c6b2833f26d5104603880751aa203c407082fb05de)))) (q (q (ReplayFast.packedGroup 6 0x249422785990cbe26ea69ec07d08da0514a288d490c7e4f642dd8ec6924b01f40bb84d3124a04ac0a29451010203bc070807100ce08a40cd85f7137614142788d3d1bba0414056840f2289356e03e81770cc651aa4ddc07500e201f40bb8db5028a5144039944713761e1a026c07500e201f40bb8db5028a514423680ef01c201cc022804d009634f46ec8da70a06470c49091b90f0e377c31f822d13770fb41bd8dd706ba26ea490c0f301c246ba281c02b0036140c6bb45418c6a40f2040c07d00e601dc0408ef302ee2482040c46d1b5201f44908d811b2e00fc03b8073295a371c3318d5b02ee02047808eef1dc6379477d8df11c5a37b42a081af025a3b326f8c07300ee01d40bb8ee9007e03840338095056637a40cd814d234e4c9478188090a324ca26f4c23305de431c6e783d30f8a203c1c3c38704d11506039807700ea3ba4177846d295a3c040338ded035e37a476687f1012e078c2a091909bdb03bc070801b044e08a406180c50c6e141481e4de980e601dc0cd81af23fa3b326f2c07300ee01d477486631dc608cc17780ef01c20f948e4822706b2066c134880d0f86373c716865f1b29373e15980aa9b8f05dc03b80731e0212047824da9924201f46c08da902ee371a6e6c6e31191372619283da9b8f01dc03994631e0136a623694ac9b2f0fd4a174d9581de0384a4582270c6e18fc6c1c1c30f0d360603e89211b02051476d4d8180fa05ec4904d778b32113a6afc54b127106e6070801b03720eb40614d5ba93601dc79c82831e91356600d91d4924301dc038807d00e6376c6bb892102ea365a6a0c1a3020202b2490c07700e201cc6bb812b08da3564490941b1bed2486a45807100ee01cc6bb83e51bca079c03a8db907ea373c177835d124204442a090bf1fbe02546c181af1a81356603b807100e635dc095892104460e42490c07500ee01c46dc80731aee03bc07091a7044e08a46fc83f507ca18f40f48dcf1bca37dc177811106ba146485f8e6712413526015801b0bda52426a2c7871a7f0fc41d78226923701348ce481d803600a416d825a838f1d1c2cf407d88da03cc07081c70ad201f2305c5c301a717cc2bb859e80fb182c03e807700e2034c6ed8dd908de377a2a6c07700e236546cd846f1b2d034e06985fb00e6182c03e8d5f038e11b403b85c30b2e15323e4c46f1b7918a66a2846f1a7d18966e6846f1ba1071e305807d01a603c4077807700e601c403380290c52071c3e48e610c4a37a46cb8d771ab618f46a481e91bee207428c8d410092041426f90191b9e0bbc86f82ab055e0aa46e446259cc203bc03980710c4a35646ba8d9503d218f46a48d091bda20746f88d3f020a371c02386611b511896038891b0c7a353423886251b3d27b62fd89ec9237102c23785231cc203cc07880ef00e2019c6af8e531b3607a46a4881d1a8a40646e8890b10d6117c338891a9217025417781030fad2076865909f059e20723e4c1c70c1601f403b80711bb637646c8846f0c7a377a0e3c6290c1601f4069846d00ee01c40ef87c91aaa376c6ec852308de102c6ef86351216360469e81c71cc936063e580f301c201c40338095020201243eb82fb05ea15946eb8dc509a602b40cf839d1b01242e03880771bb6148c07980f110d6117c338867d0e12378a3e4c6290c1601f4069846d00ee01c473087c91bd2356c6fa8dfb0bf6242a732c63b1cd21e1a6fac07700e211b423d8df70c7637d46a08e690f0e071ea4481c69beb01c403b847b1bee18ec0ef846d0202012473280f301e2038403b807100ce00a42b284d30dd213ac1548df51b92147c17a90df055e0ce46e74e6981e6038428085648f93034c2fd820100fa182c73087c908da27b2730c027003618d42f685f102c2357a729c07300e235d42378d7a9a1311d4a4347c980fa182c3e487870c7634246afc07128be357a4f6c77b0f0227b43214e4fa60e1c726b1c46d00e601c46ba846f1af618d431d8e4e8f931f2403884711ab2524ca4e47c98f921e143c1801b0052096c81e83908f931e0c2368f7900e234246b146298c1601d40388d091aa1182e06985fb08da01dc03a860b0c5211fc3e48e9112163dea727c9ed0f0d1f26314847f0c16034c2fd846d0f92393c729863d1cc239a4039807702f23bca734c63b0c6a01dc0398e6502f2398a732c02700365212730c0771cf2242c7984e539f86393e314847f08fa182c06985fb08da01dc75d890b1fa13526a4c922e921701dc0398027003605942cb86c711e71d8c2dc47c98c5211f4305846d00ee00a448587c9046e08cc4f68f8b11e63d5a485c07713da3aea3e4c62908fa182c06985fb08da03cc03b80730056361c4f68f011f3e242c0f48109050e1f2448e867128261b9428f84cb1f9d27b607980e113d9242e03b8073292922c615980ae8f9303cc07880ef01c201dc015801b00521b94373856509961c1415480c71f9a3f4c7c587c91ca518a6305807d01a611b403b80731f4a3ac477e81e90c523f1c085851909023f24458949f1e52526431b863f0f0e352403b80751eea361c7cd828705de242c8f4826a9a9301dc03a8f75005208dc1198f891ea623ce16588f2921701dc03a8f7505de019c40790ad21ae4cec04a8f891c9e0b3c84f47c98d9a1f22458c0771f8e146408580731dfa22c40bc8e8a9163) (q (ReplayFast.packedGroup 6 0x35a403e846d008a04040d1807100e601d46b680670a8235c417791190f86373c0558d6b055635621eec46d0f0637ac6b14397872e0384039807100ce006c0dc80c70186359c27981c3025a35e46b4840f03b21e721cbc07300e2026404b8d6f072e359a1adc01906b601cc0388d7b1afe020409583dd0cc635aa1eec073003201c41ad846d009a02040958d4900fa39646b880751ada0a042dd945486b711b40408019025601cc026807d028a00fc23b84791e0e0d6c1afd4351db90d6e0398d490cc618fc7728d971de2197c084807300ea3bac14180ef01c21e1c1f882271b2a066c6f48e2e825701cc729847308ee3bfa00cc07d02ee006403e812b009a02040a2846d00e205d422a835b0c7a18ec31586351b3a34f4a598d8f13da0d7c40e866c86bf01c431e83dc86b701c4040801900fa01340ba84550a9a18bc1af80f3005613c4265835a86bf37bc2378e0286b701f4040804d003213c40ba84550a9a18dc31f812b0b760d7c1ad876727ba088c1c5435f8a4607a43e480710f0e35841f886251b2a0bbc314838b012a040c872435b8102148c0f4807d02ea00642a687c9009a115430d80f100e2019c80c862505de25dc31480950206242c435884b0c0e1dd4698808100321f240f4807d0256148c0ba8455217e0d6c2a6862f296601c4684807700ea019c6ad86ad0cfa4ccc51a8d1506bd34c607980f10e0d25de070801b25e113c60ba84550a9a18dc372863f0f0e08bc1f88d9487bb34cc99383dc88ab051423680f301de03842e185770b3e17d42f982290ac6153200cc07d02ea013400c808100fa13c403e817708da013422a8663295a1abc00c842901e201d403884851b7a36ac43788f520321dbc6e8828112d920b62cc947e901315bc2c644f188da04ac0a280f301c201c40bb8d9b1bd624842a08d331b1e4c9c1ee85c3088e158a1eec07100ea363417780951aee18aca2281e90a4642fc1ac835d07ba364a22ac01908da0134040807d01e60384038845502ee202441684f112ee366c22385bb0ac525de236807500e252b46de8677292d13c60bb846d105a04ac038867112ee34d46f584f11b3637fc28e840f0b7601d40388dbd29160f9422f8de710ce079c1ae915692ef03cc070807112ee25ec6984d3588da05dc41685990f0e03cc07080710b76511c698c5691b3520b6a0f882c92ef18ec31f8d9a905b01d40388809105a19dc6de94ad1b1920b64fc8153133920260388e05295a367a402c8f71176189a22ac17500f9006603e81750031095611991de8033020423a847708da01f4026814500e2115400c882d28ca34cc2818e590b86363c08892af00e201d46c682ef01c2006c06386630556362c0258233050209544028809216e20bc134832f06b20f4c1c5482d81de0384038802b003608a4a23897b0b2a113c2cc87870cbe1b9c0638d468b2b17dc416401988aa020423a847708da013403e80711a92006431f859512ee351c6f68505044636524bbc65f01de03846a245958c5e18fc2368d49010211d423b807d00e225dc6a386630b2a012c69a497781c2006c6f680c704461b9c6ca459588da00ac00d844f0b2a0134040851708ee01d403886630cbe36243c385db1ac20fc4a578d951a62350c69b8d351a76025c0f0840f04660a040888f54803300ac00d92dd00e211dc69984f300ea00646c64665901a09a222ac08100fa04ac02680451a7e36642dd859912ee522ca23897b07ea1e1c082847508ee01d403880670cbe19946e08e011ba636b426c845492ef166423b94651b52197c6d089769b5314fc82f4d9980fa02040268d3f088e13c46cc807d0102013469f8599008a11dc0958da10f0e25dc4bdc3f9291525de052807128ca198c72c8d8b05d2363c159897b0a8a25da6d0c09508ee01d403894471b1a51943318d611b16363c11982ef05020acc12a8805216e4cdc229826a89e303cc01584f10995366603e8081009a16ec69f4d89805603cc07780e10992197c2ee8eb90f0d358674f839088ab08cc1778281116211543e2816d243134fe0828045014a11dc29f846d025601d403880670056006c2278ec709a636642778d611a7e198c6c48d8d1b1636843168e591b3a363c0f4828108a9368627781450c86183ca3981cb27b9362626980ef01c201c431f862f263e0fc4113819b036202b41c587c506b21f74873816f03d2362269fc46d08ee00ac0528d990036113c6b080ef01c2519431f8d3f263d36662368ec70056006c227853f204e170a00cc517025603cc078807100ce3664a32809b081e198c6c5804b04660064435933308be44ac6d04d87a5ee189a6c2c5d9033135de31a8d769b03096c3364d778c761e1a69cc097012a02640388d771a620e5c69c4d77812e026c0708071003606e495f84ed1b0935ce14d91232675356e703846f1be51f2603a80710f9236da2a0c0f301e2038490b8d870ad2150419c4d3d88da03cc07880e1242e361c2b486351d3d26ee04a809b1c7124963a58384809b01f40a2945100e202042368073009a35cc23b94ad2891013603e8177009a01c403e814528a20204236946108de52b46ef404d80e201f40bb814528a211b407780e1295a377ca35804d28de089c6a4863f075e51fa026c07500e201f40bb8db508da0514a2894ad1bbe356c6d3823328d60134015801b1a7a) (ReplayFast.packedGroup 6 0x3e2e1dc8bae9f1341d47bdc8ef1ca720cc4498e529eef1cf42c74f75824615a241ac83526f13d5e0a9858e9e23341c67787711e213d5694b8ef29e0b3c145f04f5397d2379c5ff4f3991921ea4477906b1a961da2798d379187d3ca610881aa9e374ae42c84f119ffe3bca468c181076e234419f93f69e0f1d74a214f059bce2f62781c6f119ad3c0683583569dff3e4c78d861d1f293bf60b985b89df752344774ed998ba31a46288c6b1db2315a779c56f277d3b662b793bf0eae3b62778c0391ddf0d3c774c5830e993b962c181712559050e3a3817102853b8e0b88ee18b06050a76fccfb0bfa33ba76dcaed17ea2ebc6fa8bfa9db341c43b44ed786660ba22b5c56b0edd3b4e3768cda9da308ec3364ecf8a963262766c43f0cd93b2e37788ea9d8f156c762c4410a211aae3558fe49d8741f47f24ebb922a1e32110c2211fc93ae62258eb784b219b2758c8f121e53abe3b88e769d5341ac1a94ea38e9e1d445ef4ea18de24c8a749c44b0a213a4612683569d171dcc9544e898ee239fe46488ef21e5262600c89889cfb1dc43ab937c9cef1b4c36c92769ce70ca49604e6f86020cea736c7630d8d39a67538e750c3a3aa2498c0191261399693786d293bb00644ee4e618a961c9272cc4a7091e1a9a729c58f1ca31cf41a94e398ea2055c9634e2f8ee238b63ab926c9c5743e43b74e07a1e6380e7f28bb29c031dc43b98bfc9bff042c8e8463983c618e26fdc535265d0e5608683949bf3046c0474df58d724ec26f9c06d265137c637192649bdf042c9814ded83d240e26f5c10b2189350e3a48d429bd3048491848b1808e22c26f3c6ef278d37960f293f09bbb1b649704dd78a4a4cc227fc10509fd374e09293169ba30c14990429b85ee0a6a6e7c51d210518360f5860c921f0be44874d938bd6364a6b1c5e71ac535061218d408a9b14542a6445583f211526c2c1f91b09371e2fb947a9b830c1c80c4db78db24ef2474c3b911d136ae2f5927e9b5304e491e4907823a241a47ec0ff11f925fe371897e8baf07e42eb4da189ee0b3c6cfcd7d1b32031a6cec4170b3d36660108023055203e42654d978cfa2c2a6cac7390ba1364e0c885de9b1306446bfc5dd0e960e9a6bec0e501ce0aa401b84ca9af714ec18680fa9af341b41a94d758a92187a6b7c7710eea286a6b4c6e712f9359e11193cc9ac706443804d5f913a17426adc23904ed3566472888309c535261a3837c9a8f22144714d45860609f26a1c3a307520eb48334d4186ca09ea69fc23904f534f64388d3b8022115a69cd26f20e909b6a33826c9a6f1d243544d358e4a4c1c3b74d2f82122c2a68ac74b0701343e02a90ea9a1b102c22d4d09855a206a648c53523292c2ea33941093db14ec0ff861892f708dc9f549779f6e3f043668f8492731b845c04921993a1b8c5be490b921632543768c9892171bc43778c9090971d9432686a2903b2074416c6b10d7a2c2a40ecb0f0d6a324a3e4c3a70586413a381c11324951c062bc85dc8c6b1d3420d86298caa00e2312c7571fda1e2a2a6c40d09aa12ea2a0c3d107560e9a281c68b280513e6120906089e3046ca0c44558a663942208c13921510fc63b186a287bb07ec1e843978e0203e4381435f860609e21adc807101906e62058517246a1f14095d0d308ad0206114903d044d01f608e9418809b0d047fe404b8cfa502200cc07300e20064026808108da0d6c025807d037235a4a56897b025635ec6bf882d0b8506e6039846d01e60384015801b08ee11e40dc856302563b74783844f12f620b20dcc46d01e603842b4846d08e611dc1af81b900e604ac76e850512f61e1a1afc0ef01c201cc2fb835f04523b721afc073295a13e476c41b988da03cc070856908f211dc03980ef01c201d40958eeb1dba3c1c7178663291608a472c8ee507a6066c8be8ef080fb01f40bd820100960d6c00c808100fa051423680f301c201cc038802b003606e469781a306be158c0958d7b089e357c2cc81d486bf01f400c807300e206e469781a30402012c1ad814508da03cc070835f1abe15a46bd435f8bee07520dcc071003201cc6868d0f06b60134040846d1f8604ac6bd850308ea152c72c8a291ae21dbc47787191191012e1ad8019010211b407980e1009610a423985691ca5012e1ad944700e601c400c808100fa11b407980e106be35a46ba804b1af6158c49084d309d234bc6bc8045034614742078d410f821fac42b84bb0b8a52bc6b3812d03b2060a025c071003201cc03a8d6d009a020403e85171afe152c08786631ad6012c11983dd1ae20bbc1f88d2f03720e5c6b383b5033a24e21f8c54b00fa068c1598e7d1abd0f763c287831d5d0d7ea238073028a11dc7e1835e872b068c6e7435b8032020403e846d06b60f7423983950c6a18ec31e80730f0e37ac0bd8ed8872b18ac31e83f102f601cc76f81e503d63b2c1ca8ed687e311e4239803f0c5618f4039846d00ea019c0bd8ed91da23b8476f89210a82148c7158ed3012a03fc14382ef22321f0c40386631d9e08cc1598dcf029a094a1eec35b0c5618f403980710032020403e846d1ad235f420883dd1aee115469c83f11a5d1156291807300e2038400d8921257e06e46ba84d309da359c2058d79025a06742e384bb216a06121f8c07300e200641ad80810c7a18ac6be84110a46))) (q (ReplayFast.packedGroup 6 0x41462608d630bce4a5c2bc857516ee526267ac7711d12241435d87fd110a31d45b69495153920165bb94928aeb028c26285750bce15e4223859f0dca33d43708b9f14de1d5c0af948900b219bc28886af0a7e082c402876899eb179c2bc84472931245e2a593668aeb179c2bc84470b3e05143728a23172633f437087570aea00e4a44805927c619bc288864d0d5e14fc67a87690de2393a2bac4470dca194499e44c1898215d42238417099d15d62588cfb122e133426780f90a2614a401b8cef05521d4c2ba8b778dbe1b845bb4f8d8bfa3c1a2bac775120a221447f889d173a28fc65f8d070a9217f49df929b09c63e343988575014e02a431c878e922f33ec67785f3122e167c0a28b9d0dc2341c3ba875311fe22743d4906b096239449df49178be61b947f69043014612c42b687430e8e1d2c2bd866d09a203e407385290a6a3b44288805b018615f41d7823920a20e843568181076e174445289171a0e3a8468054d78e6253542e88181260553563ab875b1881534e17990a0a933167c6c0c1451d5113062609499099e00dc0118423084a105c6c0878127e5526637285f3088e0eac2bb859f028a4cf48fdc5f3088e167c3728fed0e92194421294b509a204cc07b8529296e0662260c4c1099a133c07c80f7006e00d42118425082e0aa48fd93f38b3e051499e86d71d533aa43968737270d4cf6336933d0ccd130637285f3088e13042688423084a167c3368667028a4cf612686af1df5130622386e50be614a428884c101ce3fb405185770b3e051402c949927e6030c0ad81b5267a00e28ddc341088e1b9451d8667049a1abc8dd51fb8f0a17d48fd4efb9df61dbaa68c5fd0f1d533e1088620a99b082c0d354cb8ea61fe43ff906b0ef21cdc1a9549399fa32cc55f8b930ee2524a41ac14d041220d2a64c38d0801531e6188c59077233ca6afc77311fe357ca6154c58e7a0d049df8c42a98733ac8558cf2a983020c0bf54bf89f20e82a5ec18120dd52ee0da92aea9731dcc3d4444988921442a5bc5f3014646bc01c84170a2206d42cf54b5874e0e8c18582a89d531d3c75454b18a8a187a3b5c74f0ed552be1db83a4a95b1d3c3d4906b0b3e05146a5926aa94f43dc83a549f868e4f4a6bcc341029a35e40d4549d828a4de2a4dc74f1c593aa693587a90e663aa2a4cc7410eaa28ec83a824d1df5525e3ab8759197948eea44923aa927241405487fd110a524aa4ac0a9292713940d48429028a167aa48c347079a0e82a47ccff264233daa44c5e70af2521e031805f0b3d4a8e2fe88a112264a6c843d08703024a8aa42c7532575520e1dc9006a1571be499090ab26453b4676882a8a8ff1d14354547b8dba2322a39c25105751eb63d68768a8e30d1c1d45337862a4cdaa35d3212156517a845c5f7211551960a991e89da319447685317814612c447788f9113e215493383d703024c5aa31c4b11f914fc605184b119e22ff46838acb1a0631ac3ac8f8920ea051447788f9113e21549338181039e4fc4837544990765122a30c7511f923c42a2fc6f90eba1e2aa2ac56f2699512e83594498e660d42a23c33f074151160a98f88a88703e401b82a8a83f084441a4f5597163d545c9541b83020e92a08c115018547ee0cc91fb07494dce9b98592a813094459053fb916623b29f8c20124e94fae39d86cea53b19bc334844b253922f645e90d6a78f510483053bd8426361a99dc3af0bd24a5c26181911b1217743a3874b209e0e8c336830b09e6112c15481d1267600a49e453b18e92413a9c8c76726c54d363a8934ca45f48bc7f2537f875e1e1a99dc0b727213dde7bb8354a66f08041ed533197fe1be45fb53298eae1dc4935532786820d426c4c5eb075e3622992d44b0ef14c8632386f90d9d4c7e36e86db168d4c5e1db906ea5774aec3bc530387560d1c1e383a2a5ef02a4482888509c94bc60ab8f88a5d708448de52e1877246f2963c31505c13e269ba8f88906b0ee441a52bf82ae241441c835311321cf42c852b98ee62f545d986db26194aa641e8360a54309341a852978b0e065c2ee52878a52132a41cc839107622643bc87350b214a0e0ab927f9ca21642935c75324d9499695c8592a4970d1c9754f8b9f162ff291ec41d0a62132a8ddd47121e524668dd8918a3f706648fd5231868e0f3c1d0522f868251c290cc64d241f1d8c3a651fd8a5215a28f4cefb20e9477e0ad8038a3ab2fec5fe8f9b17e9474626885290a21470e07b83d0a35f17cc2249286a33b00644f349e38032278a4e5c019139508861dc8220a2fb3de433751578e9e1d4c4d3514581ee05ca895c89f2541445e08f808aa1d700d40118164a1cb4f5c5fc4b1f8da62c7c865d37f119d431e0a28352a18b0edc1b050b58a961afc38e509982a6420e1a083548ab7156c07d507d82a60d4a7f6c02b1fd941c688b90748edb054c3b64f539ea62fc2830c75f07721e3281cd267028a06040e94fed81e613427e8c42509a13f3e2b785f71de6228444f8895116e4a0a6cac7630d591cae6ca87290e561b5445185d09b2b23fc745889d1b293f367ff92669f97092411d86689e0b2f5c7828bdc9a731d6469c8db69f931d5c9358ef29f8f1ac4758cf071d62244a7e1c6b127ad3aee46583b71d753e9635d87689f3f10fc9d14f9b8de21ac44754f9586fe3e4e0fa81390331) (q (ReplayFast.packedGroup 6 0x3e7c63e86bb21e623bc47a8833119a1ebc1a886d3055a1c7a4bcc77324ee36da48bc75725aa0a6458f46fd922e358c82185f5075e130425886fd174225e46ce8b6106821d6c5b984cd099e03dc01a842320ea05cc47788cd1b6e23cc5cd4b738dca111c767866d0cce0934357876911de20cc1aa8b69828a4aba4bccba10f2a1e1c37284cf0846109420b93f28dfb245c37e8d63075e13044bc8b8d0eae1b643778b8916e6152483a88f50b7a1ebc5b486bb0e392e2637786d909621b942238ecf0cce1abc87988ef11ea23343d793210e3a2e242a593a316d125e62588de6922f130437e89790dba358c3b98753122e23943bc88cb1076358c82185f5096236dc67a84cd099e03dc01a8423082e167c0a2817326f223cc61e4cf5875e1b942238ecf0cda09349938c3d0aee1d8c8d7912a922f1b742fa83af0ee61d4c25888e50ef2232c3d7883b17221bbc75789170d9e133c322873b0846105c2cf814506aa0934156866b190f1abc38f4b918ee623fc44e88e5119617f494d93bf03021ce439886d50f1e2d6e14c94ae922f1bbc1d786e5088e3b3c3368667049a1abc06985bd028a2d6c1a08fed06aa322448b883696b74cf461849799ac636742fa83af0f2a1e1c37284cf084a527a37ecd630982321c6ce8cf516b62e5c5ca8b8712f2410c25886fd0d5e1aec3588b6b1722110c32693a30cd61b9426685290a6a12bc68786a68dfb1bbc36c875f21e623ac47788f511da0efc1e088cd0f5e3fac36986cf0e3e1c7437e864b022235ca67acd630982321c6ce86dd0ea61dcc67a8cff261a30e267ac7730ea623fc44e8feb0ef220ec47288cb0bea0ebc2588d1f068247ec67a50c7a18e167a8fdc3410dca111c76792a10cd9347e68f8c2aa25740b412d4d9da5aa36742669443099d3fb68dd8ecf8e8e47ea6cec4470dca3fb498192d5031a3b4407280f9054e13442118425296e199c2538568990f358c2fa83af0db2321a68fc6ef0da62abc3678299076e1ce41d28d1d83021742643c7730ea61de441d8795190e1e1c1a086e519eb0d4c267814508463672643c7730ea6239446584b10f2a1e1c37284cf0846105ca56948f249630da557c6ef0d9e1cbc3c648818ee21dd467844ef828a08040e744c1990e220420b842909821d4c25884ef16ee4ed426585291a3e2abc67a8ecf173e33042a48d1c9d9f12c43a98b77225633d268fcb9319fa2afc659877125ed13be643888108521304277843f09d2112c95f93a91a3e1b8453781571f122e7268fd3a908521d4c2589493252e059ca6c8acb1d9e055c68f9264a9b31d4c3b887a9112a10a487e8592a92753643a98771292623fc0ab889d1de62ada9d4c7531272337c63f8cdd26771aec74452bf8ea633445c98cfd157e1b84895c771257d3c4612893269db31d6c9354c879102105c26084b120721b9421f933b1db2321c49c93f10dc22db45c5854b0bfa44ac7794c878dca13cc21f83af08521d4c25893a91e22321ca6cccf11f9f1dd4a2a4c879f9e3a2435d8c86a9af1b943ca9002a9271dc493254639192518642683daa753337c63f8cdd220e332276cc4c11102105c81c875319fa1dc476c50399b56133a76ccb930dc233441d7842909621b9427784f3267633942b787a911fe225444e90390b21356610894cb0355220676c84c10ea612c4a30946316ee2abc6ac888116ee1d4c2588771120a22149d48ac888270edc20953a9973a32fc2a480a909c535663a984b1265222065cf8acb1982055c2a480a909c62204441889527522392557cb771702337c6518aaf0ee215240548d58a8c73b64260946320a224e437092f114dd518e76c84c12926341c2608ed91eaa51842f4949319ba1d4c3b889050ffa2b240ab927d03025332a30cb9319fa1b849948cfa9eab3b6426084b128c24fc449c86e114de055c7aa5461a8c612c4a499460a92b1d4c3ba93e38ade4f8aa49c7531c5e337c9788acaa8c71d4c6688ce517262afc3ba856f0dc2055c9a753178d5e19aa76ccdab09823b6498b54618ea63c4466e5317a926414498b53f18dc22e7a98bc4b119ba33bca308d069f1b33247c68cd69db31304a498ed909624c5c49c86e11716518c5cf53178ea638bc678877511fe49b444e94d69db313041d78753262e1e042fb84cd099e2ddc07c84250cce1abc7178ed9173d4c5e26083af0ea61e543c386d70dca133426780f90a6a10949948b9f20860ebc0cd8ed90d5e38bc66f83f127e13b662588ed9064a3a2466f8cf1262e1dbaa49c75319a233945c987750ade1b849f1c7a9112a3d5a91dd49d039d18d601c834d0c6937c6a6581a899eb2a94565877122cd15d60a68356898315d42608d630bce15e42ee81810ea612c467d8cf50852111c2218b77247633045cf8acb1d9e05346f8523b8ee2459c65f4cf58982358c2f385790bba15d467d81810ea6167c0a28cf51a0e2ddc3b889050ffa53345644cf58aea341c26084c30af2179c6b185dd0aea4a5c0518cf520a31b845ce4cf58af2179c3b886e50b3e05140c08753120a1ff456481a9014a14442de8b9d0a7e179c2bc859f028a15a40708cf50d5e199c33787490e8248ea67ac7530f5241ac960880585660d5a2bac4c11ac6179c2bc85dd03024a5c3a984b10aea20145bb90510852110c9da856119ea33045cf8acb1d9e34768b380a91a39) (ReplayFast.packedGroup 6 0x524e35d8bc4a91f1aec5e1544397f62fa45e984b91ea5506e3a78e2aa80b1bbc31253f38dc62f42872d0f321c94fc61d183a501424d9a9eac09f01420e929dfc88527a94ec606f80e9045a48729d4c3af26ce00e40c694b496e72dcc6735367869a0d3c01c533d813e02740e953218ca2092a95fc3af20de0e940728d9f045a0742950c6e50bea193c748809d235d41de3a99076a28b410c26691450b7149de3b9930aa4e7073c0e981150459477e3ba877319dd474647c9272a3771cdc399926aa35f4744287519d864a0f5a6c0c301055131ce47f889d1fe11bf63a985f5075e1bf42bc8d630322178429992650b3e16a42de814502b605745bd94b5067e0d1c6398a07235e3604683877320ed360650384b1126e467401c84c523761dcc6c04ec38eb6210a6c0cd811d8630728ddd4d5270d46be67f8ec3187131ce3b886fd0af217d40c885e11ac614cc932859f02ba0ebc49b85a916f652d41a3833f02b605142de85fb23be46bc82889e30072131468f87710ea61bbc63991bb1835347e82887531a3d46bea5a833f235d2436a5a87490dca131433380390d5e03c4879906f11da0edc48651df8bea1bf46b185790322178429983af23be499622391fb882e132a8efc5fb0b3e16a40a28b7b296a0cfc1a391af19f630dc37791bb8ebe1e2c83c8352a35f1d5c9c350838dde51f281cc4b91721347e65f8c738a92461a5bdc34d0ca21d325b9c753196a2e545b98c8c941b12e46f346fd941a281c37e4b1f963e1b6c36e8b7a963f2e7c3718cc0940f1b649f846fd941a281c58f86fd19e61d4c3ba8443088e10a447288831a0e330c5d08c9b097215149ea46fd963e1bf467987750ea623943bc88ff119620ec44e8d07198612e42fa8db70aee34142cf864d293e0514a6283528dfb2c7c37e8cf30eea1b942fa850f017a02744bc87530ef220ec3ca8a491d2231cc9578a3b188605141269082963f2c7c68f84430ee61d4c3d488f1235e40e464551af8ea61dcc3d488f10886111c21491af0972459a8d7cc7920731aec3b74d818ea6239444185f50a92361c2718201014a36040ea4b1f8ea622043d488f11a3e110c64c90891a062c7ca6a9074941b28342238b77141a281c3a99329235e40e48dd85490ee246ec21485f5075e4f046c380a5040216740ea51bb888e32ba81cc7530bfa1dc41d788e511fe232c7f5889d207146be9948a0d140e33bc21487710ea617d41d785fd0ef223fc41d889d235e15249e08623014a08040e881d503020514728ce510b9946be2238cbe96d7191c37c92e526452836506905116d5431e36c86e11715414636c90509a1f343c36d86dd16f1343e5ce86e3197d2dae5b58a0d140e343c67786ef0ee21d4c5c68caf11ca15243d7872106462cb2687c6fd0dca17d428780bd013a0ebc5098e91255e28ec0da91dc96d7283450386fd0bfa1dc43a983af11ca23fc48288cb1fd6227445d8b6b1a1e40e6377878b0f221cbc39883b70da2173414c941a9a1f343c801c549197d343e3b887530bfa461a5b5d28520bd283650386fd0bea0ebc68f86d70f0e1e545b58a0d16ef1b645bb4a0d8dae17d428786d91419323e3708b5c990b1ed4a3e4c7b8ece3522506c0bd013a1b945068c731d2246ec6174b6b8bea0ebc2fe875720ea23bc4768833113e3fac83d83b716d617340c083a30e961d249f94b6b8ada1cf48634a078ea6281c67e8b9719d21dcc36e8b6b0852111c2218cb7191e2dce47284b91106151c9ea4b6b940e33fc2fa8b9719fa1b746874a0798f61b645b586ef140e111c2218ca9190a151c5b98ce69f7b0e5c7de4a07940e339a767d4410f19281e37e86d9170e1bbc5038ca90eae16f483a8c8511ea151c35d9366940f281c50485f50dca417c287853f014a02f47488a3b0cce0934357871d11b620841608323164d3a462fa87470ca2193c8ef859e96d73a442238c7b16d63b3a7f6c25106a13e7e328864d28093a4663d8b6b0dfa3a44767c6d90ee21d4c1d788e511fe232c7f5889d196a3abe37784b91ff62abc3678299076e1ce41d281811fe13a463a9905f0dca17d4287853f0db21dc41d786ef297623943d7871d0d5e199c9d8866e9b3b14bc1cb8b9b0ad131ce04e85f526064b540da8ed10b3e0a9c2be4b6b8db2347c214844708860ebc36c87710ea631cc25c8d9d1d5e23943bc8e89067e220c41d86bb06a213941588b6a98e71d4c99d8c729b3b1dc425c8eaf11ca23fc14c88cb1fd60e841db8aae9a3f17d4687c577293133d698490f298f731ec67d4cc7869e1d3263dcb930dc24ca25c4c1451d212dfe37886b10e392c7e326949e8dfb0ebc05186fd0a66115430c891781ea07fc83744c1898212c437e8dab122e2df45bf8de71709245e26086fd0dba1dcc3a984b1122e333467088e511fe232c44e8db719b619343b18b1f261a30a258fc4b1068e1d349f6856d207217444bc818126061e5248bc4c10dfa245c36e83af0ea612c45c88ccb0dde2c7c3268b8918f61b145cd9039006e008c20b8cc584b619aa5cdc6e51f3d2e262a58b738d762d8672790f2963f331c3588e8892f31b9480149178dba0ebc3a984b119aa245c3778cc50ee6028c25884cd193e03e447288ff11963fac44e86cf155e1ce41db94bd1fe1245e66a8cd30dde1b741d787530dca17dc3c38795122e30841a08979199e))))) (q (q (q (ReplayFast.packedGroup 6 0x1de441d89210d5e38bc93687310e661d649a6835108520934335864d292e10b464a44d78ea6380c26b86bb19051b2605b8d9d08521b2444087531abe2c7c9368cc78e624d32490c881198e38aa364c65b1b3a10a44408753068e02dc1d784d7194e2c7c6668c8319aa2e1466f89050a8a12e49df44d78ea63a4c71789210bfa1d5c83a88ed11ee23c47f588bb25461e2c30f86c909ae328a749c5b32651380e4408e031c572c7c7154e038eae3a2487989210b6623b447885fd25463fac3c586c917021b8c6514d9d816e22043a98b770ef2380c41d86af0cde09346ce83509c0f12e47e44e039c5622063b988809beb474441d83510e6e3676399926c9abf2ddc9944cc796ee3a2235bc56f26ad18d631a86db0dba2dd231accb30dc62e4a2d9cc9f0db633421e5c6e10ed502de1d780b7199e17dc37283cb087e19b48ee80bd00be074a1e5d4d7016e41941d78ccf0bee1b944bc865b079615fc9f385e10ad2131426091dd1c0619b41f692bd03a113062fb86e5017a3a4a1e5c6e50bee535c9ac80b7075e333c4bc865b259e47743368669085210ec35786c71c061d8c1f681cf028a13042b683cb20a2477c2d987511e3516ce8ea8bde879717dc37283af016e333c9ac92cf23ba19b421d86690d8e1d8c260856d0d5e10a46af86e5075e02dc66792cf23ba19b42fb897929ae10ec70183ed03a213f433483cb0d8d13066638634879725e49678e0307d60fb41f383cb07920edc3b186e50bee4d641d78ccf0cb627749d4925d26ce2dec23483a709f23fbc2d98cd5164a2e141918efe816f535c3728191259e02dc04f84c10cce10ec7e592d5087e10a433489790cb60ebc7aa909d076e0f241f383eb1bea0e5c35b8edb1b3a2f1c5778b4f266244141918fa09b3b52647038d9c8d6f1b94a6b8191259e130405b809f0cce10ec7e592d50cd20ebc7aa909d079237d41db843f0852196c35b905123be3e34a2a8f529f1b2c8c64086bf1f351ade37294d703224b3c26080b7013e199c21d8fcb25aa19a41d78f55213a0f246fa897907ce0edc21f84290d6e1d4c37e907511de224c404858d218e1cd493646b78322196c35b8df58ec61aa435284690e0d1ade37e86b71bea3e3493489129beb30a45928df519b53e3651b8f8ca59f17dc3728023017a112c8d74e079c0e23bc47a88930f5e20245f58be317822f94863854b16fd45368ef90510ea633cc6778c890dde4e627cdccd919a6332c6708cdd19021d7437c85fd259d02de05b809f09823e6c21d843f08521abc0c681910cb61b1c3b186350ada4534a39858d112e22643d788f70ede41445e38bff15de2fc45fd86ef216951ce5eb8bdd17be2f645f086ef0bfa18928a6c1910982027c21d8763031a18d42b6843f0852196c8a6905123be4d348eac7531646334c6408b830a960c8c960514d8982027c21d8763031a18d432d856d0852357c3a983af0e960e8414c876f11de20848a68a07164a2e141919472a29b38bc49cc6d91271439619182ba8b671d8c30c85b30a761ab27cdc6e5075e19b47aad11b04b60d341d04f538ea633cc6778b8d212233aa6cecbdd17be3b2c5f04d5fa9521dba3d8c7b10b2102de05b865b087e170a616c3410eb60d8205bc0b7098306340c48191013e19443279031295e4ea205bd4d7078e0f240c48191013e17dc372866d049a096c84e8029006e46bc05b80fb1b3a13042348d9489831abc36385530dca17dc28384b1076e06440c0865b098247547828f5321ca3b2c4778beb113e499a260c4550962535c1e383b7032206043a98f55098230b482894c30ade357a616c76f11de20cc44f9267213230b47cd8c329b3b1b946ce914d0a0d333e3a4865129691ade35b8cd5199e1be46684e03875e0e8c1d293bd069a380a35bccd5199e31f435b88eaa887339c2b78cd2a80b1644669491781d2245a9acc09d0146037c0769358a77b027c01293f0a5431cf49c34fcb9f96380a932d367074118d65bd8635206201d403b80f10e0e1ab2701d4ad275130f604f802f29692436091908a8dfb1d5c3ad87591879196e486865b0bea15e46b181910bc214cc932465b8dfa24342268443087a111ca2185770cb6380c1a39303078e4b543b3809f09f22dec1c280732751196e37e890d088e110ca2185f5075e1e543c3865b293e380a5dec5490a962ef2761c74f11913a462a493bc9c9f191c37686d0998b1dd43b98be6921b1bf42fa83af1d2215e449b8d630322167c2fd85e102b605742d485bd16f652d43a48347121a2ddc7278ec30d5e3312882c6bb0d662fda761cec3178e2f24a028bc49d87152c8828ec317fe2ec4377875f20b93b0ea028ec3176544165fd94d51085393e5f8948f1c9d2436a5a84c526ce26b448689a69d231bf42de92a128863a44701ce032926523c35d8bc9177a28345e04e0396ee380c7274e918aee0ebc1a38767293e2dec748809f2969380e3a78b771c024414a5b90f91c0552de37790f30c4a23d42fe87af179a52ce2a4871ca20b53545e28bfd220a2f9a727cbcf17de2fcc5e186ef21e6151c72752b98e9e4ae2950c5f50aee167c37292a10cce28ec0ae94b3069a096a950c5f50aee167c0ae92a1004a3a42a59c5770b7a39b6736874c9d2317d42bb859f02ba056c328864f1d2240c407794af8c3252caa56c0f10551526635d86bd15c1) (q (ReplayFast.packedGroup 6 0x29c67d8191075e36ac67f85fb0dde23a43c88413186d16ce29984ca8b170ebc0538191199e17ac05b865b1b5617ec3ca87870b662ddc30083b70b162ddc3a98909170a337c93b8c548c030ebc2f58191122e0e941d180a10e964afc2f045b3875e06443a986350b6628bc6308cfd172e1dcc19288c9200e21341db83db20de080407293c48b6718d40c885eb075e1dc448483b7074a0e8c3a5833f0bc2366483b81451ea9162e3a991bb1f1247440a2883b1eaa074c0e7805d040243dc2d941598ee623220a5c5fb2105029e05b865b014e052c7518f9b02b22f345f18be90c022f9c1d78beb0a921adc5f2864d0d8a1d8c23286a907e213e418887070a764b542c580f7074e1d2c1a78efc8b171b14326846507e214ec3b183af031206342c583b71d961af457346b796fe4c1c7e1460197c62d2c6628bb511ca1ea43d788f10a920c947f18fc30e421abc3008be482b3052c0ac8bfb016e2f4c25c8bf10cb63e6c75183af17222ffa300c6eb0ae719342b94159816e052c32d8ea302b23e6c66286010d6e0d1c95c85fd0d871bbc64246b7875e196c05b814b1d463e6c3618cc5120a226445286b68d872f2c81c8be08c0338bc5fe4159875e05645f9458b87421d2c77e415997de2f3c7cd8cc5120a23fc4528feb117e3aba0a5c0b7014e05646878601029632ba26bd327085f0944596414b99ce196c0a58cca88570fc418dc31104ed052e23691df19de2e3467983af0ea60c6c618814b0682241444c94570b1641da0a5c75f06821d4c47287af120a226450a8a11269a163c9d08ffd085e10ac0a5864b0f36231c2a486ef0e421c7419186c2863723943d788ff117e241445d8a1514220d1c26b85490dde361c30f87210e3a077c2ff810d06460c6c45e86c28f470d0483b46018c021d4c8ef8d0f27c5180632d8e9282b302dc0ac87a30c01220e1288b2a8f472ddc3a988810f461cc493647a396ee1d4c44087a911e241ac9a684291abe1e8c399875919da19342d947a3910249aa37fc23b1b01180632d8b77265233320acc0b70c0205622d9c76f0b660d42365c64d0cd518065bb94948ae711941f844d7a1221be432392e482b3135c0ac865b16e21dd43a985730c0212e43658b8518520d043d4906b06a2094459246018eea1d4c5c08c2506821ea4835940906a115ce26b865b16e20ebc30087530eea241445284b90dfe06042b98ff08dff0d1c3a983a7053249ac3978e8a8d971d4c1d78b908c031d4c7178cde89af056432d8753194e1dd45b888ff1fd6328c3ab85fd0dde1e2a0acc65b16e21dd43a98c9f120a23fc4528feb117e335432d8cd1075e3aba053c0b7014e3e6c32d84d702b218045e98bc717be2fa43658bfa8c03029c05b865b09ae05647cd8cc51d461bfc300930d175118067cd8cc51d461e8c300930d174518062b7842d0c02202425c889926b62eba3d1cf9b261a2e9237fc0a7016e196c26b8f9b198a3a8c87c8fe5174d05665e78bc317562fc45ec815917c5029e26b80b7014d17262e4858c8d9715bc25c8601885a15142c684e10b93220c44b45b3849a4c5a2b9c73124d5093e3b98ed882b310b43ad8a26814f196c1d785b30f4622043a983af1456343c482877911fe221444c88bb107622fc2e48c89186233bc5088a15171a32bc679842d0a8a0d049a685932782187c27087390ae215cc0ac80a70a3e18041a8824f05621e7c36886ff21ad17263a988ff1fd624144528edb0b923d4c64d8c95192d17263a98cbf1986306c5c8875f0bfa0d042e486cb0f1528ae5bb88810ea63b645158e2f186528ae3a9890511763b647e78a2b085a30447038c0c945730746028e890bfa11ec30f47a3875e196c2d9819b0c6a1e8a513d29910111e8e4408753120a221444c88a5184230dc65a8c8d19fe28ac513944319ce33ec77f8341085a1d7c8008ffd09721394a0281e50c961924022814b03061fc43d14c2191021d4c48288991db2305c605915f185516ce44087530b662dc46108ccd1c5a332a610cb71184138ae82b907498431d4c71588810ea6308476c8c25207230a2610c7531c5e329a5b8cb710dc61b6c5c04b7199461b745b845b391021d4c6698c210b664c325e0cfff2625135e32d84d7016e3c147c68ea31781325625c8ef297833e6c6628347120a232444c88a511de1adc5e08be88d6f3e6c1d7856f0d6e3f3c2c7818108520514667904f296a19b401087811ea92f065e68bc1085a42249a68c9517c93e6e98f93f316991ade35b926717aa12e45fe4f8d979e2f0c5f186351ea710b47e74f058cb62dce5e58bd717ba12e478244d7816e135c5b94eff996a510c6738ff119f52dce32d8e9323be343c3a98eff260606045b989051132229476d8caf191210b4a2b4eff8cb63a4c8ef8d0f0ea60d1c1d7890511322dcc77f8f53199e413ca5a8021006e0a9c2278ed10cd61e04357914d0ade4e7c7aac1cf03a604540634f53a3be241445281811db632bc7488c589dff343c3a991df120a22941a383a7074206041db8edb195e32247a9842d272215b49a64edb8d6e499c66184b91a0d2dce68791df196a323467d842d16e53a4e6878753075e332c6698e2b99ba329425c8b9119c1380e1e38c7a9b3b15bc7f849218dde1c72364c021006e113a26bc347016e196c1d786c90dae248426b4c958ada4e42490c8810ea6) (ReplayFast.packedGroup 6 0x1ddc15b82b928c1201646487a9109a41ac40283daa9cf0ccc19880faa9cb01848298160a9c7414c94c54e180c2113aa6fc12321dd53760a69386a9b70c1c98e54d98db21b7c65f54c5a5aa0f1c16184029daf02d476b54c380ae0232a5fc09d0146143aa5ec09f01461782a5dd2c9243e141aa5bc17107014ef698f935aa4d7027c04e80df01d249aa8ebd1d70fdd47e61d7809f014203a407591f9277952be08980c6a95b193c21e866683f317ac0fc54a98cde19a4327844e9ae305ec0ba8d70a4ef1d243a0837ea49b1a743a652478766088c92641f9a4ee178492381f901f552563b286a8a91f194412b8668a8a707540e8813325f53bce01c818d27e1270e3b389c28d871b0c779527d8c1e49f2a27d44f1b22514c6aa5473888e1442a2ac43d0af6167a774c7631dd1510e04f80a1074d4f1e05193c6a84f0e441be5409a63e4f42927c18f249d4f462bf93d0a347468c2ef4bd981c62f62a02c3b711d54fce031866689ff012427f53e3a6060e3292fc03324bd4f1e20b8038a78b1d3c744429d8d9a0a72751c7531d454f061878278a77f131428350318bd6161c0c79031275316cc2f050318bd649dc2ee84cb031e40c29d0c18b0bb9255600c92a312a94e7e3b2931f0e994e4e37182c0a5474a8c6d394271e6d4e3e23a84811bb54d6e3b38ee8a63f0d2498f51c180ba47029abc3670e994cc62d892e58b4a1d32951d2e525454c7e1a58038a62f00644aa5313862209e2986c5450c4d4b9614682811b694b662a28484a59b378495fcf97050e3dc295ec7670b060d2c3a652b981824e3a951cf5d284e372a94cc06102c904de09a81370e991cfe39f8f5d0516372a946c5f7248949de2f585daa4db1604213526b845a072a6bfcd7f20c149a636f8778a4bb02d40e8524f8b0e177291dc6df25811cfe14482931b6919ee33d873ea3eb1b7c9be4c718a96152463848df8652237a8eecbbb06522bba8eac38d07f946ee1e491f4a0bb1bbc82e4975803225d28afc1910bc1453e3778ba0a29b32ec25c8ceaa28b039407183d0a1ef00840b2924ca197421c053509d8eca1a92848c7710ee6337a844c3b907ad421e3078daaa0fb1d7c1dc907c922f0ebc0c489168f231e4447f507d8dde0c94767507b90e6222261ec3cd079e30f283cc3b90f6a3a8261ec3af187a029c0c894b520d200a407d84c30c22364a837c55d0aaa03ea451c8a31fe128ae515914498e71dcc63946538ec61d34314c6530c5110e621c859ea0cb15bc82bc8ef11da227c7f590870b9940e617881112141400637786d09fff1604329920e9fdf442c2a84fcb8e920fc27e4c8570f8135ce1768d729f1b512c3d44f53a7262362782c3b90dde4f1a77fc347297e352277ec0a3229d3b6e1a0907c9d5f06040e74e93a59a41ea717c34f296938b62a48d869c0f23244268dc89aff41e49934d5f8dda2fe268fc7750ee62e2a687c11b03a9325684092d906a5321632387610dda156e13186808aa7154c2ad4c39a4ce30de45186ce85c701dc17144e189721382615c1450b2530862a384e097cb073c0e8805902c92f8e18893f497b303dc2b14bcb8eb2432c6db4b978d7a0ca469a4b918d7a2bca581c74f1c5d2b5e1928323160528be38f88db118e2362515c5330999289e191871e942b10a47bc49c38b021d324dfc5290999244e35e83231a6924263778cf4918f23347f58b6a912f0c9446f4791913a1732361c8a1112a202232dc32915ad188e02e81d28c034ee4333458b8dde4182277c4f909c70da41d04413864a1c7a193c4450cd5052e45988d8816f0d040a99076814f029c0c880b7064e052c5f88bd30a922fec5a78b7717fe36ac37785fb08264c0c5d884b5122a1ebc390832315dd104e32d832702962fc475186008297052c32d83af014e064405b83271d4617ac6d585fb1c022ddc20988c71c024e52209ce0117ba1b0c5f0414b8cb602dc1938bef0ee63a8c5bb88c91222029c1938bef1b56052c5f94327816e029c0c88413260636ac2fd84ef0b1622f43a98b77075e06442f588c9120a24444428897064e12d466185490c4608040e8857f014a178425884e2896b1bbc3af878a864f23fc45f88c91222236c60d8c43137e2d7c4e185490dde188c3c8878b0e4207743978327249e12d43674897917a347a2c5c8bd0ea62ddc67d8c3719fe1d7c377918e89df029c2098dab0bf602dc2c583af03224c0c3a98b770bd6196c27788970ee64e54463c201251a073a44bc19126061d4c5bb94d5112e0d0444cc153270d225e6208c190ee2152444b44ef8ea62264277877311921ea4488906b0a92420c3118c29040248ea277c75319be30943b88549068213bc31148999946329c6099083122623c47f2458b814e064405b8b7708264c0c3a98dab0bf6162c3b988c91222420c76c8c388b174c0c3a98cfd29aa1dc493644138ea6162c300841289df13bc83b4897919222dc0c885eb075e361c30f82010bf607446bf8d9f0bbd180605b8d0f014e36ac2fd88bd1192244444b8c6d18d21bbc3c883b70c01225e45e83af0bd61e543c38191122e17ec6878899112e15243118201278a037c07283d120dd22f63b887731a0d225e6618c1b0772225a44cc3af03220d1ca5a857f0ece2dea44bccbf19861dcc3778635919224443c844138b1602dc687875319f6317c3b988c91222))) (q (ReplayFast.packedGroup 6 0x271407580a1005e027c3578a3904fe34441d483a52a8626ac3a48783130219a436e824d2575344668986771a2136c607580ed0e1600bc13f8db90cee36c26a1cd5b287934de1d682e4947b1d1469b4a218d4e028404f83a91a8651fa505c0df003a408a4f7ca21146628f45058a0d13dd36c607580ed0e1203ac017827f014636ec0508db11b8619cc5194db19b621b346e155458142027c8bd55438142027c1d683a4a2f70eac1d24dfda2f637926dccdfd0cea36e294ec6e52539523e377948ea2674b2490f850c8bb71b9433341c78be6111c0e38a3a831f1dcc36d88c883170ed406086e9031e062c01c85db22664eeaaa0c3ad2a820a9493255418072065c9f845db8dd20cc4a7384c30bb6462c2864eb78dce113475b553f85ce54f608b80c4aa77194412b8a3aa03b1b9c88183ad088e03046e3928d0a5218ec80e91af1fa215eca5684a70d8e15a409181250ec607441729539873e1d3280ec4471b8e03041d68d63032207442de901caa6f1dcc36c93a6aa6b0d140a48352aa671d6c9a39326aa630644981552f85de09aaa96c01704d554ae27e925aaa5304144fc84d924b1549e11d9064aa4b2ac40a98a7caa47054c5fb55218eca0e122adc7610ab522ce4598830aa3f0a64963551d876a48a2a8dc2a5207d54663ba87a8a9b71b9c33453bd823608a27cec5470e493d8e9de80389e7b14eca6d4dad9e7a3e746d64f3d9e7a0a1c1418f4a9e7b3cf41468f62aa2f0d0c1a942178c3a085aa8ac5a527e9544e01b802f005200841d79264a95f179c3c3547d8bfa51f2a03c40d097a501c219405180a252baa88c75b26f543b629d90eca3ff0acc00b800923fe2032a87c6e50cdd54362fa859eaa170bec137513b8cee0bec89d4d978a4a365aa84c043081a13748b48aaf81fe02123dac1dd021e1f5a394c7730db2542446586cf155e1ca43da5509922a2394393878ca87f50fc7a78f9705023dc2a1fd43f051e0a147ae543f9e8e0a2479b472b8ee61caa9dbd43f276d541e3a888c8aa0b008c0454d319a621c929cbd39701f5540e373903caa0309f413c8371211d53fe01e80aaa9fb04bc0c254fb87660742a7cc2410d1a09e2896c5c503310cbe896832ea9ef1a1c3a654f5881e147422c54f381c603dc2b24d718a5247ea48fc91f1ae2354a40cce171c22206470a54f182ea3862a77c09905da0ab4850485f90be1f2a857c11f215d53b602a825b29d71b9c33354e984820c2413b54419ab601540729022a80b04748845273a4e607bc0e7538780a605929aad26308b231860088017214d2b0e750832928812a5e5618c6104162a5a561c21304122b0a991d1570bc2177433592ef882e16ca37ac5270a36187a2ffc6f50bfe1e2a95fc3ab0bba1784299841723764fc28b3cad50d7a2de28abc7470bba178421285b2a07314640f59038a293231448a51358222146485050818dde5014201831519e9419603193c69dab01e439f92be9d7b19f433a8fb09a5f0bbc6974e958db21b7c58c4d83838a360a73cc1b50331397603491489caf423c13d4d858d2648526b9c0a1061203ea4fcc51d081e115a4f3c1391b0926761f683e10f0d25360f4816e923f05ec0bc8e5c8e03179c3804899821202122d4c5fb0c410e2e36f916684cf06443a583a281a7034c2d487550ece1d8c4f18a350b7a099a069c0d3004e006c44c89cb0ece16f41c5816528dd22663b3875512c641d447c885501a603bc070807500e601c41099081045a0f6c1c58d911e323b54143894c9123064433dc3af074515c62928233100909960ab937881a7099406985bd13c5034e3b382650ae200643aa85bd13660d0433d889101a605149c3489184ca00642de89d90dbe09943b385710b7a00644f389b30ee23b6233dc0190b7a279c3b887671366111c76c86df13b115c62de898884cb1d8c3b387550b52099451a8267934e27041a08963149227fc8ab80ef01c201dc03a8073004e006c0b2815304ce284c6d5893d04524de410588311cae39e47388feb0cfa0d74991426782a61dc42fe89910ade3a5475e867b112109962d487630ece1d543a28963113226144c789ad133a41d447788f711261fa445d8265076636ac4c985fd20c90996013801b02ca258c4c7891f01de038403a822927ba24b42c78593211a082c2b885ff0c4e05f40bf8e710086042c1338265226922663b38899288a26da44cc7550ec6226483a88ef10663b6c4fc489986821d544b1907511da3fac47788330b5222645008f070bfa27dc6d593dd26f122663aa88989a634c1c3b44a2d80ea01cc514c7490e820e024efd2ef0109258e4ef896294474d543b44a1f80ee01d40398765292a1d241c249df9a6228a44ef8a1f145a1d649bd88ed1fd623d43d788c511de233435e8f070de23a840f5948f14452dfe37381c70cd9288e0338a230de21d6436c8db70c8e1b445bf8cf50a3e1a0411b8d72a91f1af419186e119e935ce0888d7293bf01d403b86a700321b144ef546188864e8aa2ec69f26250e560228394a51b0304946515f8bd6457a6b3c7931acd3ae63748eb894771b9451d48b1820622c26e9c4911ba549f62f2927ca49f17ac92752d78dce523a026c753009944d6035945c8967026c259512985fe44a2285c3b325ad142628587810a11434633e933321a209ba402c67d226a012a15cc805056f) (q (ReplayFast.packedGroup 6 0x10cc2698dad0b66133c71285c523055666181934304fa558c70854a3a97e0a447088e1906de426aa38c515081a12f2278d47109e2389c8128e112946565e8578e22a01b124ca82900cab2b1c44711558f8e26385a686c81510d63432aa4ce1309e2389caa48e292b1e385c8cb8e11050a51c2ac9c4931c45563e27893aeaa93384caa4958f1c2d564638d8e22ab1f13c4713828928e313c4713811b215e023c8128e23092e3844a388e1eaa930c1c08d954b067551c6aa49470ab1b11b423f846b082a3872138c1e700d60d748ac90d7217e203c0098270a2b300340079158a27319c423684651c3e01bc89c558b813208dc12a94131c220a1c8c98d2cab130b7c156828d15a5561e0ed81dd2b0b382c1bb8e1aab07551c711530b824a388c28b85192616387aac0c1791a5955fe696957d8242396aabdc1792af305cc705524983d207940ef8e0b1c1a4924707535b861e00cc09f95790e9a4d6c3b1827eaaf300cc187869727c609faabbc86127c6157c7f08e1f0ce21a3422e84791c4d55d62478e22aae7386485d8e10aae31264047556f89321a4c973846aaadb007405180df004a3884713808b0956388c24c8d371c3d55ae038811d01f555a623b862b1c45559e0ee82f110e1559604c82f721ad45d617782f51c2e45d470a55638506558670c836f1c254bb620d92ec810f116497486710cee38a470980872625557e38d8e269a6f5574087806f0a2a026c038807d1c2e53e469b90d703ba077c0ec8e1b1c4a383404f87151c52490c81454f985d60bb417782f31c2a384ca7c8e28aabb11bc70e805708da0232aadc4590cee389aaacc7151c2d555e08d93051a5a51fc1468041297d554e12083ad04724eaaa02c24104720b7ca0283b12aa655561f18e18aaa7090412183a0a80b090411c940505bd554612282431da9553e38a8e22aa9b4434aa5c3f51c315526205947f0a2e115c0279548a9470a441478d2d2946385aaa4c86b0f7e51fca5f8d2d2946551e38d8e16a97f042c04254a39c32528c183811b202d528e3888e28a8ff11dc2378d2d28e3408470e546386de3862a18c52508b94faea7493e386d238629dbc09929454ebe3898e26a7430a2414082871c4e38446968715203e388a9b5c11105fa0a1c9afc4771b2d35c62748d7098e713a470e42d78cea0b5c63953599c164c2e2db8e24a59b104470c42d78006003c16b52bba36a386293ed0d308b9483e38a8e28a36b36a470681d903c6468e70791c91c35459e33e840b0a4a117a802c68926d53d1e36286e71ef1122e24585029dab16b42d1874c9d83314c54a815717752d2698f92aa94d32d24534815314c52d260a6814f16913ad62f593a09d5317dc2834db3a6223ad26d6cdad1d8213747114dad89be13547104da788164ba26d2c02308d5059e02c81669b47137486f4c7385fa0a2c3e64aada68a4d0c1734a7f87224aaa53cc01508ad28f65028f4f1ee20a0c6f04a05940a0a2c1428da6940b3cdc1488db493e73c6477381791b69266e556815314f11cfe39f92cc932b054c0a78a7e931b0a141458dae92ff18646dd80fa805f36b44c6802f12fe36b44c6802f1b4926366d6828f05220a146d9497f8512368a4afc11d011d256e36d8c7292a715dc9074487890e199a4a4c5490c4d0f860ab9076804b00941f0894892831b944a04933841224ae48287fd034d0f861f08025125600740168165013a027c0e5892f1d523e2436c89fc9257009435d892b12a605342de893292a7254c7544959829a3aa24a9c6d726be25062f98447297d24ae1f083af24390f861f080250d7a1aec4ac86e501d2037c76a843f0ab250c4a5f43e1804a25244bf80e901be0f8411385f1125605141d7933c925700947a3892b12b6254c01284b91281256e4ad802492573d1c012892b12b71af44af492b804a24ac4a9c6bd12b524ae3ba83e1004a24ac4a0c6bd12d524ae36d802504021af4495894112a524ae012874f0e26239483b88cb27d50f864bf822307c2009449785c10d76053449943e1813e4f8c06f801d204600b44bf822302be3554aa283e107d24e1474e82931255252635e894892ff25fc07480df045a55141f48a3c92ff25fc7a3802501d2037c114822d040226341d9801d013e2c0c754814502a63d542fa8a04931b1d3c4cd8995131a1dd471649418e9e518a495c01d005a057c04e89491256256c4a0814d015238624bfc9f312fe459a7a3c0e901be3d1c04f927d04513d1e2f591a09e6b4edc4744c3789721b6c61b85ca9dab028c04e843f0a1136ee07680e90146027c8d14db9813a02843bd877f05cd36c615882af1d09282e1d5944292df1ba48024025a75e009423289e50d7e25ba19ac6e1261500be145829305223cd2012ca0b12de0a44149828b01d6037c00e80a1005e027c6d8802528e2288419a825b1e6a0da47a34025941625bc14582911b6203b407580e9004a037c357939707120cec76a4db19356027c9819545138a0edc52683410ebe46d26a1c21128c534de86989f89a271b949ac843f297d34461a394429417282c9d74a218142027c1a3903e9417282c357884b01da03ac3834a0b9416288251ec09d01421b9c69b4a21944236c451c4a21944203ac01786af04ee03ac07480a1013e28f42a04a218d5e282c68880eb0142027c1d28a210f06350a688ca430ee6) (ReplayFast.packedGroup 6 0x19c422e429f86060ce4155833b0a6620ac710915510c6436c6e08e1505f21b3414f4dc18a6638848aa886b0f7e11dc7ef82c329d2384402083c7010a386cab182ff1c16079c6f54d179c2a08c414ec2f9053920ae338882b1c260c0c19d833907621b9c556482b8ce219f49688e28893f385c71387131c51124e08f808e87e342b44bd424387e234b4121846d10550fc612184931c46127c70f80f708fa120470e8e27242a1a2c1f88e288487124c71182430a32389424f87cd8b4e387a121c4931c463f7c68b87cd1a5a37042498e231fbe127c70f82431c26075c07184972326257c70882551c2d37062498e231fbe090c709809701a238340fa81f71c1609c470d47cd9b82383c3e680971c1a07d4a2e47cd8926388c7ef8d170486384c0eb914b1c4e0a2cad687cca297127c70f83f11c521a2c24a86c6a277567c7084dc18926388c7ef8d170486384c0eb954903da07c46968e0d1c36025c17d87cd050e38641f88e171b8238a27efc10b021e505a68bc671093e387c68b8d2d092e127c70f80f701c654142354d178ce2127c70f84931c46090c709806d03ae03dc7ef8d1708d64b2420484151c42387404d93110086456a7efc2432b5a384a68bc671093e387c1218e1303ae12542448e271c3a0a2c16b80431c52397404c809b1c2a3244710449f8486384c24f8e0b03f6386c17d81d703ea383404b84931c4607bc707810f00da3f7c69684770a2e435c86980f701ea345a7efcfdf105544c623791f09fbf124c7118517093e382c0fa8e0d012e075c1218e1300da07bc707810f03f6386c17d90d721a603dc07a846d1a2f11746eb86710e1238a23f5c46d095a128c71391cf1c39127e2498e23093e383c08785170486384c03681d701c605e46968d171c3607dc70680970fd63f7c86b90d308ba11b40474fdf8486384c07b82fd05ea38a468cd14b1c291fae24f8e0f02f234b41218e1301c61faa68bc4931c46127c7078517021e05e469682431c26038c17d82710fd719dca0c8e26893f124c71185170486384caa481ed03e234b47068e1b02163f7a249c4931c2e1fac9138d2c8927345c71387eb1a5a13c470782431c26075c14482ef021a34642368493093e387c70e867708164d548f092049a331fac4158d2c9037148c40d8e1e9a2f1fac69684ab1057038c04747eb8fd64b7240dc5270a3e38a4710841d0a051fae8988e0b03de383c08381f51c1a025c0fe8e250486384c17d87eb1c4e14fc03681d71a2e34641f88e291c3216bc70f852310e220ac89d8e17050e206c3709368a277129ca7980f701c615a407a946924161ba46bb51318fd6389c07b80e302f2129c821d1471c1d3f561618fd48fd7090c70987eb2086041c70781ef1c1607c470d913b2262387a89dc35d051619dc23c913b002e47b2821c7eb0486384c14581d72086387c33b847926aa56b617d92ddab5e386a821c2431c260a2cad68e250fd6075c8218e21013656bc70d8df3101e4b74ad5c5af1c154b7617d835d04d2004c85f42d785160bf416b5043883a56b407b9043032a4cba3f5c2431c260a2c07b80e32b5a389428f8e210fd611b423f8e1d17b313a42b247eb819e56b471285231c3e1fac3db851f1c421074042803b0086123c70e84e925ba2f62902c0db0486384c33b852304de38940fe81ff1c160d7470d47eba16e1fac06d82431c2656ac338826b04de004c9028e0b06ba386c0f88e5aa40b075c07b81f503fa3834712851f1c42107490284d0ab5756ac71295ad83fa07ccad655af83e207ecad6d45d1c1d56ae28f8e212a5b123c9645515821a0424a0bce0f09e234b2121c2432a2a34b4a319416aa2b090c07a83f11c5238641b7827d0d3a5452121c24301c65064a969416a66b4f8c70d52f38d2609e2121c2431c520fc469642439c1603d4121827904ee1a341ac952d1a5a05e47078e1903da07cc0f892f31c4a386c99a894caa5b389c0438e17215e5642121c0e30042408c1218d2d28bb05e470542438482090c70781ed03e20ea299ac7db0fc6436c435945d046208e41208e111c2a0a6c15582ad266a385aa2ec27928ba19c43468e1f1c4e148c23c845ca82f038c07a9416a2530ce470b5017915e219a1f8c3f1202e383a1f8c3f11c4e03d40bc8e0b1c3244a4709836f04fa09dc34885a5211d44a6ad481791c1616bc70f810703ae01a40fd8e1b05fe07d4706809721ae203c86991291bae117c041952ca25319f4ad2501783de405c70543f19c3256a435786eb01ea44a470990171c160dbc13b827d048a16bc1f855a98a4a149c70f95a78b4e3892894c67505160bf40eb91291c1607bc707810705ae11e4ad2c5af1c3d44a617e81d702f2383c0f681f303e238347128e1b012e0d7413790c11022042442391291c2d405e0bc8e0f1c32405c71380f701c603d480c8e170e2a388cad1c4a7228d405e07180f50e26405c70b55a18022385422f86712689567e3318e1cab3b53a404c8e14ab370b0c19c558f86b209daac3c077004a03ec182958ea7d7042c72e5183804a460c70d958727d638528c1c2f105fe460aac3c2ed05f2460e70b8e29024a14bc8b5426d88f20a2c33b826ca2a319c48a845b38a663892043c11d204613c47079587004600ec02b90af1c3a389c711847b09e2383c08e808f092e387c28b840b010e218c433885b115e)))) (q (q (ReplayFast.packedGroup 6 0x9c016824323e6049470d916b06ba384a0ecc03503b211ac16b84971a590b5e0678359027a382c0bc8e191c1e0b5c709835d2602386a16bc03304f507660678359027a382c00f803301f2039c28985370a5614e413f8e251c4638a470981e91fbe0d7470d8e1903b2022c8e48dfc83b311b424b8d2d05ae46d2067c13d1c16034409480cf0a2614dc298852b1c4a388471181e901363f7c85f40cf803e033c0ec8e230706445c696438383b2388c067813d1c1605e47079305228d0766ad38fdf006a033c23586710b0604f470580d1025207a428c90bf012e45647068e13027e1a82067d04b206e1ef424b8d2d019e384c1c18e17091212540ec8e1c9b0b361471343838066090c1c183031bad033e24b8d2d209640dc3de87e1215a11b4068914523da385c0678382a3db11b406890ef051646d624a8e26a1df43bc0425145850e2264877c00704d1412e09e8e0b209607a4ad3504b827a382c094816e870704f4705806b01a204a401a904b06060c141808e131c3638540f380990706435c7ef8e23091e11ac33893e90fbf1f7c4bd504b827a382c013802d048603ecab5957e9baf47b4714869f04f10e4e0688129006642fc1ac827a83b34944713413d83b204f4714830d02720c4c1c946919c46383c2dbc3f521c504f60ec813d1c2e04e41828301072704ec1d4413d827a04ec01983931c2616dc70f86a102e209ea2dbc3931c2654542db8d2d006604ec09e86911c3204e4706813b027a0344019836f244e09ea348c2931c4e38641b7827b0d2253da2dbc1d901ca48321c9d3a12a2a16ac7128527072601b409c8e0d012e034486b90d30faa42b42d78e1f0cfa508c0254393827238340f2900483b356948258e290b6e00b401382431bae03ec07e83931c2604e4706809701a219f429290ef1c1e07649319424a1df03f4278930528fe365c696504b9bae1c1a802c5ab1c4916de01680270486375c07d85b71c360e4c70990051c524e8470b8e1906d60f8c8a25005805a0e4c7098dd725a2389c09e813b200a1c226ebcdd70b6e386c1c98e13027204f41218fdf202e388c714852d0a52178c82590ef1a5a04240838e171c1e0fa487150ef9c1a3f7c71185291c4214b471285c70a5638a42788e0f021a385c8da90ef0d4d46d67098fdf1c4614ac70f867d1651412e9d08e171bcb489470c4dd78b6e386c6eb8e1906d646d26ebc51301ce16dc70d83931c2601b409c8e0d012e034400f91910faa435c3f890ad21a6375c7148de50a6214a470f8e230cfa412c00b804b2742385caaa833aa097144c07384591202412a6f2c1391c1a025c06885130726384c03691910fe2375c71490d721a6039c094801f1c42379471285370a5a387c711867d081e455422c904b9a5a11b40454dd7825248b22dbc1391c1a04a46eb85b70fe2412c916c53b0a6a38946f28e20a09716dc3f88dd7202e04e470683b70726384c09e813b005a00cc9668671245a401470f8e2725a2412c0f180d1025200d49db81870a3a17142688e20a5a3090c144828b1c2e55ac69652cd8e12375a2dbcdd7202e04e470681e30726384c0368097027a04ec068803523224b3471292d10a2e16dc70f52d1806a04ec09e8dd7027238340f1809701a20e4c709806d202e464401680270486144c07d92cd1c4a20441db80331c46462c08f8e171a5a0a1c3848671217a412a966c5190a46387c91695752805405e013802d048603f47ef80fb0a5e388a6ebc1391c1a0e4c7098027005a090c7148dd701fa3f7c07d8e230a5614b42948e1f1c4a38842e39016a097493470a5017a666405c3064dd79c5204e470681e30726384c036809701a2412c86b90d30b5e387c33e91671bae117c70e846d002e429ca6180831a59412e09d81390a4e1494712904b1c3d49369fb82a88727518c1c946a18d321a843a6522781aa38a42928671012e1d8c3a686871c4e11e495d87a0a2eb388c982811f1bfb56047074dfb806609e21c9c03304ed034606882eb006609dc06883931c520bfc99a47c988ee5574696479f9bda382a1c9c02d05d6009c0688035003e00cc9b3858304f2035634b924c81a30bac70982fd1c521c1c70982fd1c5214d471085391c3e103c29d8e25004e104471182f51c2a0bbc70b82fb1c36036c06a80d1025200d400f802d26ce0e741c98e0d0b8e37943f787f321a621ec2a68e1d0f923844119879f008234b491f955d2ab5104617e8e29048614bc8ba43dd8bf610448548e0d025216bc70f847707ba38846fe89f887bb42a401a836b08220bac6fd8e1707c60f726fdc2f31bf638a2903c1eb236a0dac70d520583d207940f58e0b1c1a4b3470d51ed8a3614942908e231c3e38840518902a2db146c17f90d68363386c0f38e0b03c638340ee8e0f236a45b41b381b107413f561808fd491330a1c44c51cf8e2212b471351cbaa9a383a483c53904860c1cab5801d004a241c713515b8b8a181a8a8c6710cee389c25686c6a2970c4c08e911ea1df12ac092808ea03f0c1c8774d7185020a24708901f1c4d0b4616a82d1239529e66b88e208fa31f440f581df1c36383caaa92068fa311dc7ef852500de0be404c919110e21f5c81b87b710d6452c3e8867d1c264d0c6a28e1106b2010404295991c1629e44a647d181320be4292806f1fbe1f428a5c06f1fbe1f5c43591509b83) (q (ReplayFast.packedGroup 6 0xbcca8a8d97010a384c3db807521d208d2315ce1503ba559211ac24305e608d46cb8e151ae6384a1f8c1730b4a16c49ab40d181a2047c6968e271c321a3c707808704860fc4341868902f255ec705836725c90fc6068852f235903462978e2704861ef41f88e1705de389c34d868f1c1e545429784a70ad21b1c31586710d16389470f80d103be1a7a34dc52f04861a6c70982871ae234b23dece130d370c4434693da8d1f048c29795a28b6f010c020913a897f198c708449fa3b2386a245c41509150fc6713852f024a0c1c253856506160e4e70c8125242e3a7c3748338861715942f7856885af0d641bb92171c360f4c893427faa96383a0b7cd2d027b041c70795151c2e3f7c71182430b6e3862094c86113f103560ef932c81a3148c70f84911035033e092901e810f00d409e8e0b019e387c34d8e0d010e144c291851d0a2e38947108e230bb2132480784551c1e15642499580810f04f47058027005a090c24f8e2501aa04a4714853b01f645d4043816f1c1d021e0678e1f010e384ca3f802d004e04a4714849f1c4a3cf470b827f09e234b46978671027a382c068806b01aa1a3c63091e503ce47bc70d427f825238a40438e13093e3894013802d02de383c2788f3d1a5a0a1c70b416f81aa04a47148c61093e389434780871c26033c70f813d1c1601ac068801f03b605e486b8d2d21a61faa094c13d1c16007c0948e1702de383c0bc90491a5905be06a849f1c4a04a470b813d1c16021c709868f01a2033c70f867d1bd904a60678e1f010e384c33e849f1c4a0354347813d1c160344013802d27421a7c0ed8e0f09e24624696936b1c4503560438e13019e387c09e8e0b01a20354094827f1c5219f41388e1b060a0c2c70b8e1527421c5485e8e23102a21ac99991671c42402470e412981f2021c709849f1c4a033c70f813d1c1604a40668fdf2a2a388c70b82d7060e0c040b78e291c2a1f8433e83f084ff021c709813d1c1603440948313061a386c70a81e706ba219206ac0871c26127c712869b1c1a04f470580d102521764710809b01aa09fc71483131c36079c8ae427f81aa1a6c706849f1c4a176471085c5010e384c0678e1f027a382c068867d04e212fc70d86cd0616385206ac0f9093e389409e8e0b025203347ef95151c46385c16b8307060205bc7148e150fb621cc13f40878726383c2788d2d01aa19c409e8e0b00d6021c1818e172a2a03441848e1501320c3c70d81e721ae434c34d8e0d028204fc0678e1f08ba1d8c23c87de8727021c06a83091c2a026406883031c2e545409e8e0b061e386c0f3801f02f234b489c808c84ff1a6c70680cf1c3e17142ec8dcf1c41035604383031c2e545409e8e0b061e386c0f383091c2a02641c94087893e389434d8e0d028204fc09e8e0b01a204a4019868f010e38a406a8c6104fe0d6485f81e726b6386a043c7bd019e387c09e8e0b025200cc0438d2d08ee37ec338845d10ce40dc13b835927d24cd2043c69b1c1a050401a801f004e00b4019827704f24e7c34380872ab11f7e3a686871c4d1ef624f8e25027a382c013802d0486388c8c4852d1c1e03ec08f95808d1f009c016824301fa3f7c07d852d1c45127e019868f1c261ef4187958f0d1e384c3de830f027a382c0f4869b1c1a0344094849f217e02641ce8e14893f00cc24f47bd8d1e384c01987bd0fbe545470b8303093f127c33882788fbf386c3ef80cf1c3e04a409e8e0b0f7a25343f1886b0fba1a3c70981e90d36383409f806b01a200cc85f95650022385422f83090ce24aac13f47df819e387c094813d1c161ef44a687e310d61f743478e1303d201ac06887df217e5594ad047df8d3638340a095151c2e0c0ca808671093d1ef63478e1306b204f406785fb0d3638340a0803311e609ea347c13d1c161ef41ae868f1c351ef63de8e17019e387c4228e290cfa1f7c09e8e0b03d20344094849f22b242fa347c7bd1c2e033c70f88451c5219f43ef824306b21a3c70c47df827a382c0948301060a385470d835d0fbe25326f6c2711c3638641f1910c908b1ef470b813d1c1607a434d8e0d01a204a41218307202e318485f884506ba383c70d83e9024206341134c618d36383401a8c60908b1ef470b8307202e04f470581e901a204a485f817929e20d74696914b1c351ef609e8e0b03d2033c70f806b01a2007ca8a87bd1a5a13c470788450fae21ac3f5c7eb0119211604c88451c29375e33e93a10d3d211634d8e0d027a382c094839d1c360d744a6884524a51ef6a8a813d1c1607a40678e1f0d3638340688035050e1a7c33e8e290f7a318604d8e210a6a065c26847bd827a382c06881e91c3204a485f817906b20d748d1469fa4c6318422f469b805a009c09e8181006a007c9b38ee08d2b4c146fe4685a2aa388224fc0cf1c3e04f47058129004e00b412180fd1fbe03ec711852d0a5238946f68e2083b314ac71140cf819e04f4705816d027a382c067849f1c2638641ae8e1b1bae34b43de81d90ce20d6406882430d3e1a1470b868f87c60f42342c1d90d0a1a5434d8eee8d0b38a43898e2703b21a3c3428eee8d3f0c141858e171c2a545414393b6893f0764067835900661a7c34990fb093d375e0ec8465003e02323dec1d9006a007c013802d006656a4714869b0d2a3bc21c1ce1b25ea385216bc13d1c16) (ReplayFast.packedGroup 6 0xd6ca50426d881e485c1448d2d08be218c43390db108e0b5c1368e0b02f209fa16bd0fb29d2345a136c7eb05ae0ddc17f8e1a83b311dca5f416f85ba386a09ec13d1c2619c40948e2702de4614714867d1c3e0764964826d1c46374c808852b066e0c2c922426d82de39bc13642e3aaf6383a136c1291c4e05bc8c28e29027a384c33e8e1f0ce207649648e21051234b470a826d1c3a485407c833a84db1b3429f8521008611f46d6940682df04f470986710252389c0b7920b067238a407c867d1c3e485470e81d9259209b47118dd306161b94287426d851234b423e890a83b304a48da416f8252389c0b781d9092a387a0ecc13d1c2619c40ec416f827a384c198867102de387c0ecc67d072e38a20b7c1290ce204f470981d91c46090c964816f0a6e09b429c8e2884db3894710851501363f7c1e982891a5a01a417e95551c361e240f587d510920f1413186ed167d05be03b816f01f507663388e2704860344714867d1c3e14ac481849102df00c4235413d8ce20c0c9a19345027a388c90b833907624eaa09ec671268a385412183971c520c0c9ed81d91c3e0a2469687d110563892094c2891a5a009409e8671092605bc70987db26860f44708804103b2387c33984791c52021429a87b7025238820ecc303051234b43ef81d882df04f401282430cea19dc7148e1f060e0b8a09ec2891a5a05bc03a8e130516259470c816f027a03c488f413d851234b403a8e13051601dc70f813d0d5e021c1218e1b143e0bec27885172af61a4470c416f851234b40b7828b0522384c7088e190606426c34790191c1d05be1368e29004a1abc14482430f3e11a470986a70d3a45c407d8e1502de0c1404c90bd1c36203c2d395a91be63892234c79f04da009435782891a5a090c8b5851308d2387c7e58d091c4614a429691831c423894686909b1c2204f44174d0d851234b404d84790fd604f43d04d09851234b423c8025010e3f7c4178e11213608e43b292ed1c3a23cc021886b0f7e52fa3cfc025051234b4121879f1c261f6c18193431c220f444178e1f12061f7c7114907a11e09e2417c2891a5a11e4020851322fd1e7e1368e29051234b412182fd0d3a45c470a816f217a42dc3db879f1c3e1494278479f851234b4ac682891a5a02140218e1d082a1224235469d85fa00941448d2d048603e428983d109e2387c481959489e311e458543d1851205ba136c025051234b412180cf060e388c07d8fdf0a2614e429a853b1c3e38847129155013621a486990ad07a2124c92b80411c224d0c1368e1289270a24696828b0522384c9a18e1087a3090c01280cf1c460a2469685351c4214e470f915510d61efc43490ad21a6026c29d8e250a2612047ef830704da384c34e83d12946382c70c90191cb50f461448d2d010e001402180411c3a384484d823925da0d641ba879e84db0a246968087048637cc1368e1b06b255ec1e882dd87d2383a144c9070ce2342414484f11c2d0a2668489070ce220bc70f84931c520b74713802500e2090c6868e230a5e402c07d8e1d06220c34238840b1c26385414491e12179343616e955e920f0b747138907105e387c16e8e271a5e384c33b84931c520094038824309e2385c38d82891c4614bc80580fb1c3a0c342388e151a1a42f2278c82f1c3e124c71482dd1c4e00942788e0f00e2090c0678307129a388c07d8e211fbe145c23a853b081e389422c861d21a6222c2a893111ae3015c8114d2f892638a416e8e27004a01c412183112626342407d852f1c46501438d91289a130b747138907823a047cac1482f85ba389c2498e29120e385c417811f2b2120be2498e29120e385c29c82dd1c4e00942788e0f00e2090c07d82eb06220c341898e131c2a386c14482371a5e19c4135880f105e3424708871b2b26464a697c4931c52241c70b82dd1c4e34bcac84d3781164b9c6d24d2f823e4032249c4932b2d318670b8e1112af0c04acd47e385e6435a3e4c33905560a722d9c5b31c41124e3f182dd98c238a416e8e1f0932140c011808c85bb318471484931c2e53e41b38e231fbe13c470782dd1c16076c0358517095a530c8238e1d1c2211bc4ab90d721a61f2447991511c25255e04c89571c2a0a04709868d268931862498e1706ce553a249c4f11c1e55b463084931c5131861b38e2309e2383c1218907129a387c69b8e208927257c1b391cf1c450b7616e8e2306cf12ac24942dd85ba13c47078e211a6e0d9c70f42dd85ba385c2788e0f2ada090c4a68e2905ba385c08e91cf011d253629a83072ad50d9e16e8e17023a55c216ec08704860b7470f8e190932023c0b9808d01ce16d41b3802320690b764a68e1d00ae0b724a6c51708de102c70c84f11c1e021c121817321520d6470d845710ce211c92948f38a2e11bc8e647c98a2e023c852808d01ca3874010846f081609e433884588d07387c70982ef00de3f7c28987151c5214d429d8e211c4a026c20787c910ee021c12181df03d2383c70584f11a5a27e4434886b215a1efc34190ee90cb077c70748459c5214d4710853b1c4a1f24207809b00de3f7c28982411c2a0bb443b881ba4921fae0f481eb2b091f7e3ef85391c521f843f1c7111c4d1f86aa892f28fbf1ef412193da8fb7090c8b587bd9a8a1a6e0908e0f0d1f38641b7945c8d070d640b942358082))) (q (ReplayFast.packedGroup 6 0x10c205847302de495213fce291c2a026418a82891a5a1b34207816f161a11cc70e86631c220b7c0d8c2ad15b505be33885252a2a0a246968069010e090c1468e111c32198c70e847308b2434c1f890d703ce382a094c075009654541448d2d00d2090c0948e232186388404d81b11c3e05bc28e840f05260a340688e111c3238a499c90bb1ab60dbc17986711c36382c0f39478836304a47118075048614ac07d8031004a389c3498491243d05be0948e2300ea090c0b78e250a5a35cc07d8e15004a034413f416f8252388c02582891a5a021c121816f08da11e40688e2903620bcc207851d013654541448d2d00d2435c869845f05e6545404d82891a5a01a43eb887b010e090c1368e0f0d1e55ea136c63d0dda158426984bc82df147404d81291c4601d40259515051234b40b780d11c520bcc40d87a11cba19c402093391c2106c63f581e92af105be02582891a5a090c01280fb0a5e38a433982f3240a433a094c04b062a04a4aa38e268253012c094813d8d1a483a094c7e11c3e012c18a82432ab209e442293da80970a246968e170252389c025816f1c4604f470983030d261f7a09ec16f1c46385c025807704860a7409e851b0a2a38a47108307014603ea09ec29d1c32385c0258077048604f47148307230a03ec1f19544827b385c09e826d1c2a0bd40b78e231fbe0a2469680690362026486b880f12f60d6414e804b00ee021c121829f1c42028c07d83051c360b561ae9578853f09b470a82f502de388c7ef82891a5a01a40d880990faa448c11b86cd054106c61368e191c2e47dc0d8429d84da385411b82f5051234b470c816f1c463f7c70b804b00d203e428985370a6214e47128e211c520a7490381e91c150a7604c87d522461f22136c2891a5a09b41418c6084db05bc7118fdf1c2e012c03b813d0486386414e917104da144c29b85310a7238447128e211c5208cc04d940b05fa42b416a90a6853b38640b78e231fbe385c0258077027a04a471382891a5a01a41218e1501320bd485e880f215a0a7c14e80fb0a2614dc3ea8e2505ab481c9f78e0a853b38540518967053a388214fce1501323f7c1448d2d00d20c1c1828e291c3606c48b6429d8d1609fe71486cd12d509b64ab8e1682df385c12181291c4e012c295826d1c2605bc03b91711c2a08dc09e833b066e0c141558e1b04fe203486d829a84ff25ec1ac83891c3109b6181869327b505be0948e27009614ac24880d11c52090c03b91711c2a0be41858dd309a608dc14f84eb09f6388470e85210d9a103425e887922460a82025c13d0252389c70f804b02de0344714826d094e1594185827f0726134c29282891a5a0c0470a829f09d613ec7108e1d0d9a11cc25e917308b109fe207840b1c420b4470e426d85ba04a4713816f0096387c1448d2d04da38841688e1d08e6387c0948e27009605bc1368e2105a2387420580d11c52149409e82891a5a01a422c827f21a6379414e833b1c36383c18081070c550b4624e8bd8853b05bc1448d2d04860a0c19b82d11c2109b670f812902de03447148525009604f41448d2d081e09b40838e0f2352116443190db06760cdc18082ab1c2a08dc14e427f8a4a20142b882371c223f5470a426d813604a40b780d11c520bf470f8525051234b40348de506760cdc70c8301055606c470a87d50d9a08dc8df416f8096387c09e82431c4609b4710827f1c2a02848b8916b1c260b540398e0b051234b40b78deb05f60d6a0b7c1db03ce05ba13fce1f027a0a246968e2304da38848aa8869215a0b5c1e28e1305ea25ec13f8deb07a30d6495d8e0a878b0b5c14c804b048601d418192d5272d0b5e1368e211c3e388c16b82dda212384a16bc299027a0a24696915510c6436c11b82f51bd6461470c8e2903620a74182912484db387c7118517051234b423b8fdf009604f4034826d05aa385419d8e19060a386c0d8927d2ac90b56121942f22e109b60258243014645ac7098e1f027a09b4714830701f601cc7058d1904ff145c1448d2d1fbe01a414c8e1907c6386c0d8835d2aca203c4bd426d8a2e0a246968fdf00d2021c12182fd05aa0a0c7088e1907ea0f8c7078e1b03ba255c70a9565101e243c1ac957a8097387c07c804b0676458c289813d02520a24696826d1c26552c707810705ae388c16e8e290a7614d413f8e251c42434c04d8df306b7555470d42dd851234b417e82d50506384470c82c307c638540d887d11bd616ca16bc2891a5a552c70781070a2603e407980ed00d2090c068918b0a5210447148e251c42077c04d90cc85ab0a246968fdf26bd09fe1448d2d01a214d43428e2284db458c3c2878101f209fc13691ca84ff53a484d82e684db0a243478d2c809703e4025833901f20a24696826d05aa38441418e131c324064707868f2aa643ea136c0f905ad012e09e8e1f051234b41368e230096482c8c285351c42455443587bf03b2010470882d5053d012e2898e1f051234b409e826d1c463f7c23b879928ce03e4714804b1c2609fc71085331c4a1f4470a93fd05af0cec14fce9f1c3109fe2898e1f027a0a24696826d1c4611dc7ef94670f3238a40258e1309620a7c29e426d825204f428980f901e603b471382891a5a090c068918b0a5238a419c8e251c4216dc155826d1c2609fc7088fd51c2a1b3447d427fa816) (q (ReplayFast.packedGroup 6 0x382c0f382891a5a01a400280fd10e21edc07380e101be021c29f80d11c2e049c70c836506e203647088041051a555c72e81299c3e12046c240d984724bb2068c00505121a6c696404b802209747334011800a03f41448d2d00d2021c1218011024a04847118e0f00962184068957b0d1e3864709836b0b5e386c70f81dd05f611dc69e40d1800a4c2c008404b800a00441448d2d0096384c3de87630b4a423c87d956100971edc1448d2d00960a2c1418e271c22386404382430cb20fc2025c0050022048470781251c460a2469685af0b56387c712851703be012c17d8e1907ba386a008d5a51c2e034470982ef051234b414380d90f6e218485b8011025208d4135801708b504a606c87b710c2004470b80d11c260bbc1448d2d000a0a1c85b80871c46049c28b8457002e09a41ac81cc802303643db8e1701a2384c17782891a5a11dc71182350b56004471240d9810e090c0b98e1701a2384c1ac900505de0a246968287000a148c02581df1c1e4c14a3f81d9228a00243d288148097001407e82891a5a01a434f82351c4611dc02540d1810e090ca3181728097479400181d88023148c430800501fa0a24696806908ba117c23b8011260a21944384005800a387c2d780051c3e05bc06c8e150142034471180051c3e01dc0258243025203ec186920e8253012c0028e1f01a2388c29c920e81b3034471180d9000a387c02581291c260bbc1448d2d050e54540348099276e435c33887bb03b6387420a82372806483a11bc2891a5a012c0948e13050e034471187bb03b6387400284891c3d076e021847d297d034606c80051c3e01dc02581291c260bbc1448d2d050e545403482430a56076c068802501f60c3470a8099046e435c9db87bb0ce249448088e1c846f076c0028e1f00ee14ac12180d1004a03ec189827e83b7001470f852b00ee0a24696804b0252384c143824304da09fc97a8e1503b621d4407829d2145076e13880051c3e14ac11b867108d610240ed8e211c52090c03b826d04fe4bd470a86cd01b245dc25e423783b6388471480051c3e14ac121807704da09fc97a8e150d9a04a4709823700960bbc1448d2d050e42f440690db054109b60ed8e210136001470f852b01b201dc02581291c260bbc1448d2d050e5454121826d276e0a7c1c1426d809604a470982ef2a2a076c710809b051234b403480d90fae21ec71480051c3e14ac138867108d610242d78e0b02f209b4707429f81b2012c0948e1305de0a2469682872a2a021c12190c106b20b5213fce1b03ce07ac9ac42719c52001470f804b09224eba0edc0051c3e54b43388129000a387c0258e2903b6386c06c8e1305de545413895aa83b7001470f852b01b201dc02581291c26545412192f52b0e38547138491259219c4ac581b18b5e05be2d38e0b03d2389206cc0d91c16144c0028e1f051234b40b78e250a32388c2478179208505be00287cc81b35694002c16f01b200120b7c087048609fc1ac9579000a09fc0b78e1b051234b402581291c260a1c17781b11c4608d4a8a8b0b048607a40ed8e251c1e3864ab49476853b0d64043824302da55e213fc1b11c460a24696804b2a2a04a470982ef050e08d427880d11c522c2c2398e1d1c4e4344710852905a108d633e827e800b0014039829d0a3a148c71082351c490a760d88e23009604a470982ef051234b414395150d3e375c13fc67701a238a211ac1b11c4614b41448d2d0486430c11a846d08e655a46398562846b06c4711804b0252384c17782891a5a0a1ca8a8d971c52034418686771c2a42f440a90b710d61edc22d8009113100160d88e23009604a470982ef051234b414395151c16386411a867104fe38a4068802508f213c42918e251bfa18c40028e1b20520f94a454005850e0d74a858811216e40dc3db93e9000a226213fc04b0252384c177951504fd08d602581291c260bbca8a82351c5209fe2928dd6846b382c0d88e23009604a470982ef051234b414380d10a5e19dc51890cf219238847128dfd0c62324470a90bd216e1edc9288e1d093613a42b141b188a2012c0948e1305de0a2469682872a2a090c9b5868308ee145c7148b0b0ce206c470a80a1061a03ec0398e0b04fe247411a427f83ce09fc70d41b18252384c1448d2d00960a1c17785172a2a11dc585867126d638a422886830362127a13fc1e923de389211ac06923c906c60948e13046e026428b82891a5a11dc02582ef050e545403491e50a2e0a246968477009604a470982ef050e05bc1348815216e1edc44c80090f4905be0f383d08253012c09483111c52553c094804b051234b40b781b10526129c71341b188da0c447149515051234b43898e270922127470f8e1d0a4a102c0219459010905be09483111c52012c9d78129061238541888e29009605bc70f8693243e4b242108e210d9a06c469f89c31a8238620d8ce15062a0a246968e1105be0a340d8416f82de29e409483091c2a0c4471486cd02de0c3c70d80f90096545418a82891a5a09fc3318e11103208d41ea91a91c1d09fe1448d2d051a12fa0b7c2891a5a3874239816f02520c2470a804b062a09fc69f95891c2109fe1448d2d025203e43478e0f0c7a182c2b1416f82520c4471485250612385404c830f1c360bac07c804b2a2a0a2469686710d0e09fc71082d11c3a) (ReplayFast.packedGroup 6 0x1c823d3c14f14451a763a787a7169a1b9c81e85ef0d3a3a223d3c6e127891e9634f8bfa8f43524c5cd82408f3f2e5c576470f8e1e0f5a34ac6950d211e6637491028d2b14fc5fe86a717a217bc32182010b7e2fec5e287571f4a23bc47c88f10fee224c42a81a514f6088c5dc8dc9169a421c34a8dc6834b1d44700814f0e26163c9bb8593169a15b45f384290dd217742888181014a0692389c6e10f511a5621486948d4f2ff470086df29362fea34fc6bd15d91a7636f8bd08d370ca4576469590122f9a348c5bb17b91a3e37090e48d0f1b64484468582ae164a341c157034d18c637786f11a0118ae68286ed1a0d182e7938ef902f2378a2e7c5e90dca131421d850e84a714bc2b4406d850208cc03682b3008e025440691ff0f86201c3cd919b1162094c1a286df029241da2dbd13d02e516ce32386f90d0115c630b8eb48acb02a47fb82c08abf3d4c38e453d824208b229dc6f11d42452434045398d6a321229bc3af032252d2296c37f07020c3c48345138972228c36745098dbe38b227dc751269d13c63ad876a89d3152491d44db8ee241e225fc8dd1186156a218c0490862217c056439380de0e4a25dc43f2a1d127e15982af1e8112764cd814f029a2f6a064c1150191124e28885e909a21422244c79327b111a629484c888bf135426d918688b7147c97e445983b2145ca2c445183a201640e7442180be016c0e94415a32a47641d04411826606621ffc13303da06621fac11507e3016406243dd995e1b8c5c643d18a8e34d21e2c3c507a2363c1418f1687a30a341408d8c878b3c546c582871e250e4e6d385250f4d0e1e02a808c870748e433543718ea6401a1b7c36f1efe3d641418e0886df26346e182911e7d0dae6df861d1b790da698192d5078e04e49a28384864f1934362832686b708248de430b876a073a184c75719d21d5c5f58757165e1af43b788ef106616ec66681531a950bf60418de085c71cb4a0d42dd89f2548216bd4ab07410b5601a802302bd0b461688aab029a2f5a168c14f02a629da150cb950a922de214fc0a30a664c6a008c0111c8238d41568e3c853b01ac0378e6285131dec3c183fe84ff156411742719dea3a9c0bb8dde84db1c3438c87171f4109ae3c983b32549090e25c8ddd0b9d09063588bf4846f0d04a6e42358dc64bda118c6d91c9d077637686b30e390736373866c836340bc788416f851a121209ec119018504a61d79228824f1dd43a88bc081b71ba495c40d98a3207ac43840d1826639e2043c10d0fc5012e1d984028013146408284d90b8e06143f987f110f61f1c25d8009015900460088f8305623d2a008c2b3055e3d12007c10f242500360018007822e0b1498c400589e64d02001c0111c160a246968e5b000600140908e1705e2386c1768e1505e638a41778e1301b60a2469680072aee1eda003c0050242385c0038e1f00060bc470d82ef1c26555cab9400780060bc470d82ed1c2a0bcc71482ef1c264f8c2af4003800600447058005051234b40b780071c3e1464ad340078022382c00282890a2e1a52001c0071c26000c0088e0b051234b40bc8e191c1e0da48e44007800e3844119800d001e1edc85b82690006001407e82891a5a01a414e804b10e1003e0038e1104660a246968041001a000c0088e0b000a03f4073808502f2386470793050242076c0ec84811c2e387470f8e2703624854338941326024562003c00d0022382c00280e1051234b404381791c1e4c1400787b703b638740038815215a21ac068809901363854a938e2081a30a2469680050022382c0bc8e0f260a03f49f78e250b4e387c23b91e303b1001e00680050022382c1448d2d02f2383c982800f0f6e076c70e8063000e000c70c83e5070d001e1448d2d03b6387400280e101be021c11880070072076420a8e1e801f000c1448d2d0022382c006800501fa01a485b804b10e20a740f090a3001d012e04c8097001f38541ce8e0c801b00447058005051234b414381cc800700447058005051234b40e68003051234b4006828d050e034470882391c25003600280fd051234b403480111c16386c0f3800d21ae203c3ee800f1c260d7406c801327d1003e00182891a5a003c0208e11047200140728276801f000c0088e0b1c36079c1448d2d00d2001407e800d10e21edc0258e1d01ca021c121957b1c1e4c146ad81291c2100360018e1b0022382c00280e501c2021c04c809b001e3854710800d1c2208ec8328e1d01a2012c3db90b701b2356c70940d986ba09a2068c00501ca0a24696828704ee384a025c005051234b4043824303b64c14171400d800600447058e1b051234b4146800d1c260d744a7400dab3a000e0088e0b1c3600141448d2d0096384c06c813d1c3a05bc04380991c2a090404d8e21000a03848328e11001a000c1ac80111c160a2429f80d11c2e049c09487b70fb24fa2094c2891a5a0a3400280fd01ce0214aab8128827b00447058005051234b409e81cdaafa385a09ec0d9013238540088e0b000a0a24696816f027a2184aaf8241000a03949a292f303b904f61448d2d0f6e4944713813d268903660088e0b03ce001407e80e5051234b4034887121ae1edc86981cd01a2036470b8e1d03b649441468e271c22500499c81dd9c3e19c447941cd8022382c8ba800482df4c1472d40d98022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c06a91c497b3038c07b856897a33f0c9378230978b36c40014bc182e607bc7914bb981320bb486b462b8c6218aa408c81122e627e248cc9191d412ebe1048f5e972f22549bb4b4d91764ada37ac2f30dea42825a4c75b29492c2e2de8c8a95db15243924aaf8e9e3ce253dc3911ce929e63999438934719144d14a238eb21ae43b44a1f8d8a50f24d2c64d0399244e0828912934710a40e649a18db2506a4cfc6470ab5266e214824d0399265636c8c50931b08240d3497b8db2541a4b5c32914bd25964ca8ab3029a2f824afc6df205d2536016815e924f1bbc36c936882871d240a146018db241da248d2d70c01121e2488486923b03ac98f876721722d22290c521217d244e26c851521bd1fd60d387f90fea41ac44e8e50921f05fc0418b2c92071aeca0d48fb82ae532c34148a3aa4a053c0a68bde91332d041948c6c90f31d2429648758db2328a434c74906961802432d3e5298642bc28848458e1e418241cc6d915950bee36c818a85ef0bec17b8f5a905f19343634215842a31741048abe88271b8420945b38eba16ca1b4c34b06d120ae291845c90371b6480047a580661e9240cc3b31dad2056143932a90231474a3a45cb891e172a407c4d528e1203628b9130900f028c4a6480583de438a21cc5f308711fce01e8aae8e4700c439147eb8bce4a021fac1bd07e90ffe0d683fe8fc70464a9547e18ee24b823efc771290906e623781b88fbb0ebc77941f98afe07e23edc7531be91f5e3a791d08fa31d4441c47a5803e40c23d0c3b129891e7e37089128e4700748fc47198bd24efa34fc64f1f3d18ee2f5937e816702cc76345cb8a56467a2b5c3ab27e1153e08a925a8a871d3c3a98be888bf017c84243df855e53fa1e8c3df07d61e1a186c30d24e10c7e3a18d1484db51b47d742418bde1b942ac843f0a0d085610582131525081e2b5908c834b15bc4828fcf114a117c2e5418b842a06940c5831f0402090438c418b84da2fbc0c58bb9040e0c7e391869e834b1e941368bef03162ee42a187230dea069210ac26d17de062c5dc854f042a1c8c313424183162ee418f826d17de09045ee87230d3e084453d879f0dce0ed41e8856f17ce17ac8bc43d197f609b45f7824117ba1e940c5863b17ea1dbc47788930dce2ee4391869f042229ec2c6858f085205149d192d307a11e7e13680a68e471e942b58bfa8e331e945fd899f1346464445787190ad61a7e31d8bf504da2fbc31389490d3d1c665fd826d17de062c5dc821114f61c643918bd10dbe1e7a391c7a504da2fbc1208bdd03162ee43d088ef11ea23dc47c88930f5e22ec42a8fe30c3e2d349698aed028a0ca49bb87230c1a0f5a3d0c7a50ede2fea38cc26d17de18ec5fa85490d3f152c5e88b9b178918ee1368bef03162ee4109826d17de062c5dc8bfb04822f743d293d711ee22ec31388ef0eb218eca83871920e118ee3d28bfb04da2fbc1208bdd0e5a1cd46628a230ed2051447788f7112622ec2c684290c76189c4a4853f17a21f5c87f469b863e1bcc38f463b83162ee41368bef04020844a1d8a7a848309b40c5879517f62fbc5dc82130d3e1dbc47b88f9117621544a48dc917a22d342f98798834b069434d8722834b09b45f7818b1772238c45d928a831718ec5fd87a117f61d3c7008bfd21e623bc0c5938b1699062e5fd8241034a29ec1d9863b17fa43cc4778893113e23dc45d87d117ce15fc75a8d93098a17dc2ee93e71342269437480c129ce062c12c82e88fa31d5c2fb826d17de17f4310884304022f14353910e834b2ff45fd81a5117223c434f90f2834b09b45f7820b0c42189c2fd85fd0a7e152c2a48be7178a2f442f485bd17ba2fec3ab87d111de23c43fb889303491f6613c93430ca219a2281c4950a051f5e6e380a6848317ec5fe875704811f467d28fc3178a2e6c5fa470d84223cd2120cbfd04da2fbc5fd82410d5e3ac45fa86c50e191c5e36f94b284832fec5fe871717ea0904758471797f61d8c38b86a38c9a50748b086a28e2f09b45f784650e1b210c5e2469d840a437a348c275049509b65fd826d17f9175e984876884db1a7c13685fb0c4a1bc45fa9315076e43cc47887710e9e1a745dc8f8b068e1a443898b4d2722175c9fb4691868e09b42fd83af074606445f390570ade1a421e8c3d117a11a9e2b793770b9a051475746958c9a28ea1e8c6df178a524c1e8426d84da18ee3538bd084db2bb45fe8bfb1cfa18ec38b87190e1a14fc3708b4d09a61a545fe8bfb0eae1e4c5dc877f0efa1dec30d899f134626844d28aed26f623ac31288f9076e3e2c1dd851910aa0f6c1a3810f0f6a4fdc1d0888f054a1544236826d0c9a4e4475c814100721064211850684db1c341cb93450d8e09b44af82c306dd18ee34a8bfd17f61d5c3c98bb90c762e6c5fa82410de22bb4194892726f518ee3708b4d0d2a2ff45fd8757178a1f5c5ee87d11f4a29ec47788930c7618fc6e392d3085230aa3ebcbfb29261b845a68bfd0eae1e4c5dc89a1134a54ec576832926f623d447c87af10aa1c8c84486f1175e2fd41a3864d27223ae42be47d1978a1a545fd8bfd0eae3e9447788930fee23c43c98bb90efa18ec10481a48d2b1a5436b86e10dbe2d345e885ef22051f3604184848d2b2ff43d28bfb0d2a1a745dc469597f61a543cf47c9a8a60ba23dec78d20b6) (ReplayFast.packedGroup 6 0x4bd21b5c0191ba10cee00c92608437006410d40fb803203ea133c0190aad00e600c803884c300642be425f919a2302103c20907b5081691e85e282db0384a0d416ba69a1cc49d340f3876a030494681d309623472078c6e901820b9a077c54918f903863b987711931034e1d7826722bd021e363866880ff0ebc958407b8032362494f82a50b0d01de372822e80eb07b40d6822680e30484737406784ea4272015cfa50d764c1c6454027824a45aa00cc027003225b44a285bd288a2572014c42928ad009e00c931680371e4c1d990d8803300a44f1806712c600a400c89dd00560cec013801b13120e340b292f128a2088c49840678052342c00cc019005200ac4d98fe511de20cc03389751e222622033c019005200ac4d985bb12c61d6c49180f301c215a403389d9088e371c03a40678d7a3f9447b88bb11ea1ebc00c807700e2019c6ba87170dbe15244a485fb0a4e34d4102836b010e0a1c13190d3105637da03ac931046e2622015c767005501ce36d9370805316fc0698029071a00ae19d807500e60d1c1e38384805316fc06980290efa1e044b180f301de038403a807300e2019c0158027003616f40b29451045206cc6c185f70bd6132410380f11382269c4ff89f51426054c6aa8e8f1cbe3a9403f807b04c2097c0b5816d096503c6079802b0992006c01385bd02ca514410083c5131e26144c580f113250f16079802b099201cc00d80270b7a0594a28820100ee0f147f288ef11ee224c45d86210bf616e42b68f57129227a21e2d451040226dc4dc8153251e3a9473585c70c41081e07980ef0c32261a078cfe511de23dc44988bb10124e2431340298b7a03c41038029004e006c0b080e10b7e03bc114896300ea01c41c693dd1aaa3a3c734828b094e3aaa014c0270036058419d807700ea01cc3b38987255a1d2c9ee838507ce0f8c0148d08840f03c42df8027003605849ee80e101de08a42fd896300ea01c4103893d134e082c8468e711a9a22dc141948c840f4f741e280270036058449a820b040e1abca1543c5a51e42347c4892c81e316fc07883c5067608044b180f301de0fac2fd861903224c0c4e08455138d0fae10089631b560fdc4e089c713721d5c2fe94a6878b0f1407882010b7e258c524875b1402529c2fd8dab14321db44d643c581e208042df896307d627fc2d48dab14260f1495b45a98ebe258c07980ef0bf618643108e93032222d41db8feb0cf61e2c3a48a3487d716fc0788fe511ee22ec1f582010b52258a1f5c5bf12c603c41008fe511ee22ec95b88ef112601dc0398dab13ee0fac2b6858f02a6264a22ac757294d0fde19d807700ea01cc4c38767255a0f9449243eb81a616e21e2c8b7112626444d340f1804e006c0788165071a5142014c01b0052345412d436b80ea01c41e2817906d50f1603a80731dda187477540f18b7e009c00d8165078a129c07980f101c201d4038801b0052159c969833914450f1619d83b30036009c0b281d50b7e034c22a83c505924b521e2c33b0766075403a807300e20fac9018d09078a247c0ba817b14590fae19d807500e633141fb83eb06f5331619d807500e633141f3942888ab0cec1d9801b004e05940ea8be501a603c4070807700ea01cc03880290672096c063802f1a2e100c1c2877b0e964ab422a84a11d51345e1e3833a9a1301d40388d091a2e35441408d529a2f0a0c1468e8c9a2b0cec1d892c49a1b1b7ca0d4d0980ea01c47408d4f050e3a12674ce8d1aa60a0c7424a3580ee01d437586f11b2a28d25a4c5e7256928b66b682811ad5288e12d802e93c30ebc8a149cf8d62273a4eac6e72a39274e30793ca86770e4419d49cf8eb21b6437685d693970d045a449b1876a030437482e892a318bca1d433b92a2009c00d833b0b1205942df946e8677254419d85bd13fd0cee4a8833b0b7a01d40398071004e006c0b28a01289e1d5c1009075044223e44db885524ea0dea4c3c07700ea01cc18f92ac92a3261ca2880270036059419d898913c600642dd9437136225444d9498793c60cec10080191362261c4d949b180ea01cc1bd8a2d076e006403b807507b24f8442786af11e2525483a875913c1261e4c489519fca23e442a922f07b6093418a895092ab167494c495180ea01c44aa433b9396274c67489cf072203c4070807500e601c44a8833b14464a8c47788ed049a20cc7f5898713620dec1db8ea113a9261e993898699d31b141c880f101c201d4038895106761cfa662c07500e24a8a5f1c6d90dda1c7210fc21f24b9188e03086228d531d243a2874b0d522f8c7e547d18fa20d4c39b873d1e35052e29c814b0e3d322e36f939c96f72dec7784c8589b223f2639ce4b03463c92630c499070d31762ec8c37868e0b5a06ac61d01a91ca6377872898570eb41d046cd8d9a203a5f0c51509b2154488580ae8d3315f42cf469793863d8a292c06f0a4a4352346c74d0b0f161c2c280388933015481180e52672128c11c84990d1a1a5ca76449997c2126434c4be1a882015481180e517c24ce234cc0552046039499c84a304721a64a764bfd8dd209fa5fdcadd064a2c1a5fac51523212fbe32386ed186d2f9e2ce816287531d4c0ab932485af0b5c1d44be18d8a212a349c5350995126624c956f0d2600dc69b80e504f12f760508d7a97b7025c8db40d58a2a)) (q (ReplayFast.packedGroup 6 0x152c5f14d538dda1c5a6a6c4731bc1352e0a7815314e9350613082a5281d34f69c1818a972317d480e482d8ea6063a03dd39b00f5087e1d8821e87bf03fc1ef4217821e085a35cc6d90d7111562bd84548ae71b142b947a58d8a2e4203fc5eb00fd166e01a87a48af7193c41644398af610e20e0c1c10b36058a15cc753057134de3b99360916b52f445a49df80d2277a59bc74f2675144e36d85128fb30c0c3ec445988ee11620eec6d903b908de3ad823695f70434ab3400f83be003a004c1e50011085e0ef82168d731ae49e24945aa862512492d3d512492bde2a38fe28f4f3eac7d8846f1f751dfe37286688d631cd43b990910f4e2b2a1e7c795295d03ce21480f282d71ac435e877f00ce2bec033877f18820f3c35e86af0d622cdc2de8af702d62b7a697d44503151dfe1e786b10d7a2cdc3bf431b97220c6c2b94b378db22cdc5cd8e948eff1af45bd930e867b1dec3bf82e085a70b4c19e45a98936359a125c2a50495130e2f486e90a22141c05f80b9098616a44a24d2d8ae62e4418890f096f71dc45bd4d1d8416189a215c46525ae19342158b909a33063401c4d17832e38ba620c7710ee631025c8c76327590f3e5c883ce87d70ed40c687dd03a640fc0e780b50c7e0fb49ff83ea993306046bc4b9197221aec357864d29b6093464c949897231aec5b680e1261e1aec5c84d158dd24802685c38d04d5342632687d69a074e3c6ef84791f5d05ae3ed824d02d610a43654cdb80ba491a662cc7d02d532e60b180029723019c5c84b6d8db21b845b64c9980ce48bc5c84c7d8e6a16325eec223014d294e1da92c4905b10ec2ed4161a68a20b209bc13702c121d636f887493ff016c02f81d4909700e449a89c2890f10f424347d7888e176a231c5f10f26418a18fc34716d50c4e36c86df1971094e3b887731a05019e12985bb0d7a019c1e785bf04a5019e12985bf00ce094ca4c831f0722118c36b87810f060c4c1119453223a4b52231c0670c9a1abc333806308c64a9c925844e88c70c7c1c882530bde122218fd4990c9a1abc18f84630ccd0c7e033864d063e14ae20c924a863f009403185570d5e24f418f82750d2d0c7e4ff831e80cf009435786cb00ce0c9c21b85570a551cc6365849b0e6114ae3268765004a1abc232869704ea5072033c06707221abca1e86e50dae1b2c3b282532932538c189864d29b61b2c923822323821cc2033c6af0d9650f432680250a560c9c21b855700ce1a5a398d43d0f021dec42586428a575264231c6d70a550c4e35d895914a5019e3b2827500ce118c189837c8a571aec9948b1084a7094c1e785bd0d7a1f5c35e852b0852094c5ee87730db21cc2295c6bd0d5e19bc36b825317ba1dcc2954b3b806e2cea248c6e709212fe632e86968faf094c5ee8773049a1b643eb4bdd8d622cda5bdc773167d1f5e9d38b030fad2cee01a802321261b9c5bd482d84f20c0c170473196061cc2295cb03274e1d6459d43cf8d7620b2129c253079e14aa4fbcb0315e10f3e3268765004a1abc232941d04ea0f3c1fb86a31dc90f3e1e7866a8a5714ac2e186af0c9a536c12c80250dce52b42bb893c9097169c351452b8c9a1d94012852b24be424c2e185771096018c49e484b804a1abc333878113ed14ae32680250d5e1b2c2e1843d12a60d24243c64d089a1262129c64d0d5e14ac12986e717ba2e6c24385672486212a5eec6af0c9a1b9c3338561088e170a129c6af0a56094c5cd856724861194425452b8a5614bc42542538d5e1584372943d0c9a176c031825b00ce490c1294a4994921abca5680250cce1d1c3a089f68dbb29a436e91008e634e9c3988759269a336a5bdc0250d5e0fdc49a86668faf1f5c399875910760d445fc4ad38aae4f4a524c0250d5e19bc3348a35889a24d2516c15709f5288e2f287868ae315fc2b842dd868e0f1c05382dc94330d1c1e382dda6064b547c982dc8933098449e43cf893212ba1e6c3cd079e03ea509c3ad05cd28063ab85fd1c5527fe3a385b5292927de22f859e93eb0d1c1e38f9526051596371856493d31b7ca8c49e384ea52524eec0bf0a21276617880d88e0f0edc14c8c2a8d4b1dc482c44638eca1a94a4a84630e0d271e2c0865281df03bc63749c1862a34c24dcc315135926de3778716936715249e149ad876e012a4a8c9511ac5269e1da8993818217dc0e8404b8f26088c02540f38bee03ca4c8cf930709107e20f9034931f15dc32949899312262e4c584d909aa390a4c5cfa709be391a4c4ce491f6a13747d44987a64e4de4126814525a64cdc4d840f1876a03c24c2d19905c125fe6d4927292eb0acc56946018682180234cc3b706e1006600c869892db00645ee468d80321a322c3c0190b0d1a5e00c869692c700645bd445f8032117a2b5c0190ad5247600c891c892300642484869803221a21c1c01907050a7e00c829e8c53006431446538032194a4aec0192185252600c9064819f006406749458032550249ec019273d24d600c9238926300644bf492d80323bc2492c01924c9248e00c94e6923f0064a6f48b580324afa415c0191e791f7600c87dc83f300640fc462180324f1a2f1c019281116a600c91ba8afb0064837455780324c7a2a9c0190aa5132600c9366896700649f8445580324a721fbc01927710fae00c93c887cf006498e43c58032) (q (ReplayFast.packedGroup 6 0x2b845278adf15c61dbc3ad88f711764c34101820f0ede23dc45d85450dbe34d437a802a94db05ac2dd8b771cd639e42b08a6c9cd739e473586e10fb53a163ad93471e213a0e2cc8e9e9787151c5de8bc294db29b40b6854b28360e346924a6d8b76256453647db84a21f6a73cc16b1ceb3e6c7344e718dbe2f3a737cb49165539ae0b585bb1cd537367008dcc9cd70e347178e6a9b9b2b3c6e68ae29cd71584a0d816d121634925eac6e705d12f265e4854717a939a6700941a9ccf1b6436f8d6783162a949c18c18970b1d3c46493c50ee63302559c89310fe1d3c46493c50e6a03842c68b851566359c6534e6396e21b7c3708a670d0a2d1a662c78505d11bfe71786fe925b1d8c49646ff998a1bfa57bc58d16e24f1457b4c7d98fa2322139d34504e62612368ce1910ea1b446128cd70ab62c82641c99127ed164e3b788ef112623342c98e1910ea1b444758cde95ef31545c28ca715ee320a271d34509c5397e363866a9cb71e4c51143e39b020f8c1d04c8f8db2323a71ac5e50bb92fee71a8bfa8a23154c28840b3816603ea122c245126a03ac13c4e51926a1a32727c0a1013a037c075936c9c8f297c58d80a915b938d61948e349c8710ec6224e4188423d5271ec6b519ed0b4e02d82d284bf12e412f4e3586462d9a12fcdb704be14e26a0d51127f614e200ccd41003109f66a2827d061e37d42014e2f8dc21b7c56a4e2d865241c244bc6e1112d38ae2be90269c531b64713c6ed1a6d38969f6850e9c47037c045472b89721caa283c54b0a8e2a8209ed4352899030e8d78059027a030c28380e71fa107665bb941a808301040ec4e1f978a3a0a67cc74f278a1dac3ac949718ce3a4467c44cf899e387c1098ac09403327c5008c9c9c4352d40fb84109c3f133c54a41f781ea0aa40fb4e1d992e31dc25c8c8883ef0e840fb83a6895712ac2884e1ba3fa143a263cd91098e3c7a07cc0f92385386670c86ef1e0500de011803701461a342664e199da6337a70bc771231d38563778ce09c1f54fc17042058b4e08122b8cfdb1c1d133e105820918bd131e2398f20884f133c21341f98ae2131c0fc4e138dfa1da2515c5b50701276e051809d1312276a354c4670d51133e5158035099d38461cb836e9b671674a724dad81524e4a4e3cee9138e00e26a8cdad1b663aca6a7cd4f05023542485c54b0a8e2c5a305c90b0c15383e63b85491919131e26380fa88ef11dc6da4e0d8bda40f2705d3eb1cba03fc72446738ce619d433b8fb28ce73da43398f729bfb3eec7d584df1c9511de7b484771ed937ee79b8e3705623d6a2eac5d50e9937d607280f504511bfe9e28b2485870b0c37f4dd9a27e08a223fc125246511ee23f8df5090211ec6ec4df59bc211f47d54d039a0637d26f5c6ef0abd09b61368deb2902377a6fbc4470ac137d66f08fbb08ee3ec26f9cb1b09722cb26f6c6e9010137aea2d846f1bb137967d98f730cee3f026eed3c1070111fe7dd8ddf08fe3ea225fc4bf0e2d2b4e2f592c489a324d45694019838e250422385f30dca51548d7805b003254ec06180e70232134482f4c018af2300420b85e09baf1b7c60c4dd3865233d26e8c0a1013a4d926e7c42d01c1370e848876a9b7f17ac0c891569b7b071c223953b04b20062079d377101205140794d9581420274173431b8d8a0c6a37cc6470df2156a1e7c3ad079d35ce9f2923f05d135b614c8bd09ac71bbc6454d41888e2d2269ec77328f531463b986d90ed531163728f792a1d30b61fb81cc980315e49d4870096331b649e24b05a78a30a24a8c7730db213c2316c2610e963504152825d218a30aa0bfc16b1b12254457e8c0102fe2d746b1818a82ff05ac6c4895115fa30043b788f910aa23dc3f488ef106618b45468209040e05fc0c5462d9b1225440c5862d288a3092316cd8912a230040b58afd0ede23e442a88f10e9e2e444ea8c191ebe27a41098c2f0c5a30d24c3c265031525464a88d89130e05ac3ad876911da20f4477883303164e0c52e8c2d077235ca4c3c95102d61d6c3b488ef1066362469e8a9292a325440b5875b0ed223bc4198d8903163b6c4c38d6d1e222c824c3c95112ff16ec05349519b12062c582816b0eb61da447c885511de20cc6c48edb12a22c84194908919bd25460b5875b0ed22c14477883311f221541c789510b7625fa4a8c16b1b121d6c3b48b0511de20cc47c8855130e4de40a288f10e9e2c646cb86df2a3225445954b0582d61d6c3b488ef106636245828c4516ca3c440c547198dca10ec38c4c459b122c140b5875b0ed223d443788ef1066062c76d9379264e31440a2824d0bea2dfc0e384290886312c6ca8c4482ff05340bf83569ac71dbc47c885511ea205c190911104a20a5c0bd8efa82ff0a340bf462d8c5a358a6d8c74f02b31b640ac4da78ee61d3c3d44da58c9a254a616c75b264e1eb41408c2c88571b14215463b8f2a18ea4bfd32726f209340a2897e9b2f1e544ea497f8bea0ed43738b7f12fe110ca61944f04020f6c18a92a329d20b826cac0830a8e12126c6d50715c92f962cd819117c936260b589a18ee62682687c08f27ca4f3c6874d858ee613c26c1c15d02b624d26bdcdc70c42036a6bcc08325b135d636c86ef0d0e3b2c84190390e3935ce9c18aca9acf02a46b34d6d9db62e026b5c6d90f51359e2a384e69ab7) (ReplayFast.packedGroup 6 0x19140b5875b0ed223d446288ef119a161c3738029076a22040b788750da2386414c92c70bad05be0b5875b0ed223bc3a7828306821cd407781cd0c8a239c32685870ade05bc6568d41195503be2148587005205fc39a86e702d61d6c231888101de50f496b839704f61f6c43a8e190bae3d641408f7e8fb71d6c3b488f5118a23bc449880902de32ac29c8cac82df1d6c8fa40ef82d61da4477887f0dce00a41da87db10ea20b450f80ef18de329c64f854b140103be4a3816f01dd20b625086c68fb710a40b5876911de233444986e700520ed42c688090e721f6c6568cb10d0e547c40d47db910247d22c3c0290e6a1f6c0bf85eb0dce20641da8ad31b72064437a917d0d92188c2c388b48fb700a42f587cd8dce40f40bf4735805205fc3928b77050605ac7428d1f1db11c9605382230be20ecc5f246f58bd6166c6dd819122ae0734222843707ee01ec4a284c9054a07fc1e485408d6f1b643b9937c8b93055c13ed3751ef61da2107c735283500ae0b5941a805300ac0b58029041e09f4620850702fe05ac35b86f515be2e940c5816b0dea17245a1948f176517261d886e71cb62ea42b784b90b922f2c5d645c98dce193450f81cd0b922e8a37ac157155d1ade620850702d61d3c5468a731506294435b8a650f521dac128944a8d6f05fc1d886e71cb62a1c2b784b90d6e2f2c54546b78dce193450f81cd1502172621485c91841083e0148507005605ac1078b048a0f1b646eb420f841e05ac9788e68841f00a40bf816b151a2a0c5448a510db215243b787cd1a6a23bc47a83b10dce0c5443f87af041e2f8c50f8a8a805300ac0b5874f0eb61da4478802910ea42443d4402982d61d6c3b488ef10660a0c132818f050605ac3ad876911de20cc13288f10e9e00a4a5c8a5c80530a0c0b5875b0ed223bc419826502fe00a43c988f106821d3c7f6850714de0ec43738a232a322ada283c16b1b0900a60b5875b005600a443a8dc2805305ac3ad876911de20cc14182650052063e36c86df154900a6141816b0eb61da4477883304ca23d43d788c5068200a452a8aa1154a3fb429c8a6715461b9c50f8a99216a1bbc5544029850605ac3ad876911de20cc13280292a6e2972014c28302d61d6c3b488ef112600a40b5875b0ed223bc419826511e2141c32686cb039a05b40c7842d1295141e6d38abf158a152435b8aca8507062c36c816b0eb638043b5427d98261b7c58242038ede23bc4498e63156505be2a38946805700ac22186cb0b7605ac13e86e7039a19bc3a387411cae080c28383150ede23bc47a88330f5e0a0c37a816f134230647338aec82df05bc60b46f5975a273c0c542838ede23d43d788ef1066093c14186f50db23504576823715451bd66b386df15d90a0e11b8abd1a822afa127c9a10315080e01584430d9616ec0b5876f11de23d410187af0506093c57a882d15f9093e0b5802b08861b2c2dd876f11de080c47a87af050620cc733824f046e2972141cae30316354c575427d82d616ec01584430f9a1d6c3b488ef05061c943c1877b0d9605fc37a838d04fa141ca1f46cb8d8a1b2a3e6cb770e9e1dbc47787cd129e1f6c5ae882d16a9253e5a18d3d03151f365688d3d15f91c960158a1f088619b43a387411cae19bc2dd816b0eb61da447782830a0e1bd618a875b0ed223d43d788ef16ee063c73a87db0e4a152411b8a668a0f12b41c692a2831f1d3c0c787db172620b45ba418f979e063c0c5428390661d6c5bb874f1b9a4de43b581450eea1dcc737420395d21bd458b416f905a30d2015ca6d0dce05fc1d8917d089a383ca7484290b761584015816b0ede23d4437816f0406305c602894f0db23062101c16f02d61dbc47a886f14da1b9c0bf83b122fa113470794e9085216ec2b082030056141c14187cd129f152c2428d35051a0a1c79d428385061b6463a428382d61dbc4778833264e23d443786e722fa10a42b0854b090a0a341418f6d1d063d82283c75b02de16eca9b8cb282df05ac3b788ef10fe29b4373817f076200ac2dd816f0a0e1b7c0b6876f11ea1ebc477887f0a8a083c18a87248a0f302c2a3850692971dbc47a886f1af105be36f820302de1f360708ed882df29b410186e722fa05ac3b788ef0dbe23d44378833085200ac3ad93270a8e05bc6984203805605fc53683b10b76080c5d28bab17463f9c2a288ef10fe1b9c0b585078dbe34d418a820e840705ac3ad876911ea21bc2dd802b14da1b9c8be8429040629d428387cc8407080c0b5875b0ed223dc45d8bbd1a39251e4e0820f85d20b8405293e529d2139c50a802e840705ac3ad87690b7600ac536817f07622f3c47a87af11de21fc373816b1ce22f0c69a831503160ba41708be3014a4f94a748bed09ce00bc2148f46805729b40158947055616ec0bf83d302d62c24485876f15c223d447b8af5129e29444a587af11761b7c98694b10e2e1c94101820f0a4e534a584c0e11a1a2c22570c16b0eb61da447a87af0056251c57083151d2a39ac7308b089cd705ac3ad876911ea1ebc5764ae18eb600ac1a085bb14da1b9c0bf83b105d2029474a8ae129ba2952570c16b0eb61da4477887f106623c43a79379105a05b4a8c8145121639bc21484e6928f16ec0b58af9162e1d6c3b488ef0deb20b4598402b8b7629b4155817f07a605ac5748943128e)))) (q (q (ReplayFast.packedGroup 6 0x1fae3bd8783080d1f6e2fa815d0c4654323e6c62b1caa3e3c1578fa086c71d9c314827506c51e46377818a888302fc2208bfc8e6b0f1c6a446ff81820ed42fb92d30dfe0742398c5f7017a3b12392c18d074d1bfe09992988deb43ac94c91ae8d9312842538dc68d2336a40b9834f0cf5164e3b887a883f300c40fc458d8bce30021e8c65507a114ae3ba879089331b64840447f8d8a34b21c9c47107250b460cd82d085c70d24434424b864615920a1c42d1af1021e3788c8a805300a404380ef02860b8c12544198c9a073421e8eb7093211fa171c64d1d6e073421e8e4f0aae369213ec3b515a5092e077864d02860734014816b068e4e442b684290ede23bc449858d10ea4244a0d420f84da276a0a1c0ef02861934a4f8028828703bc0a186c50d96021c0b5833707223d3c7cb839108521b143b788ef0946224c6f0828d0dfd050e043816b028505b6216841882872ddc171876f11de23d444987af041e2bda077c16d010e03bc34886c9076a050c22193b10c59050e3648029144205b404380ef02d60ed437386910f2a2b4c4408143039a19bc3a0852b095a05c449a80bb04fa01920a1c6c902da0ed4043802914420d1c348816b0852092c019818d02de40fc1db82990942536c3228593028a050a368c1710a591a46077816d010e1e5434889d50d9305b407780a68d2303bc043816b02da1e5405383b515a61dbc477889311021b9ca0d83130eb21a44214917c8d2321d440495370dbe32b2077c5bb01dd09ce139816084971b9c1a3844507ee24d4139824a81df16fc07741d9820a2f82077c0ef0dce00a43b3917d010e1b9c0b685f1075e00a41a3841b2446538405d82e705d20754151910c81df05b4843816b01dd05b60ec85bd0d92021c0b581d902da1e543b788ef170a1dbc47a87af0dae2ddc18983ad295e1a446608cb71ab631e2348c6d9196631d48838cac82db1b24043816b0ede23dc45d86df02da1b4454b869119f11b463b88cf88d9316ec0ec46918ee64c3467e452b872214aa20cc74f083223bc3b4872d198d10664498c7c83b305ac0ec887505f60c4c2e487590dbe54dc55242e3a8361cb43b488ef0ed62e146e79090810f00a4043841905c6193436294db014e1d9436282230e6117563a38d832a190b8e01483c70baa1b2437384190766021c0148d1125aa4c0c15282e30d22001c0b78e9f0cde06dc03e80648d93021c20c85d50dce0ecc170938505d202ec348c2a50fba05bc32781cc8bab106404385a18b7e029a295c74710f1106604385bd0831134696a9303268a14aa20cc16b0b420762171d2d5268a31ea0ecc2e328364f1435840ef91020762048c44d087a1342043c091010e03bc0488419014d11fe1e88486883316ec043427d828a506c43a827d05f5021e048808706db170c141c6e708c5021e04880a7010e024423f802905061d9432682230be21e4c1a385870e99080e6c092d48123021c014836d0c9a080c19981cd24b6024437383b105ce028432681cd1d6e1752048c2030dce0db432681cd010e0ccc04880290eca05aca72834726061a4420c92211d3e513c9e88f92883310642fc46918762396c440941b0b4321d41c1d44505f5080e014820306db021c014836d07061b9c1d8833322fa1b1c92d844d29b60b9c3a080a106d224d21c1c36d00520e0c1a383ab078e3bfc3a093d287070db4043802907de1d9c1c1452b9f260dea1b6c08700520a0c37383b106da1b1c55694db0e921d041e38c831cb6170a141c08700524b546c086c90ca2397a043c029010e19342d083b305061b9c17481cd017603bc29542838506168601480870c9a168437383b105c20ba40e6938500ba14ac2eac43d09330a9424c452b8a56113a2d0c029010e080e32682028b0f168432143d186921a421b1c9c700721d2c23385b884070d1c9e88a18810f080c04380ef010e0a0e0148283014d021e01480870dce0ec417483630e821b1ca6d40878052021c01482030ece0eac1c1c347078e344496a930309c626440cb8347293e1d9c49a83851b3216ac3f5436d8d8e45f402e94a8810f0eac1e38eff05121d0404342038406170a1b1d2d5054a1b9c1b483ab1a220f1c1a381611906394402e917c8407080c0148283878e012a112c17106c5080e01482030506058c3c186e70f260f1c6888403019208943638e5f011e1d04032836907050d8e2f289d28507080c363866e840700a482982030036012c1b1836d2532336c91142038f2600a410186e707620f4472d83470756138c1414203885205ac1014419868e175498143eb868e4f421e8c3b105d2153c2034283868e0f1c9818f9322a503be37383b30bea03ba014c0290a0e3104015416f888a10dc3ee40efaa3a36e4316843d089a0a0c15282e107a22492014c0ef00521d6c0b5874f0ed205bc4774283899217d401c859d07d505be74a88c90eea1dcc5954029850600a40bf816f0dce17ac40c83b503221bd48ab81cd0c463004227841911690a0e01480a702df00a42f887cd0b762ddc0b5875b0ed223c43a7816f11021ea20b7c0290e4a05fa077c16f005203bc14183410eb605ac3b488ed107a029c4ea8db90b0e18b62fa81cd1b062dfa2c3c9d51b72110c21e844d099218b42c386571cd9161e6dc84c90bea536c96b893502b60faa0b7c5bb01df1cd407781cd0c9a) (q (ReplayFast.packedGroup 6 0x23fc1db884d107622fc1ed932706ae0d441008c3b028a1cec4f092d3229a1b521aec07b01a6535c0698bf70aa6340436c877318ca1a641ae455381a6154c632435d80f632ec0538b691a021b643b98cf7075e0e841d28bf70e920d1c0c8935d0ef230ec675888510764c9c25c899b11c1099e03d80d329ad01ee5fb83af00f60edc0698c651a0a0ee461d8347074606240c683a104ce28e41ae86df0dc232ec5ba8b9886bb01ec1db83af01a6319468283b918760d1c1d08299074606041338ceb0eea1d4c47f889d06ba17343c4881f04f234021aec56f0d1d099e1db80d318ca278461d83b91a0901ee0698c650ea617c41d7835d19d606444ea83351732099c65d86df237a0804a1d8451028a01ec83b87330ea617ec3c78d0486bb1dd4133835d1975154e1948b3886bb3404682833189721ca2133c75301a6319419a8b99104607f63a991bd06e21de4100831510764b4c5c489b083331d443e840d393aa2fdc0698ac7033230ec1a08753106e28e40fe88230ef220ec1f0937919b20514121c5f31b7907f64ea8bf70ea632ec36f902f01a62b1c5fb8199270630ea069c631106e034c198804b19ee0a8c9dd8cbb07620e940c88ceb1a0a283468040d38c6220dc1d8839701a6038c07b818904322abc67b89931976159c2a481fc81a718c468081991a16090c3a58d0501a633dc5f184b1179d090e0698631106e0ec451c83a107462244152818d19d6099c65d84b904861e4c5f142678dd2154c3988d7a848718c44488ceb106e0ec41d181811a0a034c51c84b904862f8c2fd822304ce4f32069c6311926034c07b8189155e33dc5ec854b0e0a07f641b8631031245ec0cc8fe1155e33dc9fb874b187634143158f7d1f8a0d7478481fd253e3f5c2fe8cea81a7340464980d317962f8e6828631106e28e467b8de719d617ac44881910e96087c94f861501f52f2e31881991a15034e3188837033230ec51c84b101a6340467584b91976036c29f857d19ee2f2c6828be18db21d7c2fe905c97971afc59c4631876e341468086310db22f2a5e7c8371472457c6758a0d1976154c06d4bcb833230ec3af877117ee1d4c82c494f829a4e0c105894e96d31d4c5fb49d58ee2341241bcb9917ee1d4c41b8cbb0dc6066461d8d050ee21ea48358f11167120de5cc86e117ee1d4c0cc8c3b1a0a1dc43d4906b1db61e8c5b48cd890471b64680481faa461a3e2dd8cd886fb094434741998ece066213cc7530ee634dc39d907683332fdc96a881f054a0a8c1a383c7033209e41be41998ea6340436c836925aa0a641a39303078e0eac271838503ea208c126883703324f4431586451a6d20de40f86e725aa0a941b48d01078e28e4a98846319d62dfc6828cf7141a32ea411c83706d2208c1ab4837a5aa207c152836905324c0c0c08d01068e28e441b8831119622745e586451096527c9e88eb919b233ac6ce8cba904728e40a68153158e33644ea949e903f340436c92d505322e6459c8bf70646094415d8823103e41ac45f8fed0e762f2e40d8d04955f088c2f883b30096074408b84510f264b1455780c6978b1dc4a414bc38db21b7c63a4869881a137422d8fc901591bee4348e1e897b1bec25e45db926a176a22ed1f108ba3eb433e8f668dbb186445189650dba019c67a4bad99763c1c6614ba99ea23e641598e4c93ff27fc12d4b7fa59e2dfa3fac20b0bfa1fd25d2ce4300511aa601886a9138d2e163a78f8d26f9289e3708a2696ff1b9449a91370fb92dd615182a5259e15f46bd4b738ef251243b54b7186820ee464a4b5d8de2324a243c765090e0d1c9114b55866a4b8c7fc477f8efe00a25a1c6d902d6242259bc01d1c450a1612c825700710a063a6902d027e2522119c2851c8d01b6119806d050254ba58bc1d503a204cc9c34b098ea609449924b058d7e3e7257bc6e51d992bb62bb843d089a258a575c793155d2b8661f86ef18852b6e3708ff921ea225a459c7532649153629c88b326f1145628a907b0a9923ce26f901511e5040e0818bb88a2b145426a909495a70b6c7204ad18a7a03d488642dfa9d2351416f4abf860a30aa55ed3ff1ee92ace0fb819929692abe3728ff2955b39ec6cd81771db92aa6034806f1bb503be0778aa5888e543a551c1c701dd2a863be93488a473da42918f6e923b019c475461992ca1bc424e43d1854a0f422dcc445086e24741fb45338b0249b42dc85330c311f261da87c895334d149e083a0952f155c34b4a8b8e8e193c3684a89a5ae00e412c84548da31d9c2ab86d1007124760b88819123a09e2541c6e704b211348be4a758dce194412b866c84c31d1c75b826094df17f483f937690331d9c40c453b8eba14ea536c4470c59299e3a7876f11de20cc44988c916e23e6c36e8f7694cb0d2c77140878d66021a51ac6471a6d288e3708b369403236c0528821058115e62bc8a00942b111c6224a01a91244aa158c2b11f01276e37086b50de2276a4fac6e113b74d4451349d5946a17524e9c6d90dc22d924d0c7511341270637086d915b526863a98b72932310ec2258556929f41b40d5494b9592055c66e494799b2055c56344d1878e13443b289f4924b2e0c0ab8a708d87371c06d842909621b0a43cce1b0ac121a60018bc505663a621bcc5a506f120b60c094fa90330d2ca5b443985aa10e2404c6ef192d) (ReplayFast.packedGroup 6 0x23f415582af020510560428f6d01ce134c26f8414806f025403780851eda146409180fd01ce00dc00788870aa2134c26c84df082a3daa01bc0d5010a3db428c8123059a36d408e8f5d05e20bb47b28f5b006e222c44490d30f8611744fc8f6a88bb02147b680fd01ca103c4588f3724e20aac1ce87070161103e26984df0d26105c7b34037824602147b680fd01ce154438d84d309b23dc401b8f6a859b077c0428f6d0a32048c07e80e70592222c456855109a6136426f8f6b1ece456c9fc42c980f208040428f6d21a627cc0bd8e8f026220340edc9551ecd035603780851eda146409180fd1ee61bd47ae81211e32076c7b5840f09b2154406a888b11120b2443984bc83b73dcc37a8f5d023a048403781db0dea3d740908f1903be02147b68519024603f407386f30dee23cc7b382c9111622b42a8860909a617149fc42c98246434ca1841db9b6a3c640ef8f73012a02147b68519024603f400790d70e22221c8698f710aa205ec2698e8f08ba01842ce8417224104ae1248f691ede076c7b78f6b081e045478c81df022e3d7403780851eda146409180fd05923d6c0958bb885933dac08b8113010a3db407282cd00820b2493840419b6a4a8c0208f36859b103c0428f6d0a32048ca2c41db822e3d740428f6d0a32048c07e81db0f6e1efc430888f059a154438a840909a61a4c7b941db822a3c640ef81171eba01bc0428f6d0a32048c07e80e703b6154438d871509a63dc47b980371eb62ee427990d3059900de9ef869319221a2401b44f381ce102c20ad1fb1ecd0b3609180851eda146422b41db822a3c6403780851eda1464091888b110e434c0ed8d3b001d076e08b8f5d022636d40428f6d01ce0bcc1768f731eb6076c2658d7d08120b3448086710829076e08b8f5d05da3d6c1798f73022636d40428f6d017213cc1868f672546076a124c2490c811c1e0cf8f0a8c833d74090811d0c811bfe40a87f28c8316bc4f94249810a3db438a871b1ee609247b84395810a3db47b78519024603f404a85af1dce01ac0f483948c7736d401e80691eba02540428f6d0a32048c07e84d903b2154415788871eb62f6c06c8f0b073a3d921cac87101ba221c2e2855109a613641ca446f89163d74227c7151ee5048e0428f6d02463dc42408db5023a1c6c7ae43958c823daa091c39508da02147b680e70246122c34585af0b4e18ec9648ee71ede0474089811b131626ec0358f5d1c6e3c641bc87c1001e0bb48ca8f5a82470e542368f73089e3dbc2378f670b5e3b9c03581e902461bfc7ae812113e51bfe7b986f5810a1c547b64123810a3db428d80fd023a044c08d8f5d1c6e3c6417980951016048a237c0851eda11f46da811d0e2a3d72227c5a7072b11b40428f6d08ee3da423794c31ecd048e02b837909a613647b584170246113c2ce8e8e86f322c48238f3682470e54091424981ce03948f341238cc63cda08cd0ed1ec9040e1868f5a810b047c6da8069023238dc01e809502463c640928f5d01c6037c4f9817b0c623a3c09885af0b5616942d88f690a463dbc0ef86f5010a1edc3dd886115f6040c8f884571eca3d6c7b3840906f2092403080388deb047c6da81231e3227cc0bd8e8f0b5e04c4364c95527650216034811f024a03f406f80852546117c204831d10ed1a662d589f288bb27cc2d7845d1ed11a3e7b785ab1dcd194e33192a28c7736d47b6847708fa48547b346319e3236d44f9817b21623a3a2e7c76107721bc4767456981760ba22a9c0bd0896143a263cd4b153605345df43ed94ae0534572435d8db234da103c6471c5104ce451849d17a24402078c5572279036e4b780db25a60ed44c9813306ba081c078435d86ba036c96983b5132604cc04f83ed050a10ec946839f27d90fb606d92d3076a264c099809f07da4b3c49a81cd087612de152803887db0ed406d819113250d7606d92d3076a264c099809f0e861d143a08eb906ba11540e6843f0ca61b1a1aec0db25a60ed44c98133013e0a1406085cf06ba034c0c48b750f290d763a08eb90e8a036c96983b5132604cc06980f12776095c6bd8abf242d036e06d83b50c7e165206dd4d701a7034c06d8663251a371c294835d04461b247ba435d81b60ed496989930266081e5c892fa81b7036c2fb89b114da081c96983b5132604cc06085f70dce064437a42078dce4882069c0db0bee0ed437392d70af62a24069801f14da19bc3c387dd07da1bfa06dc0a301be03b425b80da81a715ec1da8a8901a64b4c099899281a715ec12c92d70bee1b9c06940db81b64a3421f856881a726743ee407b97ee208c682877101a601ec4a38ac719b21d4410388c907c234043158911067e1ccc13c87070f19099e0c0940c81a716f413385f3040e28e46de814501a6319403d8ac7088e2fdc68285bb19ee507c61d83470dd20d74a0a94ba86bb324c1038267088e034c2dd8c6500f62b1c67b8211147217cc6de822b07224f3c263426796d232ec2dd8cf701a6319403d8ac7042234143b88508840f2ce40698c6500f62b1c5cc8321040e2e645fb825100f62b1c42688330ae901ee03d8cf704ce32ec2a48553014e0d7414c8b690dce340436c80d30c6218ec67546318ee6241444284b909c2268c745455381a6319403d80a716720ca45fb824d06ba0a645b48d010db21dcc1b888c90ef2))) (q (ReplayFast.packedGroup 6 0x41c31891c71b5216bc07a8f0b1ed2148c0cf86c903b600567b2803d012a01a400091f110c6434c3e190d701560bc415583391eb9003e3a4874500f2080434c8f6f03be05ec74789f30262041c034800100b2003c0fd81f51e1616bc00a80c5236628ec09b40158a463da404b8f6501ea016404e819b0026091c01c8409002a115c86990d705e23d7416282a8802b11b423b93b309fa53ca009cf69012e3d6c17b86392aca1f5400a801321a6448c14d8457055611dc8e093b2800300dc0008e37022602bc071800f868e18c2000c1191ede02bc78c80851eda187428c812301fa025406a85511112221c44687c31006045410b80ad0002011c01e800f1e6e36d48cb8f5d063202c208ac1671d1e02bc78c811501c6066c0cf812a81ab02147b684df01aa3d9a0b3c0851eda04647b780af1e32187428c812301fa01140d183791ece03547f780ac81ab04540428f6d01ce134c26c93f91ed502be08c8f6f01ce038c072833b024238dc7ae81671d1e03543f780af02f23c2c0f281a1025a060a057c0d50f8a038c07280e7067638dc08d8db5007a04540428f6d01fa48d464280af1ece3dac26993f881ab059c74780e301ca039c19d8e37023636d408c8f6f0246434c0bb8ee70b5e3da40ec89f901a9059e07180e501ce0cec71b811b1b6a00f4090811502323dbc01b87450e96048c0428f6d01be04d41ff8f0b03ca059c0f4823d08be1024124873f04b6198c1558f6709be48d442f8432849300dc07180e501ce0cec71b8095023636d401e81211eba02147b681191ede14640918e0b05e20bb47b283991eb507a607180e501ce0cec71b8095023636d401e81211eba02147b681191ede146409180fd25463cdc3f98e0b05661ee417987c31ee63214057840f1ed5059e0908f5d01c60394073833b1c6e046c6da8123010a3db402f806125463cdc7b387f30566445491a4115823200dc3a580851eda17140f482491e1617743c087850bd2045471b819f03423c64747811b02423d740b3805f00c24a8c79b82e91ece0acc26f8ad482cf00dc2e281e904923c2c08a8e3703423a3c09a81190e02476a08ac119006e171412487011e1607a40cd81151e320674747813502cd092601b80e3068e092471b8113022a18c2124c03707363d941cf82f71eb604647b781eb010a3db428c80fd04923d74090811d1e3236d430e8069072a55941648f68849300dc0f4819b073e3d6c04c839b1eca0bdc08c8f6f03d60c5415782491b6a046c78c81a31d1e014c8224249810a3db408c8f6f0a3200dc3a487450e96048c07e807900d200f49f5891321be4a8c7b584df05023d9a0f4c0851eda04647b78519024603f41868e37012a092478c811b024236d47ae8069007a0b340ec8f6903d216bc773831729fa3c2c0bc83e701563d944ec87c0862f00f403480950fde1fc43dd87c723221fcc18b80aa87cf0e6c01b41e9823207647b48f6f03d20dce2d78ee6859b092478c812102360c3471b81191ede0b3406b83950c763da406ac0d51ed50b3607e80851eda048c08c8f6f0a320c3471b82491e32046c6da81211eba181c01e88ad11561eec3e187f3064602aa124c30d1c6e02147b681191ede146401b812301fa038c100861d059a3d941b98ee706f23d9c0ba8e8f049227ca1bcc4df1fde13fa166c1191ede02147b6861d04020c3471b8379042e0f547ae811d1b6a27cc2d782cd1ed10de608c8f6f03be02147b6861d0a32200445486090f12490c7b9430d810a3db408c8f6f0a3200dc0718117022a3d7478c861d03be0c341b98f6507aa085c40088a90c0d0dce09d837302e50c3608a811313e5092625193ce82f300dc3a487450e960abc124411986f20c340bc8f670226046471b43798b5605e47b380851eda36d42d38f69101a218c3e180430816116407380e301ca27cc19d8e3709be1902186c5a71ed10926a9c8f5a82f316ac77390a5006e36d40bb8e8f026a2552095c4111e1500de01b830d1ed2107c71b812b02f23d9c08cc0851eda04747ae844f00de02147b6851709be09247b2812301fa04644f6861b0b5a1542124c11b1e3204747ae8095010a3db457d87c10e360de47b84119810a3db426f851700de048c2e281191e1617644088f6a823301240428f6d09be046c78c811d1eba204c178811882f34294095c41f1c6e02147b6830d1ed200dc07380e501be36d40bc8f1907ce3d7422e8249092a04ac78c80851eda048c20584bd0fe6190427987c48c83037c07380e507ce3d7419188fc8b5b222c279d0d3101912f601e9168892b3d7479b8041222a22c222ec4d3006e107c71b80851eda13647b584df25de3d9a0bcc1791b69107e01b81131b6a045478c81798b5605e4773441590c22032186c5a7006f02147b680e71ede00dc30e8f1902423d740ec8f69049212542d685a3083d09260428f6d0e363dc20ecc0851eda3dbc2a480e301ca039c0428f6d0c3a3c6419d8e3702423d740ec82ab05660abc79b8f5b061a113a0ecc0e301ca039c0428f6d0c3a3c6419d8e37023636d40908f5d024623f43e290d30f761bfc020880d0257198c7b34037810a3db47b78519024609247b4812b1c6e00dc78c811b024236d47ae803d01aa3dac26c863b03b20c5c6ff40d5823636d401e81211eba03540428f6d0a32048c07e84150aa237fc44492a30f86) (q (ReplayFast.packedGroup 6 0x79431f861b02ee3b9c0f7803f002614fc23b812d012e3da401b80451ed6171c28a4045801e3c6400481c503861e1c00a8db5021606f474781af1e1604b40cd80131ed2145c03784f71b422b4c7ad92a30c7248247b240378816042c28b8e5d1bfe277c17584d528ce0cec7b585350de63dca00ad0b30011004e00490b3001214fc0078f19000236d400980151d1e0fd40de909f0dd2469c01b841d09ea14c404081ed265d00de84f8059037a0fd48d291aa802b00546da40138012003c78c80131d1e00560bb8372802706f45f340099c6e003c78c800903da3c2c02280371dce00547b38db502ee3a3c2ce812f03e23d9402480e9002601ac08281630336086431c80711eb5011600a8f67000235c2004c0151ece012401b8ee71c6e003c78c8001214a36d40bb8e8f00c2482402282270a7a01d40cd81bf0c5e3c2c7b7812f00123dac20b84b2808b003c78c80151ece012401b8ee7214a36d40bb8e8f24121674030804504d605a2022c049001e3c641fd80371dce000400a8f67214a36d40bb8e8f24123d940f3806b1c6e0414114819b035a142c785812f008a3dbc28c86391eb60b1c0534045820a025400085a71ed2145c31c8f5b060225b414f8f731ed60bfc40592fe806f00dc024800f1e3207bc6d48173006a007c00080450d2215ac113404583de05cc01683e901f20daa01bc049001e3c64904807d1c6e00547b38049006e01e40cd8e8f008a20640078f1903de16dc1a485af1ee200940008f6908ea54a47b586211292015c51e8db51bde19cc18385350fa501f671b80151ece012401b807903363a3c0228105012a14fc0078f190002406c6da80690b5e16ac7b484771ede148ca948f6b0146105c03e92091eca03c40f582f700c621c46fd92f880fb1d9c03e839d1a9101f61d7800f1e32074c2f88de91a9101e60078f1903de00047018226806f005401b8f668093000400a8f671ae214fc03c8ee7009216bc23b40498092066c71b8001002a3d9c6b88db5007a3d7403e8f372546466c88a94be80fb01240cd8e37000200547b38d711b6a00f47ae810500c6198c37f87b90f860f7c03e80aa80f301240cd8e37000200547b38d711b6a00f47ae8105001e3c640bb8e8f00c206fc03c8f710e7e1204a5f87b90f86466c1ef80ab1e6e01f67ad82ab223501e623784a10a7e11dc7ae8e370cc6197c79b92a305d225d2024c001002a3d9c6b88db51eba38dc29f87150e363dcc7b8848b1ed211dc25080491dce05dc7478db309a6198c24a40498942003c78c800103de08a401b8e8f0b76131a01bc13112a90056000801508da11f40478db4802b38dc0078f19002a00dc02480eb241255148864049801e3c640098db500d2137c082809524123d9402482ab246a1f2c3e1888f212a186c56883fb07e601e48b781d703de446477382f702ee0b1c74781c10f0d01e60078f1907e60fec15592350f823d940098219124601e417b82ff058e3dcc3c3850b105614d40d98e8f1ede3dac48d8f0a80f33d94082809510e2079c0f18ee71e1604e46d483470b6d01260078f1924123d940098db500d2041404a80010092066c27f87c110ae0ce48a082eb06020c1c43880d91eb63dcc0f381e31ede1b347738f0b1ed604e462e8da88093003c78c92091eca004c6da806909be041404a800100922224443887306720bac180830710e203647ad8f7303ce078c7b786cd1dce3c2c4f38f6a8093425430d8dd8806f00546da8e371eba012442e80151b6a3d7471b80370093137c3e288fd11621c5415582af1e6e040c7b940379eba36d426f804921a61eec37f880d1ed21c547b98503081210ca00ace37002a00dc24b8f68806f137c024840b0866105442c40138a3614647b9882b1edd003e000800f1b6a004c7738175231a3a3a009c00f1b6a004c7b880371eda000480d8f670b5e12b4823807d1ed24f9479b8f5d1c6e0acc0dc403780263dc400783671b69004e009800f1b6a00dc021d0af1ed900de08781f50b5e42942d58f691ece3dbc2918471101a1874869888b0e3615447ae871109aa3dcc4038f6a8027003c6da8013214a3d9c7858e8f033a16ac7b7801508da12a424b8f6d0a46043c30e8379216638da00ac001011d004e0078db50002235a007c20100f227cc2d7800f00f2080434c8f6f02f63a3c4f98131020e3da40578f0b006e004c0b185890b3a1c047b393b30086102c0af82d500b238dc0cf88690862137c7b584d308d23db2009c1fb033603d47b781df0262041c4aa807927663d9c7b28f0b0a463da403485a50b62005471b8013267e493201bc0af00f2080434c800f02f63a3c4f98131266200dc71b809d00b224d201bcf0b0a463da47b781df020e067c01e8131012e01a40008955006e3d9c8f8886910c6434c0428f6a815f01e410086990a46003c7b781df02f63a3c4f98131020e01a4000809f03ea36a42db80b11c6e0254057819b04163e4c1ce85c5079a3d6c06e860705f222bc7b9888d236214d47b684771ed613642a840b1813e06d406883cd27ce0fc2057cf69026200f40578f6b12aa00dc7b389f909ba4962057c09503ea04c4034800112aa00dc7b391f110c6434c042c7c321ae13fc175895d1ed9003e1a3800e808f434c8f840378262255403c85af2765003e0078e3700f2080434c8f6f03be05ec74789f30262) (ReplayFast.packedGroup 6 0x7c052802f1c1e166c008803fa9b22cf458d8df30dda21f4367402f814a536414c82c5005e2cf458d823111a6221427284e7096237cc2a492371665007e37392d7075a536c326816100521914a6c82e7053200445918751167a389c03d40118c563842005c0a1013a002c3738a128017009404e80a126a600444c040098946002c1c880090cde1e042de84bb2842014401486cb0f061dec33586510e92002c0209023231a010c1f283a1003e366401f4043871a01ec0ea88a30006391c0218339060e18ac35a8ec880870f1c20140418ca2193c01480e501ce047c08e811b0552132c0288b1702c6228c6a886fb16f100fe0fb8bdd156648dc9de40138f061dec3f592410801002e00484bb0052004c251866b0cde1b2ca10865126260d7c9e08289001500b61d68bd4802742cc00484bb00521e94000807b0026408c6b8866b0cde50843c087830b7a014c0168b17007e50fc59e8b2315ba2bbc37681531752419c37d403f97ba0cda016c8a300063a1c1198eaa802701ec07280e7023e0474382943f006a2c6c246923d1311003e5bb88e511964da415089f5167a37cc6db4009807e002402a902301be24d425185bd0922039493885db16ee31843d280e70e0a047c81291972166125c2df92fb008218ac007802d1fb1003e15087cd001e152400940418eb205ac020816b0cce1e0c3c081d50c323afc33e8e96808334ac3b5403f8012015481180df126a128c33387810b7a1e0c24885db18c21e9481290b3049a01ec0b58253162e299a004c4a3001100de3b8824a806b0054000402d9efa19dc7e940159d7a3792009ce3d1665003e35a8b1a801331840048819006a1e9402a90b32046465c073811f24be0eb437382e509260a642658055204603940738705232e4094630811f001e2a8485984970b7a514c0b1801302d604cc755401380f618ac6f2400fa16605fc03d800113122c6c1318c1a801718ac5fd8f98801300d40168c6100aa0e343b381710aae0e141e383908003002c71b80131b6a03fc034809500123db40078f19000218f400a8229234e075c0f88f65006e11b4253848f09363dc47b485231ece102c22b90d310d6435c3df82f105ee1fcc7ae8957140900de0078f19000200247b6863d002a2f641144015801e3c640048f6d0c7a005455e856101a6029a00ac0091eda126c7b3848f1ed2102c2538f71004a11b40cd800f1e3218f40058e37002636d407f8095000200dc37f87f31eba28145689209002a255c10c8f651e160bdc06781ad1ee63a3c1c9817703d61a3a01bc00b1c6e004c6da803d01fe00247b680010f6e1ee443087c325d202b47b984d30a5e159a00ac0251ed2002c71b80131b6a03fc04a80091eda003c78c8ad1241208647b280cf03c63dcc33982ff0a49004e0048042801700247b6800f1e32004c00a80bd001640ac6da400b80123db400a84ed1ed61404269800f1e32004c0d78f0b037a3a3c09681c5033605dc773880500ae16ac4ce92211ede3d947ae851f0b8e0bc4084800a802b00540048f6d0ac2003c78c8013037a3a3c01b8db502ee3b9c0048f6d100a16ac7b785cb03de02742538f71007e033c1f482d31ee619cc72c8f65147a460201fc0091eda003c78c8013037a3a3c01b8db50b963da424d8f670816129c7b8846d02ee3b9c2d58523035e3c2c02b81ef007e025c096809d1eba1cfc08489df1cba519c175891f0ce500de0048f6d09524f9200ac00f1e32002431e8f6c802700247b6800f1e320004009863d0451004e8598db500d200247b687e31ece003c78c81d703da07cc0f881ef1e163dbc7b28ee7012e05dc74781c907ea3d7426984ed02120bc47b5840d0a3e1f3c22d40098012004c8598db48027004c00a800f1e32000401b8637045100de00980150012003c78c81f103de0174773822b02ee10149158e8e802700540098f690a2e002429f800f1e32000401b861b00ba089c024804508ee03340238001002a003c78c803700ba089c02280cd01ae1e4c1e980090092004c7b482ab01020b6c16c8f5d25460cbc020405d801242cc0078f1903de3b9c00a8db502ee3a3c2dd8162808b00dc30d801500263da428b80090a7e003c78c8001043a01246da847702160114023c0c92822134c02e85511ece011c44540458002003c78c8009002a00dc10e80491b6a042c3c983d300263da428b806f05b6020479b82cf05b20112024c7031bda1eaa01bc0092166004c7b4800f1e32000400a822903de3b9c0f68f0b012e07c47b281d7207608ac6fa851700de002429f8db508ee042c0bb8e8f24563d7438a82f11ee6435c38490d31b8100560098f690a2e01bc004853f001e3c64000819b037a06bc0e28e8f1e1604b400a8db508ee042c0bb803f1dce07bc01b822d00ae01247b3840b0b563dbc0308f6508ae025c43190d30fda435c8b6818505d63dcc2e3833b0a6a3daa030c1c5007e26746f484590e7e1984951405783ca16ac7b7404987a636d40858097009226749108f651eba0bc49f586530e7d012602e80012372141479b934125b60b3c022cf5d254653bc7ad40378012003c78c80151b6a042c0d78f0b038607140098f690a2e01bc000862f0c7e3dbc3c381e5006e3d9c02e91b90a0a4b6c06380411eba0b3c3dd8bb91eb500de004800f1e3206bc78581bd1d1e00546da862f1ede))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc60786c721e6193447788f11066224c077824d188a034c2149283180d03be54089b50ea603841ab814502ae301c121871316a501fe57980db16a6094437080e1170a303a035cc1115e6303c1c687570d7a4dec47788f1106601ac0148c05049a01fc2ba8a8080ff09343a983af13d20d5c1a88c09028a0cfc0c8807f223a0e9a035c0ef01b601ac5a98c0704a25192077ca81029a3aac1ab8163049a342407741098ea61c4c083c2511e01041603390f281ff0d0483088e90fbe415429381df04a901ce323807281f3062c07f83590db203e41e9899713322ba45f8816b25aa0a645f986ef121223ac31290f306560c740f588ef11ea0f0c46687af108e1b4c5fa871c81ff03fc57441038db24e0207fcbf117561d6c35b40f9976e062c5f98ae906522d0c5f8403d9126227c01e40f58ee20342079c437274502c61e380b081e315ec54440e386522c1206ec6ed173903661c88ddc81af04141bc40d5829a2b02069ca3b005103464bd818a80070e4400140cf8bde1e62066c3ad063d03160ab8198817f017c90840bda7e619a2058c347190502be3ae8ece815b193c33640ab81d603b438540a18dc61ea204ec767284d02161539490810300cc68b407da8be45242d94079875a0ba419e80bf096d01d60548dad03521ff441340719d460d72035c7d7088e25042ea4069914632e2030c14f029a2e9a028c051162d00fe1c6803e80bb0eac15183c90749015e2f4834726064b540cb8195054a0a8c42586e50046112c05f8eb91512144441740498dca036c053846302fe0d1c61e89e0808f157484540458302010e1db940c80831b643778b60807f098c000403d8ade03ca00fc067003d009e12c884a802b334c0b58014803f247487988f910aa1c3a00accd10db2005200bc753036100569e28cd480231bb4194814a801f0ee476740098db21b845c94003801e1e9400588190002004400b801500ce2cec03d8677007a002457780271c8a007c01c805f0b7a000c0a98b228013005400780010f4a019c03d86770cea002439f828b1bb6378c2309012807b003c40c800b0022005459d82850ece41346a44027801e2064005801100121e9400a8b3b050a019c56e800100f619dc33a80271bb637146f18461055e404c6e54027802a003c00087a500ce01ec33a835908da009c1cb8f86803f1d9c11e8a2b2059005600b800f00020d64004846d1bc2007c00a8e4b004e3e1200bc00f0016004440c876700b624d424890930aae4cc41c04015803e00246f0800f0f4a002c008800106b211b411d911d0b72392c7d5803d0fe60b0ca8487b70f723e5c7db90b710b60bbc1378269002e10cc269923d1922005200fc00f0016002439f82c3003e002c01f823f047a4cc201fc011001e20643d2800b007e09645458490807f003c004873f25aa0cda00fc00f000200246f082870e7e1e94005801110321d9c514838106f612441a482e304b6486c3c0878300be27fc2de86dd1d550046007800106b2002404f80a10126027405180251c9637847c28fb71e1e03fc17a8011003e3bdc7e081e1025e1482013d1d30fe50046004800f0f4a0044000801f0b5e005200fc0ed01d6003c3d287088023028c01280ed0142259c519873f202625da007c00b001211b411c800f0ce2119418d83591552004404f80a1013a028c0128e4b1bc23e147db8fb11e1e03fca7a851d10ce434c81b90e71dee0ddc7d181e32ac90046007864d001608e418d8009257a11941fb847f095d003e005823900124d0c9a290971a7e4ce498980eb01ea007c013837502e2212c02d805f04b216f4007806715de2b740088b22804f002c69f9097068e4aaa00fc00b1a7e4ce407582390b724d1400f86670f06524200fc00b1a7e002499c80eb01ea08e49899097268a4d0c93b8a8b02e2016c02f82590b7a003c03386b500f500460a980031d360abc74e400f9c9637847d18f971f0a3f0475593a514d2066c1ef87c1115230dc2d585c50c1a3efa005c4bb005253640078b3d0ee6002c03d85bd164600446f98db711964b2a008c4bb0052003c00f866f0f0216f4591866b0ca21d243a3801129b24c8c0c0853700522cf43b98e4714be38e4577401f897600a40078b3d001601ec3b9801115ba2c6c214844316461d4400f802714be08d4258923713662cca013c57f0bd60644991401f963610a459e86ed0c8e2b74596803f1be615bc5f78513014a391c6db85fb0302233c46a88d3112a2154442859111c2051459981cb0b5208046e48b06801712ec014800f167a2c6c00587630ae61b2c193864d0f4a0c4421b801f0afe2cb45a08a0d0b7e2cca007c4bb0052002c00787630ae61b2c193864d0f4a0c4421b801f0afe009a017ce871d3a0a346aa4027801e1b2c25d802900161d8c193864d0f4a15cc1888437003e160c3a5801109f21194351912f0b7e16941b182d70e9615040538fe8803f24f49fa400f897600a4004800f0afe18ac1cb836f003e35141818767120d003e25d80290c5600240078397003d003e25d802923be01ec008800b001245048b2901306de35148b587d90606009c3b381210ef61e0448385bd0b0e268435a800e803f007c0178e09051a3d62017c293051e36ba00fcfa11baa0a447a64011897600a4005800925ae0eb4a1094db0dce10a4222844307ee1914326807b02c2) (q (ReplayFast.packedGroup 6 0x25e35a8a2e81271be446088c5119a24545b5403d807a1b0c45b928480af2f4c53e80a9169d012604f805707a605fc04b8a45020a23bc4108093029625f4024803513f5024e0498a31013e025c4f88057148a1d5c0b5813f0dbe175c19489688127027c04b802913e2015c1e9817f148a04144778347104223c43a780930eca19340a586df12fa096412b868d2a32283a04bc09f02d6025c46788f10edd025e3b9809f00ae0f4c0bf874f0136026436c86d50e5e43e40f14057813e025c02b875b0eae272202bc09f00ae41d204bc09f00ae0256033876e80af059c02b81b111de06d40c588ef013e1d3c04a81f92a0617946b788c8812b1fdc04b80950dbe074c49d9279035205144fd81a113e107e6477887f0fee025c04d8095144a4a240e981371275074e06d89f0836b1dcc36c8ec3013d06c647781b1119a026404d86d31066260c4d789711e2227220d8c09f11de20cc4108095013226f44be86e103164de415f8145049a00a402481c713f5012604d8097113e499c50787f7013e02540c59279009224ea0adc8ef0e9e4d2a02bc16711de06c4477889f148a0eac0da8d6912fa015c5128e5b02b5015e44f887f0126025c04d809525124a6c4f88057141d06d64778821012a026437082bd064625a20d8c8cd113e20cc3fb809f0126025c04d809501321b645e881b10daa28c439d89af12e23fb44c1834725aa0f1c152939104c2280c93c9267127e278450d41b1813e026c04c8e650209059e04d809902ce23bc46689d70da627420b3c09f02ce04144eb416782fe027a0adc0970136283c93385bb13f5052e04a809902d2274209fc6f10dda2912089c58502c103064df92870b0a38d204fc9a90ea6292c3b8809b013239dc520408b84264ada018c3c91bea50b200ec01d129900b601687630bea0eb401885772a1a4cf43268aec805b00d41c681b1005a17d41d6803103a603042de85770fb6543409f81cf0b7600d437385610d8e4b5c910827b0e7e04544858d03011316bc13840318b3a16ec01685f50b7a00c437489a7121a027a018c5bb02b615dc1d6802d0fb616f401a814b0ae200c42598161076e00945218a4d02262712018c5bd0b76052c2b885610b3a0eb42fa802d0aee1f6c044815b028a00d40458031072e1b1c3158fd90dce2922018c0310ec618a423384268117059c0d6838f04da022a0d6c21f00ba07e20a5c16b049e06b40ad8577075a00b43ed85f5006a052a0d6c16b0ede23bc419859d00621b9c0ad81450aee0eb401687db0b7a18b42ea8667049a1b1c1aa833f131d052e0bf83ad0966058490e86e71339044e3af814a813f030443c8dc68117311c64d8c8d181e2dc45e340898112022c08981d0805b06b404f802d02ba056c314803512a6027c0ae815b0c521d8c6d481910312132423385bb0b3a14ca0d6c02d0b7a4f3c10e81b5041e00b40d680351b5216f41168228836b16ec107802d035a06d42fa85bd075a158411393bb1a2a0e7410c422d8b7a0874363820f08f508a61cb860a844f04942b086e910f108762ce802c841f00d41c641af96ba326a016c5772a1a10f4016413fa042022c08981d4805b16f40d885772a1a17d42dd80351b52027c1d680db041e15840168257050a198c32e813f1a1e0e344a98ed504f6340c39f8114805b1b9c1d6802d05c206bc1ce91d4827b04f4556420f8aee54342fa8035066635c41c686e72442513a0d8c5bb1b2d05c61ab82fa82c300e4264951a81571d9c0b88a65073a0e1201ac5bd01561b9c1d68d95006a05c4048917c806b0eb4373834727a602ac01a86510aee48643b381b10b324b140b091eb070906c62de80ab0dce45f2055c34727a600d4327857724320e440558a21050902ae3b38368806b16f41a393d30c9e19442bb92190ece0eb42968171006a17b42f980ab15061b42055c6e7003a037c0768b371b2a1a7c2b1865d041d00d61d683470aee48649e986510c9e1b9c54180350da2540c6e840358ece0d1c2bb92190a5a05c49e986510c9e1b1c54186d103621a7c49b8d1313de02ac01a421987fa1e5206cd219006705c41a580330ece036453f421793222fe2102d4451271068e22284370aae1194362864d0346271a0fdd4d901b641420fbc54b1a3901860308a8502a629ca0f9c20b298107c637385810b060a142b4803883df1dc44ed41e98066056c09a8e2083cf33a46a7828d050e3a020f2c32306522d920ccc1530331078e033876880231b6435a801083b71b8400b41d98bfa18d20e4c6d9293507161948b42829f0fb40a78153149d03fe3b888c9122221343d4884107722f141ec832d01fd070e2f88a52838309340a281c7005106fe0148aa50d2a16f436341bd8bee154a0dccd3f05bd06c63268244834719544f141a19282090a0cfc3ef07c506762528d72830b1ad425f4183944210620bcc6df184105de36d84e082e70d9427141698dc249ea0b3c5a30409052e36c8dea82730acc15a8d58826f0534a6640bd8c9a1b9c96b80bd125a271c1a386a882631b84481412d862a13a2095c67906c1048e41888331fd6213442241218db604663a78b72822b2c3c0b58b0f162243cc478874f01c235ac586410f875e510c68c94b48217311c1928b6e81df1b8436f8b6f01b631da03fc3af074101ae6088af300d601fc60286df1cfa303a03fc07f1502) (ReplayFast.packedGroup 6 0x2e342a1811503de286403d4115822a2fa4618854303062e343708b2d1e2241ac2c980b0830702c408a8183195e1b7c3738be918620d0455c85430ee2164c472906b11861ebc0da815719962cb41a8824d19de14e403d9461287a01ac3578d62836b04540c18caf0dbe1dc45f487a31861060e08a8ab917d206d40c180b0836b05140ab81a11995060e3b8811518622fa43008cee822b04540c18a77049e2f5a0c1c115016205ac0c141af887e01aa0c1c7570ee21dac36c8120822b045405887570ee205ac0c181a11fea05143b586d9035e272c61741af816205ac87988f7117629dc07c85bd03ee01aa0c1c029049a1dac36f8bcd2a6630520b4c6e71c1904560b580b10ee2045437085431cfd045608a8b4b288a2df208ac0b1022a16f403541158eae1dc435d811500fe0f2c5ac411594462d2a086c5d50c9e1944226810e8217385466e403d8bfa00f2077c8c90ef2244408640e1830204da04dc75d0d4902665de80f880ff54cc0e089ca80d701fc04c816b0e9e03845b688c900d5026603f874f01c2026c0778c0d012a23bc4648bc301b62a74127809881df062c0b580e109e254cc4e58bc3049a051406d81c7153a093c63f409b82d61d3c07086d902b201ae3b588ef0eb602540354099806a31fa03fc07f178d01263a984db009101fe3a98183153e03bc0708099188e23943d788cb00fe05a44f28c97021638746db807b022a0ca464d86ef01361c7a085c183153e01fc04c827d0f2a060c8438a9e80ff02640858b6f035e060c54f80ef0132311c3a980e10ef20cd47fc883b076e0a6403f835082d3060c54f80ef0132311c3a989e501c21de442a882901b62dbc08583351b920edc1008169028a22cc0d7c251022905a61d785f703aa073ca1d80a5031a05a41608299049a544c5bf4183993606bc04c8c47022a0ca40da8b6f0dce0eb40e18c0f068e0a248be8c9708521bbc04b807b0306031464041af838606d45b78c0f068e0a2404c89e501c2093412b83a9190209849c883910d8e20741cb81af1f8106d614487530132311c07082ab064a046c6468c9b036a0ea42b28c8118ee17b422386e5188a497c5248099188e1d4c0708809112d070e04c8c47106a326a04cc09916de1b845e380e1258620940e1828b181d070e04c8b6f178e4b5414c837d0229026664b8c9b01322a7c5e3875301c21b643bc883b0dde05949c18c0e82cb4b5401a8299114609e204ccc9702ca029c06d8165014e070c04c8daa838705946468c771912283464d41658f2605940e18b6e82cb05946078bc7022a03840ed416584461e4c2f883b325aa0f1c981804b031a16ec00381d502ca00840e182028517005c08a4099978e1d4c4f285fb01c215fc30786150c2e326c144828b153e23243bc891110763c1c03d92190c9a1d8c19f83e106a60264640428b832217ac02e821f12610a2636c8c96850f4e0ca1981f6849f05ac978824e85030edc04e427b812a23bc119c74f11921ddc3b98233031509de485811481ab035407c426f8e9e43e404a426988363892131c6df045107e617d922f191d077e04a8e1280d701ac5d1410da0c223a429383b90682215441d87b307ae0f649939055021a077c0fc423f849219341a38a21047e1a5a0adc15b0129074e1318c5300ce31543b88757132a1daa088c1110a32074a11ec23d0785098e0bf8c5284bb41dc39e84fa84ab10f4056425384c2092612b83d0848f35dc136424596a22d1c6b18b448487025447780670e9e23249e28775016108fe12c8eb90051068e0d193a2847b21240e942358dca51ca119c067045108b6126822982321cb439b90e083e34e6400a40ff83e21992024c04901fd089e0248d74843b01243da421980921e72109c049226907e6024825483e301243cd41e380921e5a0e9c0490fa906d608a8251178d06c67d58d4d1f6101f6131807c82cf339c6a18c5882432adc9788cc8823f1ad451340c395ae196c5b140b199e62fac0b580b1171e1b84440941a816302c435e8b2e816302c466680c301b6172455d40c3805209346588881024233c2058cb0b165e33cc360876f11de20cc05880c3049a4c9c5f540c381622cbc67986c10ede23bc419802917d63c445c780db27062aea058cb2f19e61b0461980b117d6047c01486e502ce2aec2e48ccd01a62a8c22385f30c9e00d4061416799e6047c01480b119da2cbc360876f11ea1ebc06d8b8f21ba289a08fc0b119da30cc679811f25aa35b4678411f965e33cc360876f11ea205c1268083052e0ca462d40b198662fac59780830eca33cc360876f11ea205c08f824d052e0a5412e834727220c5450e83290646316c5c783ab04ae07c4058411f8c9a2cbc67986c10ede23bc236802901a63114666842902a61ec453c92a0823b054c729411b8dc2084470340fd855e0acc7a140e7883a109435640d78b5e3eba047c5af1e5d01b61a183508003035c047811b1e4a04747cb80e701ca4f947258d27011a0e1c9e7802100463d3c755846b0ce201b4000817504ee3bdc1ba85b50d41035e047811b1e4a04747cb811f1f7603f49f28e4b1f6201bc28b808d070e4f3ca61803b1e9e3aac7d58dfd0f4e0acc639811501ae0c7434e414b95ee1b1a09fc6ed1679041657b8028813f2b243778acc81371abc05e407f867e01fa04cc14515da2d22038c29900e1))) (q (ReplayFast.packedGroup 6 0xd640b587570d0e420c51b8921076e04440e2834716d61f747ff8b2882230bc40f589cd0786212408840c38186003c087817f012a23bc6d8800f021e05fc04a88f910aa23bc41080a118ae2e2c8ce8fdd075e0d1c97140c38242043c061800f01622d0c4418b8a8243003c0878bb503162d2c1928b430161043e00780b102d643cc478810f0e9e431c2c9410f8142036c373812f08c6048458a810f164d04be00780b102d643cc4768feb11ea1ebc3ab80a103162f344db8687146e26e407c4121801e02c40b590f311ea1ebc37380a101b6118c09080f9031626dc5e64121801e02c40b590f311da3fac47a87af0142036c014825904ae1b9c3ab812f195227ac65686b90db228dc4908cab076e0484638412f801e02c40b590f311da3fac47a87af0142036c014825904ae1b9c3ab810f1412339435c8a371ac6338c1db806b024303cc3ee410f801e02c40b590f311ea1ebc4db80a101b600a41268757005a51946644077a1e623b47f588f50f5e1d5c51b8b430db2248425a83c1077e084a023c3b3031605ac05387930931003e03b80a119de02c40238caf0dce003c2318ce70a9207ec50b8b2d021e248446e886d005a332c090807b023a050c0354121816201dc0508047195e1b9c007846319ce15240fd8cef021e248446c8feb11ba230c46d88cd165a14e40668c30823b1b1405e410f965a01dc50b86af0d6a02f403d400f8162316467786ef021e30c43af8121001d043e0878077014233bc3778c5903f6477c2a186e7119223fc48888bf019a01eca1e8b2d0d5e237a087c077014233bc3778c5903f62fa41da8a17049a095c12c8d7f165a30c41948347012e01ec32689c680ef2e3405080b123be33bc3778077021e012c62c83251d9e1c9c19a404b878e012a087c077016233bc618875f146e2444419811d171901de05091df171a0edc03b804b18622fa40ed8b2c8097029c135804b17ba0ebc1a392d52606067c003818d0b7643da03bc3b7298e02841d78347074213e45c68c59064a02c467786ef008e0f7403b807b012e2cb203bc765284d011e023843f00d604bc05080db008e02c43728447014e118c62c8ccb0ea233bc3778b8d0ee2225a023c0a1259e036c02387490c9e19440874047808e1b9433386af0cda09340588cef0dde028406d8b8d0dc2029c231855518b201dc1928a010825011e37286670d5e19b412680b119de1bbc05080db171a1b842fb83af014e118c0238c59064a104c46d88d910423fac16082bb0b16029414c8c310a1e52449188efc825f1afc596411d89ae2fa208ac54700d502e60b582628143045408e806b0b8202c405c874f0ee204bc0c180a100520934a22835712be3272050c11d0172045403580a104822e6c2588ab51a722ada050c12f0306028408a80b9023a02c40358209288a20d460f843f0dca025413f88ef014a1fdc0d5412f8142045430d80b9061229dc104812e8143028405880b90ee2072462b4155841246f4022893281732fa455c811d01621dc403580b9171a16f421786e10752332a05cc115023a02c40508c59157208240aa806b173601ec48c83b70ab21b9421f822f17d220d46188347075a110453a80b918562cb41c890231532447416292a282ab2fa405880a118b22ae40a68209106a30c42a18771195e49a436f885506b624cc6e483b704ce2e3208ec155023904be7168ae6823b059408a861b01420b4408e8bb517d208241849075016223bc47b82210fee1fa44c6817d03c204bc0c3411d82ca0b44050816708520474058929311de224c34281d3041202c494988f910aa0f641db8237183e23bc3fb8959131a06ac15b8181281a2df208ec1670852059416880a118b2332c1049373023a1a141a083450fca226c0be87ff131a07840c3d1d7030d059e0b282d10142059c62c8ccb041204743f2890e82cf059416881150c360c248f4824d08da3114014416594ee2ae40aa81831f122aaa0aac5bb022904861948b2c822b02842a18121022a05fc6778c3118b2339c36c82110fc202c203fc16b00fd048608a80a1152229641948a87156e3c140584115822a2ae40508115024231620a4c03503a5048608a8ce702ca1d4c08a812101621dc40508347042206d40e083b7077a0eec9fb8c2b03020a645088cef0db21bbc0ac8d371256059c488872f0c92192c0aa8149065a17fc10c41c18ee24bac36c8cee836b08440da83db109a05645c541b58142030a0b2c11517d104860588be901421dc43a98c590236339a08ac11504860bec04a88ef0e9e056401a8120822b02c43b8809511de1d3c86388c8814304542a18165012a02c44788771036a07040508713170d02860508165022a0254477854302b1073e11d925f156502860e381c102ca02c43b88115012a23c42a18b8b014232b20e3c5ef03871b9424441c182ca02c43b88115012a23c42a181c10f26033c0e1811503824b540b2809511de20cc05887710a8600a412682cb06ae3834168818f1191070e9598bcc838306d42a1811502ca0254477815919c906d60da816501621dc408a8067038201ac2a580410262048408a8165012a23dc45d803503ee29aa0e0c165022a0254477854302b216f40908164836b059405887570ee2045403382fb0ed5060e0a68153155505960588183022a33bc5f486d90dde05920c1c0b1165a) (q (ReplayFast.packedGroup 6 0x5fc1a383ad047e01040978a9901a2044400f81d2822300ac0bf823f00820e0c068401f8502007a068c16b21e623bc3b8950702d6074c70c8dd2810f05c417d8157031d016e015805b01a216fc035828302fe05ac04390f311ea1ebc0e286b91ac608fc624408782fe00a4126816b21e623d43d7818b0222312c043823f18c5044687988f910aa23d440b875706523d7c08891e881a3016c0158b771cf9016e02d86e11605016e0cd80db00b616ec37285f100561224007816b21e623e442a88ed1fd623bc44f889301a2420c0f28b8116ca0f6c10083af0d4d0346068817f06b2003c3028603029607145a1897306560c7411e414b8eae062c3b68b8081a305ac87988ed1fd61d5c51b81e50f5a2d9202dc05b038e05fa02dc5bf0bca016c5d28c45089602e432b91a10bc502e637285e50cd250f43a38741297a089422a405b8dca1794432805b08c60e4492f824d0dca05ac87988f50f5e23bc419857f0ece48dc816825b12921304036853f0cb24f4419f835105f624840c5405b8afe1794372886524be09340b590f311de20cc0158767246e40b44a4825b00b608bc29f80b927220cfc1a8879f14c502e62f2816b0d8e12241c8806c8133010403fc5bd00321d9c2bc81be808f4f4400740418b7a02e2015c04116f62cfc36c802a808302640b58041163216f45904041808e01fc0b5809900d6152c0208b21017300d400c4099a52623c43a780991d2a164a04cd29311de1dc404c92f101a1026603f80db252623bc3a7809880ff2704581407785f6506a033c14b0efd011e023834700ce01fc03b86e50b7a111c4a0917d006a1d9c9578da5006615dc849845e8133056452e407f80fe011c04a88ef0e9e0564590407fa88a2dec023809511de0bec6c6406787562dec0338aeb166a0724598406796f60f4c023809511da3fac47a87af11e2019c3a780291d2a09343898119013101de74a8b7b04de011e02382ab00ee066c0e04077808e05fc03b80f915f2296c03f801502ae1aaa03bcff5005201dc126922f01722bd2023c17f008e070c1d58aeb005238bc4fb824d01722b8c58e8a5515ea1dc403f83a91625070e3a781c2808f05fc3a7804703872b6457c8b350eb61dc49c64047808e088c3c983ab12f200a40b5824d2a662c0424c8afc808f088c0238af080ef2b7c578894307a60aac0b58077031507060bf83d303820a0c4b08af9166a05ac03b8b30838305fc1e98a61125229440b5807714b906d66df93d0836317cc224419f8e02003a0c3c74f11924f1439686b083070574a8641799b56003a0b3c42d00d505462c68b48827304e415c8d5882730adc79487f90ffa41ac429835702720f6a0a3c75311fd04c63b88370825f1b9c1d6834704ae0a9499092d504e50486510834704a64e42087c75311bd02263c08cc480df054c537406d80d6199c23d81b10c9e193490f400182ca01b41c3838d00d61b040bf8019049a00043b780830cc223d440b85c3052e0224231832302c629a46aa406d80d61aec0bf801902ca09340358131021e134c09083ab15d61dbc47788331df6051c0a888f7117623d443780150a96189c0bd8485090601bc205843510b201b40f141218ede23bc419812f28c9043e126876f11de20cc08781210eae51945894121983a4264653410f849a1b7c08787710241043e36f9533021d04c6035817f02ce2bc43b88131159d05a6216817882cf1dbc4768feb11ea1ebc1e982ab0133250c5788227031502261c3824d00d6378414b85c30cc61b1c1d682471aee1a2c6ef87151bc500660b283870b76022400c8b77071a05ac3a7856101321dbc69290f881130e340bf801902ce059403581690ac2060c33186c704da061c04c8088830f095c00e91b304c240ca0c1c56102d602647dd401982ce059403586e5088e17cc21c816b003246cc2cb838d24321b1ca5d81b081330594126809902d61dbc4778833245e04bc62085070ed5059e016816716ee05ac0bf818303161dbc47a87af048a061c5e4879f15e1061e3b788f50f5e1a1c4908ecb062a26b404c418382ce2ddc0b2816b0459059e372817f08c6036c05341658052059406d8167014d05f610282fa82db24e4464416782fe00a42fb81c282cb00a450a80290dca05ac035917d174a10a4225816502ce05b43b9876f12f623ba0b6c06b02d62e9401486e522fa10a4225816502ce05b458c8b2482db01ac0b58ba500521b948be8429089605940b3877302fe1d3c0b68c290db21bbca4781f11fea2d5a0b6c06b02d62e9401486e522fa10a4225816512a2059e326817f005205ac0c594d50ed223bc4198167184a2c8466f89fd1e222e047fa8015220e003c3b1857f12c5059e0b594d50ed223bc449945682cb05ac36386fd0efe19140b2818b0ed223d447688c5107a059c2e48a8d15962974562855b20e61e247e34167984a2c8466b8e190ab505960b586fd18a1050e2f4800e825f1ccc3ab875b06a22eca090c76b278a1d6c087cc2902da3072000c06b0d820e3400082fc818710f4226855681631acc03540a184a20c843a98b54801f043c00780a102fe05ac04a88ef11ea23e4419881710aa030c06d8029049a02c462b818b16560ca47af8357022305ec14b40b181621b64061800f0142036c014825904ae043c1da86e71ba205fc04a88ed1fd623d43d788ef119a) (ReplayFast.packedGroup 6 0x2eea0dfc001176106e60008bde835b000463441a5800233720c7c001187d061e0008cfa82ff0004521417d800228fa0b8c001180505b60008c2682d700045a0416580022e0a0adc001172905460008b66829700045ce414980022e8209bc001130104ce0008c6c823700046614119800233fa089c001188504460008ce0820f00045ff410580022d7a081c0011529038e0008acc81a7000458d40d180022d3a05cc00115b902ce0008d06815b000453e409980022bba045c001160d01be0008afe80cf0004547403f80022c8a015c0011561001e000808b197e00ac0078067000e0a0c67d8d0703161524037803e8117001c06d8066807f00b466e40078002019c045803d1fea33ec564800706b200fa045c00103162b240038753117a1de441d9382807b0004a6c40078002062c3a9802b001e019c68388bd187e4b5498183c7030200f4564814d011633ec3c98ff529b232fc04c8201285a0b1c00388ff20ee3834034889d0e7a33742e884dd018902660008c3f00ce341c015800f03164c0c0c0803d1592022c67d8ff529b20534a6581a6811705343fa403d8002062c015800f00ce341c1418cfb005a3374037803d2005021e0008cdd159222f41d4402b8002019c1d88a430dce396c043808b0bd606446df859b013207340d6802a813317ac0c8821f0762188c08988b48117026432683eb000222f404580670132062c1d886e7010e1d4c3d4906b0c9a30fc3d19327028a252c12681511d6e0954707839d12890266000806707621b9c72d8cfb010e2cf465f8549011622f403d862b0d6a1c743d792c30315021e00080670316025445e808b01b62b2437387530f5241ac0438f30812b000406d81450342252a045c00103f62b24000818b00ce0ec436b8e5b19f65364043803f800230fc0c58287129e01ac052842b037201ec01f8b3c810f000403383b11cb633ec1a392d526060a8c1528181032e065459e814d000217a452181370ff21f9c0f9806b27ce02cc425407f80021d4467d8d07117a003c76f81a480cf00040338cfb07562e7445e818b0ea601dc1288aeb197e092c564804b03b630fa03bc0011679019e00080672606060430d80a715922e740c5814d026e2cf408387f880cf062c0008c3f167a00045ce88bd03b5018e0c587530235016e00081fa80ab000457040418002453c5ce402980021e445ff401f8dca10ec0564019a49e003a004c3470e99000e2fe801480030004004800300520062004c01f0082006400080a7041e0022020c019003e00d400f807f0032007c01a8019003e000c1a392d507564c0c1e384d109de3e4c1c28741039e034a00cc01f0b7a0062015c5eb0b3636ec142401f803e00ac020805b0ee605ac03b801f0056010402d86e700aa09340b586d90451016e3738055049a05aca6a818b0ed223bc41982292a660d5c612850702ae036c5464055943e0592020c01f0056362402a864d008101560b2818b049a05ac0fc82288083041418d82390f4900be6c9800e805705ac0ef88ef00561d3c0ac8d2e805705ac3a781df11de00ac848816c805705ac00081df11ea1ebc4628015003e00ac70c8041005e036c38b8ca1133e328a020cc2918461ae4612402f82d6077c47a88c5072e386400f816b0056058c1c68ead093a44044b286f900c1007e0008003003e00a61a3864d047e4f4416e401f80064b5414c834714160f1c98183ab003e00ac9a281630266380c0208029005e1b943a0864f06d20e1449a84551f26112c36385e925223a7c03c81e70f5612aa020c299026602544778833049a05c413d402f80ce00a200fc001003e000a013c717136e357a00fc0a7068e4b549818a0b01b60a940c680270051002600183b30002029c1a3812f1532380a001c00102fe1e5400186e70012015412185e922050026001800105f6007c0bf86d900122a4c9788148803f000c000817f012a23e442a802b0db23d7c10a80098dbe1b643ca817f012a23b47f5827d01b6003c6608cb30bfa51f43ab8fc710861bac189857300d5000e00f817d003e274c0008009000605fc04a88f711760264045800e803f2c0c001c17f012a23bc419802b0e9e281c017400180060004503802b0e9e007c4778833005f232439b8773173e3fb4700401f82d61dba000c0011fea05fc04a88ef0082036c0b5818700023fd40bf809511de010400180db02d61d3c41c82fb0b92056466f40018002016c11f801f0bca016ca818001012a23d43d78003005600bc36f85bf00d6038c2a38c6b03ba319a02dc003163e000402ac09511de00a41268232800316fc000401f80520934001802b1102007c02d86df00aa4e045d940558dbe015202dcc1d0206330202ac16b023100be04a88ef119a330465e89cf04620ca414c92d5189d007e04a88ef00061d3c00f81591981007e36f82428007007c0438003001e05fc2dd817d02b5000e02d8003005216fc622844b174a06fc00f8087066e05fc015808d0722058c05c92a3005e195c3638275125e2a5a001c0030cb2021c1f5817e8007021c0bf80d10046018c02a8003010e05ac0359237072211ec03684eb250d0346043817f003e4dbc849925f0aae24d49e84087803e1d5c3b8816b07562bac5bb876a803f016c0b590f311de20cc373801f1fea00a41268e0d01a2021c9e240d182d621d49e2401f8056)))) (q (q (ReplayFast.packedGroup 6 0x17bc0838e0105f6164c3bc88950ffe16ec05681b9044a163c9bb81a70ada060400741938022034405682fb020e1dc43bc885504123722035c45300d50646239806a831f11e40354083810601aa0c5c47100d5061e2a5806a830b1afc035417f8b8a17e20bec5c50999003e2ee800e82f3177c00741698bc2003a0aac4c5001d052e308800e8273184c007412f8c2a003a095c617001d0486307800e8217065c00741018322003a07ec585001d03d62f5800e81e3179c00740ef8bca003a052c57f001d025e36c8920810302040f44095849204ba03bc5f30469011e37281bc80870ebc0214027896a06fa008c10700ee078c008864d000e00a401381bf068e04840dc8047013207ec25c811d016601ac6458d4702d1009e0fd80bd0ebe001c1d681e30dce0bec35786c500d6151c645855f11b6236447183b910fe3fac45d81c1004e03e404a81f70159009e72d8e0d001e06e42168176802301ec1d6807703c61b9c08382fb0de2001c04c8011004e03e472d8e0d001e3a8c03981b8804f01ec35a8647020e1bc417d8185004e06fc46d88d9068e231a008c0990de20bec0e082130022025c1a381be80e7191c3ae877100e612e42b788cf187223448554077820e001c03b8ff50382036c3b882fb0b763a8c46489110b1602940df40cf8c9a1d9400440a585f61dc475180ad044a055203bc0db015a03e403b85bd034201ac0a281f711721f9c0f9809880ef041c0148077038203e4052800f037207ec067853f0a961c640d784c2819f029400785e905f607ec07a88b711b6187c38e85fb0d5e4a5c07840b38d5e1ad405e807a80ef041c07c80a5001e0f4c03b40af8a92078a052c007014a28340f185bd00d6152c01a81bf17c21abc6849104814b06e475185fd0ee21b6437781271c2e07640c0875f076e50340df40958f1617ec2fe8178810f1d4c02b8d1a80ff206c9718a3680f31bbc08d406380c601e471d82ad1c7d01e607e82b080c73d0c71982af1e9101363d18104808b15140354043869e1c92003c04d008a1b9c02180070b760f3a026c0430b7601140218007035a02cc0c3821500c6070c386804c80c701140168042809b00d40c74045809a070c02280a6809b010c02685bb030d01360a58007035a083c03140458b76010e0228205008a010c0078007009a00f403bc7950bd21e62026c04500b6011401e8043001e179402686d702fe0d1c03b83b7281a30ac0ca82a30afa1c644a2844b13b901de0e1804d06b2011436b81a5000e06b4059817d014a41ac44a88c3031643f4a9a927f06a60d5ca8b84290e761ccc126804f0cde2694357807b044214ec33f8ac3015e0bbc20580fe809b011404a81a4808b06943a8820f008a070c3bc883b009a261c0c7404d809a052c1078007034a1d4402281ad0386062c87e8154809b01140c5808704a201da022c0450086432c0074045800e06b4059818b008a01240c740458086003c4f083b7068e001c0d6818b041e07f40da4043834a013406780430296029c03c818a808703bc05985c5042a061c2b78751000e06b41078043038614ac02292ea808703bc05985c5042a062c09381810086001c0d6820f03fa01fc0f040ef8166061c3a88007035a063c1dc875f29a1033e05985c5009a08540c38007035a016c0e1807704223d7c42988bb299d01e600381ad009a061c10781c321fa084409c404d80f208140c5820f034a1d4403c814b0ef220ec02687331fda01da026c20f0166001c0d681a50ea215bc03c814b119220fc488804d031e033c1a388ff113a236c426817d1b9203bc87e810900ed03be1dd83b70ade19ec0c0812724ce174c3c4810a819f001c0d681a50ea2083c19a814a809b0ee43af9061009a03bc1a0812a80f306942b78751000e06b4059820f00f2063c1dc875f012a062c02680ef028e0d043528679255102560c78007035a02cc1dc805b014a070c835898680f3069408086d7007a016c0c5856f012a01e494a80a5800e06b4427821c80f302540e183ad0bde033c2698347055615bc00381ad016605f40bf83b7077a0eec61583a305460a940c087670332499c2e684b10a3e2e5c3fc868324f2083405290df0a1e143471582690076085c90b819300f106662e288a1114e41ac44a87ff06ae49fc93c824d0852029400f91ae8203001c0d28751041e06b40c588c9109a0eb415581010332087682080768333001c3a8820f035a062c46488db109a051c44e8347016605f41db83bb0cf6060409392670c061e240858f5f00ed042e1ea8721043a21ec40781988203069400381ad041e051c44e8feb068e15bc059817d0386021c1f080c50e66013c08583b7077a0eec1d1818124ce38e447d85d30202368a085c75106b50006000810a81ab000406a40578002015a06ec00101b9027e000809e827f000409f423b8002133a034c00100d101ee000807a847300045d642378002391a119c001124908be0008570845b00045fd4229800225aa113c0011131089600088a284430004315421980023b0210ac0011dbd084e00091dc841f000445e4205800241420fdc001135507e60008a4683e3000462f41eb800232920f3c001183507960008b7883c700045e941e1800232fa0efc001189907760008cb483ab000452f41cf80022a9a0e4c001158107160008a708387000456441c18002) (q (ReplayFast.packedGroup 6 0x6340c0800b0002000c01780050c8a193449a800700b608840218c390962011a01cc18d0312060400580010ea200143ba8003005e0ebc039859500961e5402d8fcd0962011c01c80850afa3aa403cc4291f9d01d60e0837d011501ce0c080438006029c2318007000a002c000856f0ea200641d7895b03be010c0f1405d8e920432005c003001604a42dd879480ab37240f840198036000c02a83af00e6079419b822d02a217c409b86e502920174326807500f213241a38019020a0e241cd807c80f3000c03981e50172006c02e8b9b030a05441168079076e0f5c42887af00b6010438f40798006006c0a48337045a054403c8105071201f61dc8f9080f30ebc1d08003003613e404e4075a126007a02ec003075e006c0a48151045a02e403d8ac30b9e0edc02e810480e7000c00d81510dbe01cc08280d100920522039c3470006006c0a880b9065203440a4800700e31b7c1d78131076e0e8c1d0818102020a64395401b8006012c02a82230f260ebca64805500061e4c4bc81e50096041423186d7076e0524020875f00e2006c18a87bd0b7e0452038c00300960e32021c3470ea21dd4370833501420edc1d183a103020a64093804300f6081c0034043864a193456d878902d5000601f8111000605941d78323000201ec3ae86f10086118c0e98ecf0b9e0edc0b6805d868e0e849a2809c800300fc02e81850006059400287751d4600044fa4065830a1b843ba81151d4639ca02ec05508c6074c00181650dc200fc0028775005e0ebc07993a3088a132405081b88087005400281110bfa000c0b286f11e0e24543d7811f007d00160808004805f1c8c005c463014d001607a80050146037c07480eb01da1c8c01784631261001600183af199e03d400280a502d1001602a800b08c60ebc07a87870006001400789170c660744228805d074e010c26480e502aa031a02ec3af1b3e41a40aa83c50965001602a800b01ea000c1d7874b01fa0e9c82794b509960a9c834821b03a20014336400b81ea052c00540558006029a00cc623084219b2005c0a5001d000e1d7805b0dce036c00380110ee61d4c0058723003201546cb80030232046c088814709720e2c45f842902ce36dc9d1807a800700443a980070ee6019403d82210c8e000c038805c80cb0044003807300f20192039c011000e1b9c03a800100e501d608e80bd045e059c357809680ab00640058723000e036c02d83af00ea1bbc00387730032036c1d7805b00161c8c03a807900221d4c48288a500aa06046ce85bb0221015602d801901b6001c1d7800b0e4601d43b980110ea61de442a813302d63d7c1009041076e546483585f1281a0c2ca4e805480eb0044373806500e712e43a987732a32241447f906b114a22fc3678ffb0e721cec14c8ff106a2060412683a522262612032c77303be034c059810e80bb046c3ae875303d601742b783b7288e3ff202ec7530136046a021c3af074e0e940ff92de8033002c391800700b60ebc08080f500324b142fd87950272052c319845103a202d407d82a32922010c1d383a502c21d2c3a290ed060a0c3c0b484b101ce01ec110838928d6089c7cc400b8506002c08080f50032017410f812b025e24c2005c02d0506036c008805b00161d54032807500fa10ac3a980070ee601ec110864700e6024a03ec09500f9024e3a981dd03ce07ac08d83410ade17f44738911047101d606d8283075e1d14032874100221d4c00386e700b64e8ca75807b04421abc3b3807300e901963b1807b04420e5c032400b8506170c005807b0dce287c9d18257085601f61d783c71a2205ba005c3af00164b14373867100fa4b541a38d11012a0da49a287351d3e0fe442580bb0f91002e14180db012619c41108397001601962b0822f0ce21b1c0588fd88017024c338877d075e01f498183c7068e344404a8369037606dc0d9816f0f42002c42584ad00c901f63388221050600443a9800701b6016c03981dd01a6079c08d85fd0d6a01f2039c00302d6097c0894003897201cc001946a812701ec049842b06d902a60ee81e717c2046a049c77d05061b9c98181b30f42287c2e1401981ea04041d7802f0032003c051874708461b9c0b082850c4619b203ac1e701a6024c08d40698972001a01bc069006e03bc24486d7034a4c0c107810103aa071458480ac80d300dc107806903aa071405681db00cd01a61d580ef0446040408b81d0806f001c07784890dae06943b9803726064b540c08299038e01d403480a9030a030203ad2d505324c0c0c081a50ee61b5c0348075015203060cd80c101a2015c01481a9144e1ebc3fd40c184a2010413c40a98336026411b8df080eb0934357800a80d322cc0f1809901a20c8c03a403787562bac0cd803700ae1dcc0cd80ef09121b5c0d28793024201a40c081a90ffe16ec7518778806f04840d280370f2602a40cd8c9900d100de3a9806f03ce04140898251006d01a6077819f02f201a406080c90c8502a65bb875326f241ac0bb80a90f461dc40a441778b26046a04bc1771a8e025a0d2c5bb044a051414192470096045e1d982230be21e4c1c68116834306e40b28251007d05360f1814d039d045e2038787022e0b640094199a786056a0cbc4431bed00263b38008832b380400880ad05f6065402b87790ffe06ac2dd8224832b) (ReplayFast.packedGroup 6 0x84053804b00122f743c0800f0dca001c02d80191d4606943b98005022e20b40054021802e029c0008781001e0084011810700021d4400387730dca0ebc02d88ff117e078c2b7875112b6060425c833116b61b4a011c017014e00043c0800f0dca006400481d303d600bc032803e8043005c00086e5000e00640048021004600940e9816d03d60c941a38070804b009400b400f814a0484080800e804b054c003877300b60972011c009002e006400387730222054c084816a8043002400b80070ee6016c01080b70221008600b8019000e1dcc02d8009004202dc0e94021a0fa001a00bc0230ea6001c0ac88db041e008401386e1002e0d1c004822d00661bbc38f8025006a08640a786b50142061403d8783034500d6370800920ee22cc084873d034228b40ea403382d625940844021804e1b8400b802300124b54003820f044a0a6413c81090dde05aa00bc0230012005c01081c502ca04140a4815104ca01241dc81228043008c00486e100422594089820f0f4500860048023002e1b843a9859320d600cc030802106ad00ce37087530b2641ac004804904324de2018c0e300ce01240814017802e00c400340278082009a00bc023001208cc03086e1029e005c3b889648063008c3a9815912221dcc36c88ff117e0eac018802d8e760cfc399802c806341dc011402d868201fc0894027817200240118233000e1b643b9802700f60134004802302ca07141a386d90ee61d4c0a483a9018a4b0c0ac83e1049a10a446589110e761ccc326866d0f0601fa013c009004608cc00386d90ee6153435a8105021e054496a829904f1008e01380ad0046082c07c402385f6002475181070b26225401181b9034a4ddc01b4027804602b417d80091d46041c3b8890511fe1ff47f5802d034a06540d385fb03024c0c0138006805b002475180ad05f6041c3b8890511761ff407c802d014a00c42fd8225299a34740c080390286003a018c1070ee2002417d8ea3272900b607c82fb00123a8c3b88b4d1209008e0048ea30326070200ec1ed22590026004838d004616f400e85bb255e08bc2b08fbb005a09c46ef818f01ad00b62de8df90b7a4f9400e85bb255e08bc2b08ea71a4634940118fbb00123c8c0ba8ef51b5216ac2d78f0d0396067c7dc8faf01aa05342e3818b0715008e004838d003a008c2bb859f0cae11342de85bb255e08bc2b08009011a3a9c1388ddf266205ec09d8bc0804716f400e85bb255e08bc2b080090046198c823838d04e216bc02e40238f021abc2de802d004645f2016c01d0b764abc07885bd045e00240548006804700cc3578023006210a42de801d01e21dd42dd92af045e1b7c01680f90ea6011c9608315011100b62de801d01e21dd42fa85bb255e08bc2b0802d002202243a9812c805b1dd4043802c806716f400e80f10bea1e0435785bb255e08bc0e7917d0852038c04b8006806316f43c0917d003a1e142fa877d0f024abc2bb844d276a153ca9e8e0f0022100c14c87530732486401840238b7a00742fa85bb255e08bc2b08009004500b6034838a803b00b44bf801d017e00b600e85bd001215dc373802d23664f3c1c6921900f61b1c058859d00d900762de8a150039008e1c7822b04763c8a00ec5bb0b7a15dc2b0822f0046007490c8034803b16f4011859d007a15841178d250066007416a81450aee0cfc3a2874912c6073402c807320ee015a01ac2211f7900ce016897e806300f4021402380120e32010c10504a201ba004c0350aee002422194c30b76111c5bb8443032e033c11780070ee601ec36380b11c0a34a4041813f26d100260108009006a15dc01187810f06167c040815e804715dc01a8767001244ac2de917c804316ec01a80a6801315dc22681830b7a16ec2268021001200d42bb80310ef61df4a43917c801300d400485bb0066014c02f805902ba08ac11d85bd004614fc03b839104ee020c6c84023847608ac22680070ee600ec0118589040a011426985f30dca06c434a91330a1e21e403d852901ca0494768870500aa01ac0318435032221746c78d331b161f1445840639e3a3cb4718849f01b90156799806301b901162b080870ef2215402a4033801211342dd85770b7a4abca86822b047600cc0228391215e3c8a019c009089a15dc2dd950d047608ac95785bd0ac201147958d9b027a064404740098aee00242dd80332a1a49ac06180d9012100ce00492af0b7616f401a822b0476032c0194045847608ac53d814d008a0352019c561045e348473d8087029a142406a40098ece15dc004813526c600cc004405d9f52377c0c88fae8013057c01a857700121c8c02e4031a5aa080c01882a880ab361c02a815a80e708bc2b08e48808701ec0218006808f06640ee4039815e03e2017c0030b41002e25c877300163f3401f400b8ee60422002c1e701a6076c0f14001805e00143ba801900b60004089816b002e041a000c00500160004017805b0006029c23187750ea200e40b88779107600640e08f11011500e6002800b000200bc003805b0eea1d4447f8feb00321bbc2c58897007201ec0f7806e80731abc32680790ccd00be00c86e1001600043a880050eea0d1c1d7802f07460edc00c800326060e9c14c8039045a401a01cc7750dc223944128074805f00bc1a389c30071010e1108a34805f))) (q (ReplayFast.packedGroup 4 0x541078011068e00843a48017003e3ae42644017800e1d241a6834f185a08bca6d86af00221d4c49340158022008c00380030dde1b6400b87710ea61b9ca1e89a5143e1abc9b48429030e08bc0e48447018a005200bc00700060eb403d86470eba005c01286e70eba1bbc1d686af01624b5c25d9421088a0fdc707810b05320e8c75d8230804b1b9c00386d90dde1d4c38f831505c20a6402140238022000c071811900161d4c003820f0db21de43ff802101c24c0a010c0070db21d4c00180e3041e1de441d93830225005e46d88d9119a3fac03f400f844a41da005c0110012000c3a98007041e002c00988c911fe236c48888bf001e038c04f8103019a01ec00b8229190d003e003820f0016003c00987531192244447f88bf0f5241ac46d88c1068e0d641d6815707c20ea406295352a2e1cec399824d009e10a403f89a5284204cc0fc807b04421abc6db86810d36043c20680fe80333ae434b401780160eb468880bc801f001c00187530056074c0ac884d175e00fa005c007001e002c009c6d9000d002e107800a801f074c088816d0db20122005c3ad00061d4447f88bf11922444008803102ae41dc0168006800b540c000c009002e00041d787810dca00845ee804b000a00a4028802f01320e3400980832486378a002c0170002) (q (ReplayFast.packedGroup 3 0x1934a6d81cd185a4bcc0ce848729e60a7401d813d0046020c6ab8d651aba0bfc4894023822a034a00cc2ab0036005c3b283ad1a22001496a8021058e0f1c1a39303003e44b40fa837f1ac20024152817f0c9a0062010d3030556006c1d68d11000a007c00e8009002e0f1c2018793023a170a00fc017260605040674017878e4b5411083970556006c98183ad1a220d1c00b8009044a058c7568173003e09640024017878e4b54155801b26060d1c00b93450012007e0b1876701560e140fa912c802f4b541529303075a34441a3810b1095005600592d5054a0eb4688834704b2193434b4005801600540778004802b) (ReplayFast.packedGroup 2 0x12000400880030ea6004c10788e511962324488800b000200141d58007005a003a005c00b0001000e0018000800b005c00a82ab00360eb468880052606007c89680f700323fd40be8009002e1d940b18225078e4b541a381f5070a44bc010800d058e075c00e82a3054a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40147 : (runProg 6 (evenMask 217) (s40147,get4 s40147 0) p40147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h64 h76 h84 h90 h93 h107 h108 h114 h117 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R Z4586 u127 127),Z758,Z758⟩,⟨Z1655,(R Z5439 u117 117),Z1655,Z1655⟩,⟨Z2411,Z6872,Z2411,Z2411⟩⟩,⟨⟨(R u12 Z159 12),Z3674,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z971,Z4954,Z971,Z971⟩,⟨Z1837,(R Z5670 u124 124),Z1837,Z1837⟩,⟨Z2635,Z7082,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z336 7),Z3874,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R (R Z5101 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1966,(R (R Z5864 u117 117) u124 124),Z1966,Z1966⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7273,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z599,(R Z4248 u124 124),Z599,Z599⟩,⟨Z1391,(R Z5273 u117 117),Z1391,Z1391⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6769 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3207 126),Z7636,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,Z4656,Z799,Z799⟩,⟨(R u65 Z1701 65),Z5466,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6895,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u29 29),Z5005,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u108 Z1858 108),Z5712,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2659,Z7123,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),Z3915,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1193,(R (R Z5153 u84 84) u117 117),Z1193,Z1193⟩,⟨(R u7 Z1993 7),Z6331,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7446 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4298 u90 90) u117 117),Z657,Z657⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5312 u124 124) u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6792,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3322,Z7732,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z4715 u117 117) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,(R (R Z5505 u117 117) u127 127),Z1751,Z1751⟩,⟨Z2500,Z6990,Z2500,Z2500⟩⟩,⟨⟨Z293,Z3786,Z293,Z293⟩,⟨(R Z1102 u30 30),(R Z5040 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1898,(R (R Z5749 u117 117) u127 127),Z1898,Z1898⟩,⟨Z2686,Z7158,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z431 65),(R Z4124 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2036 56),Z6724,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2955 121),Z7504,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z691,(R Z4362 u124 124),Z691,Z691⟩,⟨Z1572,(R Z5355 u90 90),Z1572,Z1572⟩,⟨(R u108 Z2279 108),Z6816,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,(R Z7768 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R (R Z4920 u84 84) u127 127),Z922,Z922⟩,⟨(R u107 Z1796 107),(R Z5637 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u114 Z2599 114),Z7045,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1124,(R (R Z5076 u84 84) u90 90),Z1124,Z1124⟩,⟨(R Z1945 u46 46),(R (R Z5788 u124 124) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7200,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4161 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1363 u28 28),(R Z5221 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2077 u120 120),Z6745,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3033 57),Z7583,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4494,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1635,(R (R Z5381 u90 90) u127 127),Z1635,Z1635⟩,⟨(R Z2346 u125 125),(R Z6846 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u12 Z770 12),Z4624,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1659,Z5446,Z1659,Z1659⟩,⟨Z2425,Z6883,Z2425,Z2425⟩⟩,⟨⟨(R Z189 u76 76),Z3690,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z977,Z4959,Z977,Z977⟩,⟨(R u108 Z1846 108),(R Z5685 u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2644,Z7088,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z340 7),Z3878,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5127 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1972,Z5957,Z1972,Z1972⟩,⟨(R (R Z2876 u120 120) u127 127),Z7286,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4266 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5287,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2136,Z6776,Z2136,Z2136⟩,⟨Z3231,Z7660,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z806 u76 76),(R Z4666 u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1712,(R Z5472 u127 127),Z1712,Z1712⟩,⟨(R u108 Z2481 108),Z6900,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z267,Z3750,Z267,Z267⟩,⟨(R Z1072 u117 117),(R Z5011 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 Z1862 108),Z5725,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2663,(R Z7134 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z387,(R Z4049 u84 84),Z387,Z387⟩,⟨(R u56 Z1200 56),(R Z5167 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2007 71),Z6681,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),Z7461,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4307 u90 90) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5319 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6798,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3327,(R Z7743 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3611,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R Z4730 u124 124) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5603,Z1756,Z1756⟩,⟨(R u57 Z2524 57),(R Z6996 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z297,Z3795,Z297,Z297⟩,⟨Z1108,(R (R Z5052 u117 117) u124 124),Z1108,Z1108⟩,⟨Z1919,(R Z5764 u117 117),Z1919,Z1919⟩,⟨Z2722,Z7172,Z2722,Z2722⟩⟩,⟨⟨Z446,(R (R Z4128 u84 84) u90 90),Z446,Z446⟩,⟨(R u121 Z1276 121),(R Z5198 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2044 56),Z6731,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2962 121),Z7515,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z696,(R Z4367 u127 127),Z696,Z696⟩,⟨(R u93 Z1581 93),(R (R Z5362 u90 90) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2313,Z6822,Z2313,Z2313⟩,⟨Z3378,Z7801,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,Z4927,Z938,Z938⟩,⟨(R u107 Z1808 107),(R (R Z5648 u117 117) u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7051,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z3837,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1128,(R (R Z5081 u84 84) u90 90),Z1128,Z1128⟩,⟨Z1951,(R Z5822 u127 127),Z1951,Z1951⟩,⟨(R u126 Z2818 126),Z7220,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4175 u84 84) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1372,Z5250,Z1372,Z1372⟩,⟨(R Z2081 u120 120),Z6749,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7590 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4514,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,(R (R Z5395 u90 90) u124 124),Z1640,Z1640⟩,⟨(R u126 Z2382 126),Z6856,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,(R Z4641 u124 124),Z774,Z774⟩,⟨(R u1 Z1674 1),(R Z5453 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2429,Z6887,Z2429,Z2429⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3707,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z986,Z4983,Z986,Z986⟩,⟨Z1850,(R Z5698 u117 117),Z1850,Z1850⟩,⟨Z2648,Z7100,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z344 7),Z3882,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R Z5137 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1976,Z5977,Z1976,Z1976⟩,⟨(R u56 Z2884 56),Z7370,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4276 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z5293,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2161 u46 46),(R Z6783 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7688 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z4695 u117 117),Z811,Z811⟩,⟨Z1734,(R Z5486 u124 124),Z1734,Z1734⟩,⟨Z2489,Z6938,Z2489,Z2489⟩⟩,⟨⟨Z271,Z3756,Z271,Z271⟩,⟨Z1082,(R Z5019 u124 124),Z1082,Z1082⟩,⟨Z1871,(R Z5731 u127 127),Z1871,Z1871⟩,⟨(R u56 Z2671 56),Z7145,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4074,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,(R (R Z5174 u84 84) u117 117),Z1210,Z1210⟩,⟨(R u71 Z2016 71),Z6715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z7472,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z681,Z4318,Z681,Z681⟩,⟨(R u126 Z1541 126),(R (R Z5325 u90 90) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6806,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3337,(R Z7752 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z875,(R Z4906 u84 84),Z875,Z875⟩,⟨Z1765,(R Z5613 u117 117),Z1765,Z1765⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7011,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3806,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1113,(R Z5058 u84 84),Z1113,Z1113⟩,⟨(R Z1923 u117 117),(R Z5770 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2741,Z7189,Z2741,Z2741⟩⟩,⟨⟨(R u12 Z454 12),(R Z4138 u84 84),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5207 u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2052,Z6735,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7530 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z702,(R Z4455 u117 117),Z702,Z702⟩,⟨(R Z1604 u127 127),(R (R Z5369 u90 90) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2320 u46 46),Z6834,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,Z7825,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z4935 u124 124),Z943,Z943⟩,⟨Z1821,Z5655,Z1821,Z1821⟩,⟨Z2613,Z7069,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z3860,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,(R (R Z5834 u117 117) u127 127),Z1956,Z1956⟩,⟨(R u56 Z2830 56),Z7243,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4187 u84 84) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1376,Z5258,Z1376,Z1376⟩,⟨(R u57 Z2091 57),Z6753,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4539 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1644,(R (R Z5401 u90 90) u124 124),Z1644,Z1644⟩,⟨(R u126 Z2390 126),Z6861,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R Z4646 u127 127),Z787,Z787⟩,⟨(R u65 Z1694 65),(R Z5460 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),(R Z6891 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3713,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z4991,Z1023,Z1023⟩,⟨Z1854,(R (R Z5704 u117 117) u127 127),Z1854,Z1854⟩,⟨Z2655,Z7107,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),Z3886,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1184,(R (R Z5144 u84 84) u117 117),Z1184,Z1184⟩,⟨(R u7 Z1986 7),Z6031,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2894 56),(R Z7413 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z647,(R Z4287 u90 90),Z647,Z647⟩,⟨(R u93 Z1484 93),(R Z5305 u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2173 108),Z6787,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3318,(R Z7696 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4704 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R Z5493 u127 127),Z1743,Z1743⟩,⟨Z2495,Z6965,Z2495,Z2495⟩⟩,⟨⟨Z289,Z3760,Z289,Z289⟩,⟨Z1095,(R Z5034 u124 124),Z1095,Z1095⟩,⟨Z1879,(R Z5743 u117 117),Z1879,Z1879⟩,⟨Z2675,Z7152,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z424 65),Z4094,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5185 u84 84) u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z6719,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z7494,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z686,Z4338,Z686,Z686⟩,⟨Z1560,(R (R Z5348 u90 90) u117 117),Z1560,Z1560⟩,⟨(R u107 Z2241 107),Z6811,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3352,(R Z7760 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z909 114),(R Z4913 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1788,(R Z5630 u124 124),Z1788,Z1788⟩,⟨(R u114 Z2590 114),Z7039,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u7 Z315 7),Z3826,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,(R Z5066 u84 84),Z1118,Z1118⟩,⟨Z1928,(R Z5781 u124 124),Z1928,Z1928⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7194,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z460,(R Z4144 u84 84),Z460,Z460⟩,⟨Z1341,Z5214,Z1341,Z1341⟩,⟨Z2067,Z6740,Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z7566,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4470,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5375 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2336,(R Z6840 u28 28),Z2336,Z2336⟩,⟨Z3422,Z7848,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨(R Z966 u84 84),(R Z4947 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1828,(R Z5662 u127 127),Z1828,Z1828⟩,⟨Z2626,Z7075,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z332 71),Z3864,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5095 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1961,(R Z5846 u127 127),Z1961,Z1961⟩,⟨Z2836,(R Z7256 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u12 Z551 12),Z4225,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1386,(R Z5266 u124 124),Z1386,Z1386⟩,⟨(R u121 Z2115 121),Z6758,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7613,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4570,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1651,(R (R Z5411 u90 90) u127 127),Z1651,Z1651⟩,⟨Z2396,Z6866,Z2396,Z2396⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z762,(R Z4587 u127 127),Z762,Z762⟩,⟨Z1656,(R Z5441 u124 124),Z1656,Z1656⟩,⟨Z2415,Z6875,Z2415,Z2415⟩⟩,⟨⟨(R u12 Z161 12),Z3675,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z973,Z4955,Z973,Z973⟩,⟨(R Z1843 u44 44),(R Z5671 u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2640,Z7083,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5119 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1968,(R (R Z5865 u117 117) u127 127),Z1968,Z1968⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7275,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4251 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1392,(R Z5275 u124 124),Z1392,Z1392⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6772,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3208 126),Z7641,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z800,(R Z4658 u117 117),Z800,Z800⟩,⟨(R u65 Z1703 65),Z5468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6896,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3738,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1051 93),Z5007,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u108 Z1859 108),(R Z5713 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2660,(R Z7130 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z369 71),Z3927,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1195 56),(R (R Z5155 u84 84) u124 124),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1995 7),(R Z6549 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7448 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4299 u90 90) u117 117),Z663,Z663⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5315 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6793,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3323,(R Z7739 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z4716 u117 117) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1752 114),(R (R Z5508 u124 124) u127 127),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2504,(R Z6993 u28 28),Z2504,Z2504⟩⟩,⟨⟨Z294,Z3787,Z294,Z294⟩,⟨Z1103,(R Z5041 u127 127),Z1103,Z1103⟩,⟨Z1899,(R (R Z5752 u124 124) u127 127),Z1899,Z1899⟩,⟨(R Z2690 u50 50),Z7164,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z436,(R (R Z4125 u84 84) u90 90),Z436,Z436⟩,⟨(R u57 Z1244 57),(R Z5193 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u56 Z2038 56),Z6725,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2956 121),Z7505,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z692,(R Z4363 u124 124),Z692,Z692⟩,⟨(R Z1574 u29 29),(R Z5356 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6817,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3373,Z7769,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R Z4921 u90 90),Z926,Z926⟩,⟨Z1797,(R Z5643 u117 117),Z1797,Z1797⟩,⟨(R u114 Z2602 114),Z7046,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z320 71),Z3831,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1125,(R (R Z5077 u84 84) u90 90),Z1125,Z1125⟩,⟨(R Z1948 u46 46),Z5818,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2792 62),Z7208,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4162 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1368,Z5239,Z1368,Z1368⟩,⟨Z2078,Z6746,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7586,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4506 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5390 u90 90),Z1637,Z1637⟩,⟨(R Z2347 u125 125),(R Z6847 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u12 Z771 12),Z4632,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u1 Z1663 1),Z5447,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2426 u43 43),Z6884,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R Z190 u84 84),Z3691,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z980,Z4961,Z980,Z980⟩,⟨Z1847,(R Z5686 u127 127),Z1847,Z1847⟩,⟨Z2645,Z7090,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z341 7),Z3879,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5133 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1973,Z5959,Z1973,Z1973⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7322 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z629,(R Z4270 u90 90),Z629,Z629⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5288 u117 117),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2145,Z6779,Z2145,Z2145⟩,⟨(R Z3232 u64 64),Z7668,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z807 u76 76),(R Z4667 u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1717,Z5481,Z1717,Z1717⟩,⟨(R u108 Z2485 108),Z6902,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z268,Z3752,Z268,Z268⟩,⟨Z1076,Z5013,Z1076,Z1076⟩,⟨Z1863,Z5727,Z1863,Z1863⟩,⟨Z2664,(R Z7135 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z389 1),(R Z4052 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1201 56),(R (R Z5168 u84 84) u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u71 Z2010 71),Z6711,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2936 57),Z7463,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4308 u90 90) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5320 u90 90),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6801,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3328,(R Z7746 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R (R Z4731 u124 124) u127 127),Z859,Z859⟩,⟨(R u114 Z1757 114),(R Z5604 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u57 Z2525 57),(R Z6999 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z298,Z3801,Z298,Z298⟩,⟨Z1109,(R (R Z5053 u117 117) u127 127),Z1109,Z1109⟩,⟨(R Z1920 u117 117),(R Z5766 u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2731,Z7173,Z2731,Z2731⟩⟩,⟨⟨Z450,(R Z4129 u84 84),Z450,Z450⟩,⟨(R u121 Z1277 121),(R Z5200 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2047 56),Z6732,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2963 121),Z7520,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z699,Z4422,Z699,Z699⟩,⟨(R u93 Z1582 93),(R Z5363 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2316 u46 46),(R Z6829 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,Z7810,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,Z4929,Z940,Z940⟩,⟨Z1814,(R (R Z5649 u117 117) u127 127),Z1814,Z1814⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7058 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R (R Z5083 u84 84) u90 90),Z1129,Z1129⟩,⟨Z1953,(R Z5830 u124 124),Z1953,Z1953⟩,⟨Z2825,Z7222,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4176 u84 84) u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1373,Z5251,Z1373,Z1373⟩,⟨(R Z2082 u120 120),Z6750,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7591 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4524,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,(R (R Z5396 u90 90) u127 127),Z1641,Z1641⟩,⟨(R u126 Z2384 126),Z6857,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u12 Z777 12),(R Z4642 u124 124),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u1 Z1675 1),Z5454,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2431,Z6888,Z2431,Z2431⟩⟩,⟨⟨Z194,Z3708,Z194,Z194⟩,⟨Z989,(R Z4987 u117 117),Z989,Z989⟩,⟨Z1851,(R Z5700 u124 124),Z1851,Z1851⟩,⟨Z2649,Z7102,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z361 71),Z3883,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5138 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,Z6001,Z1977,Z1977⟩,⟨(R u56 Z2885 56),Z7398,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4282 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1475 93),(R Z5294 u117 117),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6784,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3306 126),(R Z7692 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4696 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u50 50),(R Z5487 u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2490,Z6952,Z2490,Z2490⟩⟩,⟨⟨Z286,Z3757,Z286,Z286⟩,⟨Z1088,(R Z5020 u127 127),Z1088,Z1088⟩,⟨Z1873,(R Z5734 u117 117),Z1873,Z1873⟩,⟨(R u56 Z2672 56),Z7146,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4076,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R (R Z5176 u84 84) u124 124),Z1222,Z1222⟩,⟨(R u71 Z2018 71),Z6716,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z7473,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z682,Z4322,Z682,Z682⟩,⟨(R u126 Z1542 126),(R (R Z5326 u90 90) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2226 107),Z6807,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3339,(R Z7753 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z885,(R Z4909 u84 84),Z885,Z885⟩,⟨Z1768,(R Z5615 u124 124),Z1768,Z1768⟩,⟨(R u121 Z2547 121),Z7017,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3808,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z5061 u84 84),Z1114,Z1114⟩,⟨Z1924,(R Z5772 u124 124),Z1924,Z1924⟩,⟨Z2743,Z7191,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z456 12),(R Z4140 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5210,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2057,Z6737,Z2057,Z2057⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7539,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z703,(R Z4462 u124 124),Z703,Z703⟩,⟨Z1606,(R (R Z5371 u90 90) u124 124),Z1606,Z1606⟩,⟨Z2321,Z6837,Z2321,Z2321⟩,⟨Z3386,Z7826,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,(R Z4937 u90 90),Z954,Z954⟩,⟨Z1822,Z5656,Z1822,Z1822⟩,⟨Z2619,Z7071,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5090 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R (R Z5837 u124 124) u127 127),Z1957,Z1957⟩,⟨(R u56 Z2832 56),(R Z7250 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z540 u76 76),Z4201,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1379,Z5260,Z1379,Z1379⟩,⟨(R u57 Z2093 57),(R Z6754 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4540 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1646,(R (R Z5402 u90 90) u127 127),Z1646,Z1646⟩,⟨(R u126 Z2391 126),Z6862,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R Z4647 u127 127),Z788,Z788⟩,⟨(R u65 Z1695 65),(R Z5462 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6892,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3715,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u29 29),Z4992,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 Z1855 108),(R (R Z5707 u124 124) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2656,(R Z7108 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z365 71),Z3899,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1186 56),(R (R Z5146 u84 84) u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u7 Z1987 7),Z6081,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2897 56),(R Z7434 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z652,(R Z4288 u90 90),Z652,Z652⟩,⟨(R u93 Z1485 93),(R Z5306 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2175 108),Z6788,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3319,Z7705,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨(R u65 Z843 65),(R Z4707 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1744 114),(R Z5501 u124 124),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u108 Z2497 108),Z6975,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z290,Z3762,Z290,Z290⟩,⟨(R Z1098 u30 30),(R Z5035 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1893,(R Z5745 u124 124),Z1893,Z1893⟩,⟨(R u56 Z2683 56),Z7153,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4107 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5186 u84 84) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6720,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z7496,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z687,Z4342,Z687,Z687⟩,⟨Z1562,(R (R Z5350 u90 90) u124 124),Z1562,Z1562⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6812,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3353,(R Z7761 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4914 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1789 u43 43),(R Z5631 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u114 Z2592 114),Z7040,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u7 Z316 7),Z3827,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,(R (R Z5069 u84 84) u117 117),Z1119,Z1119⟩,⟨Z1930,(R Z5782 u127 127),Z1930,Z1930⟩,⟨(R u62 Z2780 62),Z7195,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z473,(R Z4148 u84 84),Z473,Z473⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨Z2069,Z6741,Z2069,Z2069⟩,⟨(R u57 Z3022 57),(R Z7568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4472,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5377 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2342 u125 125),(R Z6841 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3424⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3670,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z967 u84 84),(R (R Z4948 u90 90) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1830,Z5664,Z1830,Z1830⟩,⟨Z2629,Z7077,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z333 71),Z3866,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5097 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1962,(R (R Z5848 u117 117) u124 124),Z1962,Z1962⟩,⟨Z2838,Z7258,Z2838,Z2838⟩⟩,⟨⟨(R u12 Z557 12),Z4226,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1388,(R Z5267 u127 127),Z1388,Z1388⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),Z7616,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4575 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1652,(R (R (R Z5413 u90 90) u117 117) u124 124),Z1652,Z1652⟩,⟨Z2401,Z6867,Z2401,Z2401⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u12 Z765 12),(R Z4588 u127 127),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1657,Z5443,Z1657,Z1657⟩,⟨Z2417,Z6876,Z2417,Z2417⟩⟩,⟨⟨Z164,Z3677,Z164,Z164⟩,⟨Z974,Z4956,Z974,Z974⟩,⟨(R Z1844 u44 44),Z5680,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2642,Z7084,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z338 7),Z3876,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1969,(R (R Z5868 u124 124) u127 127),Z1969,Z1969⟩,⟨(R (R Z2874 u117 117) u120 120),Z7276,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z621,(R Z4254 u90 90),Z621,Z621⟩,⟨Z1393,(R Z5276 u127 127),Z1393,Z1393⟩,⟨(R u121 Z2126 121),Z6773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R Z7650 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3531,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z804,(R Z4659 u117 117),Z804,Z804⟩,⟨(R u65 Z1704 65),(R Z5469 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6898,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨(R u93 Z1054 93),(R Z5008 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1860,(R Z5715 u124 124),Z1860,Z1860⟩,⟨Z2661,(R Z7131 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z370 71),Z3931,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1197 56),(R (R Z5156 u84 84) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1996 7),(R Z6551 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7451 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4300 u90 90) u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5316 u90 90),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6795,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3324,(R Z7741 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3609,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R Z4719 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u114 Z1754 114),(R Z5594 u117 117),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2507,(R Z6994 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z295,Z3789,Z295,Z295⟩,⟨Z1105,(R Z5047 u117 117),Z1105,Z1105⟩,⟨Z1902,Z5761,Z1902,Z1902⟩,⟨(R u114 Z2695 114),Z7165,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z440,(R (R Z4126 u84 84) u90 90),Z440,Z440⟩,⟨(R u57 Z1245 57),(R Z5196 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2041,Z6726,Z2041,Z2041⟩,⟨(R u121 Z2957 121),Z7510,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z693,(R Z4364 u124 124),Z693,Z693⟩,⟨Z1578,(R (R Z5359 u90 90) u117 117),Z1578,Z1578⟩,⟨Z2295,(R Z6819 u28 28),Z2295,Z2295⟩,⟨Z3375,Z7790,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,⟨Z932,Z4922,Z932,Z932⟩,⟨(R u107 Z1799 107),(R Z5645 u124 124),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u114 Z2605 114),Z7048,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1126,(R (R Z5078 u84 84) u90 90),Z1126,Z1126⟩,⟨(R Z1949 u46 46),(R Z5819 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7210,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4170 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1369,(R Z5243 u117 117),Z1369,Z1369⟩,⟨(R Z2079 u120 120),Z6747,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3059 121),(R Z7588 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4508 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,(R Z5392 u90 90),Z1638,Z1638⟩,⟨(R u126 Z2377 126),Z6849,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z772,(R Z4634 u117 117),Z772,Z772⟩,⟨(R u1 Z1666 1),(R Z5450 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u43 43),Z6885,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3692,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z982,(R Z4962 u117 117),Z982,Z982⟩,⟨Z1848,(R Z5691 u124 124),Z1848,Z1848⟩,⟨Z2646,Z7096,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z342 7),Z3880,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1974,Z5961,Z1974,Z1974⟩,⟨(R u56 Z2881 56),(R Z7357 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4272 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5290 u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6780,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z3233 u64 64),Z7679,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z809 u76 76),(R Z4670 u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1723,Z5483,Z1723,Z1723⟩,⟨(R u108 Z2486 108),Z6910,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨Z269,Z3753,Z269,Z269⟩,⟨Z1077,Z5016,Z1077,Z1077⟩,⟨(R u108 Z1864 108),(R Z5728 u117 117),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2665,(R Z7136 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),(R Z4058 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1202 56),(R (R Z5170 u84 84) u124 124),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2012 71),Z6713,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2938 57),Z7467,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z679,(R (R Z4310 u90 90) u127 127),Z679,Z679⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5322 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6804,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3333,(R Z7747 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R (R Z4732 u124 124) u127 127),Z864,Z864⟩,⟨(R u114 Z1758 114),(R Z5606 u124 124),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7000 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3803,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1110,(R (R Z5056 u124 124) u127 127),Z1110,Z1110⟩,⟨(R Z1921 u117 117),(R Z5767 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2735,Z7181,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z452 12),(R Z4130 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5204 u90 90) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u56 Z2049 56),Z6733,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7521,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z700,Z4437,Z700,Z700⟩,⟨(R u93 Z1590 93),(R Z5365 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2318 u46 46),Z6831,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,Z7818,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3654,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,Z4930,Z941,Z941⟩,⟨Z1818,(R (R Z5652 u124 124) u127 127),Z1818,Z1818⟩,⟨(R (R u114 Z2611 114) u122 122),Z7061,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,(R Z5831 u127 127),Z1954,Z1954⟩,⟨(R u56 Z2826 56),Z7224,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4182 u84 84) u124 124),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1374,(R Z5254 u117 117),Z1374,Z1374⟩,⟨Z2083,Z6751,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7592 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4526,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1642,(R Z5398 u90 90),Z1642,Z1642⟩,⟨(R u126 Z2386 126),Z6858,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,(R Z4643 u124 124),Z778,Z778⟩,⟨(R u65 Z1689 65),Z5456,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),Z6889,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3710,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z994 u28 28),(R Z4989 u124 124),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u108 Z1852 108),(R Z5701 u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2651,Z7104,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z3884,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5140 u84 84),Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z6005,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2888 56),Z7400,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4284 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1476 93),(R Z5296 u124 124),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u108 Z2164 108),Z6785,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7694 u28 28),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z4702 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1737 u50 50),(R Z5490 u117 117),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u108 Z2491 108),Z6957,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z287,Z3758,Z287,Z287⟩,⟨Z1089,Z5031,Z1089,Z1089⟩,⟨Z1874,(R Z5736 u124 124),Z1874,Z1874⟩,⟨(R u56 Z2673 56),Z7147,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4082,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R (R Z5177 u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2019 71),Z6717,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),Z7490,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z683,Z4324,Z683,Z683⟩,⟨(R u126 Z1546 126),(R Z5344 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2230 107),(R Z6808 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3341,(R Z7754 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u50 50),(R Z4910 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1771,(R Z5616 u127 127),Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z7036,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3809,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1115,(R Z5062 u84 84),Z1115,Z1115⟩,⟨Z1925,(R Z5773 u127 127),Z1925,Z1925⟩,⟨Z2744,(R Z7192 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z457,(R Z4142 u84 84),Z457,Z457⟩,⟨(R Z1312 u28 28),Z5211,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2058,(R Z6738 u28 28),Z2058,Z2058⟩,⟨Z3018,Z7541,Z3018,Z3018⟩⟩,⟨⟨Z704,(R Z4466 u127 127),Z704,Z704⟩,⟨Z1614,(R (R Z5372 u90 90) u127 127),Z1614,Z1614⟩,⟨Z2328,Z6838,Z2328,Z2328⟩,⟨Z3388,Z7834,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z4940 u90 90),Z958,Z958⟩,⟨Z1824,(R Z5659 u117 117),Z1824,Z1824⟩,⟨Z2620,(R Z7072 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z330 71),Z3862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5091 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,(R Z5843 u117 117),Z1959,Z1959⟩,⟨(R u56 Z2833 56),(R Z7252 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u12 Z547 12),Z4206,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1381,Z5261,Z1381,Z1381⟩,⟨(R u57 Z2102 57),Z6756,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7605,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4546 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,(R (R Z5408 u90 90) u117 117),Z1649,Z1649⟩,⟨(R u126 Z2393 126),Z6863,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z794,(R Z4648 u127 127),Z794,Z794⟩,⟨(R u65 Z1698 65),(R Z5463 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z6893,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z4998 u117 117),Z1046,Z1046⟩,⟨Z1856,Z5709,Z1856,Z1856⟩,⟨Z2657,(R Z7118 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),(R Z3903 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1189 56),(R (R Z5147 u84 84) u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u7 Z1990 7),Z6083,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7436,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z653,(R Z4294 u90 90),Z653,Z653⟩,⟨(R u93 Z1487 93),(R (R Z5308 u117 117) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2177 108),Z6790,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3320,Z7707,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4708 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1746 114),(R Z5502 u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u108 Z2498 108),Z6980,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z291,Z3763,Z291,Z291⟩,⟨(R Z1100 u30 30),Z5037,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1894,(R Z5746 u127 127),Z1894,Z1894⟩,⟨(R u56 Z2684 56),Z7155,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4114 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5188 u84 84) u117 117) u124 124),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2024,(R Z6721 u28 28),Z2024,Z2024⟩,⟨(R u57 Z2947 57),Z7499,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,(R Z4355 u117 117),Z689,Z689⟩,⟨Z1563,(R Z5352 u90 90),Z1563,Z1563⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6813,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3355,(R Z7762 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R (R Z4917 u84 84) u117 117),Z917,Z917⟩,⟨(R Z1790 u43 43),(R Z5634 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u114 Z2596 114),Z7042,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z317 7),Z3828,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R (R Z5071 u84 84) u124 124),Z1121,Z1121⟩,⟨Z1931,(R (R Z5784 u117 117) u124 124),Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z7197,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z484,(R Z4150 u84 84),Z484,Z484⟩,⟨Z1358,(R Z5218 u117 117),Z1358,Z1358⟩,⟨Z2071,Z6742,Z2071,Z2071⟩,⟨(R u57 Z3029 57),(R Z7578 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4474,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1633,(R (R Z5378 u90 90) u117 117),Z1633,Z1633⟩,⟨(R Z2344 u125 125),(R Z6842 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3425⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3671,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z968 u84 84),(R (R Z4950 u90 90) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1831,Z5665,Z1831,Z1831⟩,⟨Z2632,Z7079,Z2632,Z2632⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R u7 Z1148 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,(R (R Z5849 u117 117) u127 127),Z1963,Z1963⟩,⟨Z2839,Z7265,Z2839,Z2839⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4239 u117 117),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1389,Z5269,Z1389,Z1389⟩,⟨(R u121 Z2119 121),Z6761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),Z7626,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4576 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1653,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1653,Z1653⟩,⟨Z2404,Z6868,Z2404,Z2404⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z768,Z4622,Z768,Z768⟩,⟨Z1658,Z5444,Z1658,Z1658⟩,⟨(R Z2423 u43 43),Z6877,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3689,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z976,Z4958,Z976,Z976⟩,⟨Z1845,(R Z5683 u117 117),Z1845,Z1845⟩,⟨Z2643,(R Z7085 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z339 7),Z3877,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5125 u84 84) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1971,(R (R (R Z5871 u117 117) u124 124) u127 127),Z1971,Z1971⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7285,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4262 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5285,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z7651 u28 28),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3533,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z805 u76 76),(R Z4665 u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1706,(R Z5471 u124 124),Z1706,Z1706⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6899,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z263,Z3741,Z263,Z263⟩,⟨(R u93 Z1060 93),(R Z5010 u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u108 Z1861 108),(R Z5716 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2662,(R Z7132 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z386,Z3947,Z386,Z386⟩,⟨(R u56 Z1198 56),(R Z5165 u84 84),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u7 Z1997 7),(R Z6563 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2933 57),(R Z7452 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4306 u90 90) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5317 u90 90),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6796 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3326,(R Z7742 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3610,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R Z4729 u124 124) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1755 114),(R Z5596 u124 124),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u57 Z2518 57),(R Z6995 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z296,Z3794,Z296,Z296⟩,⟨Z1106,(R Z5049 u124 124),Z1106,Z1106⟩,⟨Z1908,Z5763,Z1908,Z1908⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z7170,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4127 u84 84) u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5197 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u56 Z2042 56),Z6729,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2961 121),(R Z7512 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z695,(R Z4366 u127 127),Z695,Z695⟩,⟨(R u93 Z1580 93),(R (R Z5361 u90 90) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2310,Z6821,Z2310,Z2310⟩,⟨Z3376,Z7798,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z935,Z4926,Z935,Z935⟩,⟨(R u107 Z1805 107),(R Z5646 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7050,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3835,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1127,(R (R Z5080 u84 84) u90 90),Z1127,Z1127⟩,⟨(R Z1950 u46 46),(R Z5821 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7217 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4172 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1370,(R Z5245 u124 124),Z1370,Z1370⟩,⟨(R Z2080 u120 120),Z6748,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4510 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1639,(R (R Z5393 u90 90) u117 117),Z1639,Z1639⟩,⟨(R u126 Z2380 126),Z6851,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z773,(R Z4635 u117 117),Z773,Z773⟩,⟨(R u1 Z1672 1),(R Z5452 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2428 107),Z6886,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3696,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z983,(R Z4964 u124 124),Z983,Z983⟩,⟨(R u108 Z1849 108),(R Z5692 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2647,(R Z7097 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z343 7),Z3881,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R (R Z5136 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1975,Z5963,Z1975,Z1975⟩,⟨(R u56 Z2882 56),(R Z7360 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z632,(R Z4274 u90 90),Z632,Z632⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5291 u127 127),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6782,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3234 u64 64),Z7687,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z810 u76 76),(R Z4672 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1730,(R Z5484 u117 117),Z1730,Z1730⟩,⟨(R u108 Z2487 108),Z6912,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z270,Z3754,Z270,Z270⟩,⟨Z1079,(R Z5017 u117 117),Z1079,Z1079⟩,⟨Z1867,(R Z5730 u124 124),Z1867,Z1867⟩,⟨Z2666,Z7138,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),(R Z4060 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,(R (R Z5171 u84 84) u127 127),Z1203,Z1203⟩,⟨(R u71 Z2013 71),Z6714,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z7469,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z680,(R (R Z4311 u90 90) u127 127),Z680,Z680⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5323 u90 90) u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6805,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3335,(R Z7749 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z869,(R (R Z4905 u84 84) u90 90),Z869,Z869⟩,⟨Z1760,(R Z5607 u127 127),Z1760,Z1760⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7009,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3805,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,(R (R Z5057 u84 84) u90 90),Z1112,Z1112⟩,⟨(R Z1922 u117 117),Z5769,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2740,Z7188,Z2740,Z2740⟩⟩,⟨⟨(R u12 Z453 12),(R Z4131 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5206 u90 90) u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u56 Z2050 56),Z6734,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z701,Z4450,Z701,Z701⟩,⟨(R u93 Z1591 93),(R Z5366 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2319 u46 46),Z6832,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,Z7820,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3656,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,(R Z4933 u117 117),Z942,Z942⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R (R u114 Z2612 114) u122 122),Z7068,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z3859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1955,(R (R Z5833 u117 117) u124 124),Z1955,Z1955⟩,⟨(R u56 Z2827 56),Z7241,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4184 u84 84) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1375,(R Z5256 u124 124),Z1375,Z1375⟩,⟨(R u57 Z2089 57),Z6752,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7594 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4536,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,(R (R Z5399 u90 90) u117 117),Z1643,Z1643⟩,⟨(R u126 Z2388 126),Z6860,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z782,(R Z4644 u124 124),Z782,Z782⟩,⟨(R u65 Z1692 65),Z5457,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),Z6890,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3712,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z996 u28 28),(R Z4990 u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u108 Z1853 108),(R (R Z5703 u117 117) u124 124),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2652,Z7105,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1183,(R Z5141 u84 84),Z1183,Z1183⟩,⟨(R u7 Z1984 7),Z6029,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2890 56),Z7412,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4285 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1481 93),(R Z5297 u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u108 Z2166 108),Z6786,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3317,(R Z7695 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4703 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1741 114),(R Z5492 u124 124),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u108 Z2493 108),(R Z6961 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z288,Z3759,Z288,Z288⟩,⟨Z1092,(R Z5032 u117 117),Z1092,Z1092⟩,⟨Z1876,(R Z5737 u127 127),Z1876,Z1876⟩,⟨Z2674,Z7150,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z422 65),Z4084,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5183 u84 84) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z6718,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),(R Z7491 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z685,Z4330,Z685,Z685⟩,⟨Z1553,(R Z5345 u90 90),Z1553,Z1553⟩,⟨(R u107 Z2233 107),Z6810,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,(R Z7757 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 Z897 114),(R Z4911 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1787 u43 43),(R Z5628 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u114 Z2589 114),Z7038,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u7 Z314 7),Z3823,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,(R Z5065 u84 84),Z1116,Z1116⟩,⟨Z1927,(R Z5779 u117 117),Z1927,Z1927⟩,⟨Z2772,Z7193,Z2772,Z2772⟩⟩,⟨⟨Z459,(R Z4143 u84 84),Z459,Z459⟩,⟨(R (R Z1314 u28 28) u30 30),Z5212,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2061,Z6739,Z2061,Z2061⟩,⟨(R u57 Z3019 57),Z7547,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z705,(R Z4467 u127 127),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5374 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2334,(R Z6839 u28 28),Z2334,Z2334⟩,⟨Z3390,Z7847,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3666,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),(R Z4944 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,(R Z5661 u124 124),Z1825,Z1825⟩,⟨Z2623,Z7074,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z331 71),Z3863,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5092 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,(R Z5845 u124 124),Z1960,Z1960⟩,⟨(R u56 Z2834 56),(R Z7255 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u12 Z548 12),Z4210,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1384,(R Z5264 u117 117),Z1384,Z1384⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6757,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3181 62),Z7607,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4558,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1650,(R (R Z5410 u90 90) u124 124),Z1650,Z1650⟩,⟨(R u126 Z2394 126),Z6864,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,Z4654,Z798,Z798⟩,⟨(R u65 Z1700 65),Z5465,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6894,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u29 29),(R Z5000 u124 124),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1857,Z5710,Z1857,Z1857⟩,⟨Z2658,Z7121,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),(R Z3911 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1191 56),(R Z5150 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1992 7),Z6151,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7445 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4297 u90 90) u117 117),Z654,Z654⟩,⟨(R u93 Z1490 93),(R (R Z5309 u117 117) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2187 u122 122),Z6791,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3321,Z7713,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z4713 u117 117) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 Z1750 114),(R (R Z5504 u117 117) u124 124),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u108 Z2499 108),Z6985,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z292,Z3784,Z292,Z292⟩,⟨(R Z1101 u30 30),(R Z5038 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1897,(R (R Z5748 u117 117) u124 124),Z1897,Z1897⟩,⟨(R u56 Z2685 56),Z7156,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4119 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1235,Z1235⟩,⟨Z2030,Z6723,Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z7500,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z690,(R Z4361 u124 124),Z690,Z690⟩,⟨Z1571,(R Z5353 u90 90),Z1571,Z1571⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6815,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3359,(R Z7766 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z919,(R (R Z4919 u84 84) u124 124),Z919,Z919⟩,⟨(R Z1791 u43 43),(R Z5636 u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u114 Z2598 114),(R Z7043 u28 28),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z318 71),Z3829,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1123,(R (R Z5073 u84 84) u90 90),Z1123,Z1123⟩,⟨Z1937,(R (R Z5785 u117 117) u127 127),Z1937,Z1937⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7199,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4160 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1361,(R Z5220 u124 124),Z1361,Z1361⟩,⟨Z2074,Z6743,Z2074,Z2074⟩,⟨(R u57 Z3031 57),Z7581,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4486,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1634,(R (R Z5380 u90 90) u124 124),Z1634,Z1634⟩,⟨(R Z2345 u125 125),(R Z6843 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3427⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3672,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z969,(R (R Z4951 u90 90) u127 127),Z969,Z969⟩,⟨Z1834,(R Z5668 u117 117),Z1834,Z1834⟩,⟨Z2634,Z7080,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z335 7),Z3873,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R (R Z5100 u84 84) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1965,(R (R Z5852 u124 124) u127 127),Z1965,Z1965⟩,⟨Z2840,Z7267,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4240 u117 117),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1390,Z5270,Z1390,Z1390⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6762,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),Z7632,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4582 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,(R (R (R Z5417 u90 90) u124 124) u127 127),Z1654,Z1654⟩,⟨Z2409,Z6869,Z2409,Z2409⟩,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40147 ok40147)
