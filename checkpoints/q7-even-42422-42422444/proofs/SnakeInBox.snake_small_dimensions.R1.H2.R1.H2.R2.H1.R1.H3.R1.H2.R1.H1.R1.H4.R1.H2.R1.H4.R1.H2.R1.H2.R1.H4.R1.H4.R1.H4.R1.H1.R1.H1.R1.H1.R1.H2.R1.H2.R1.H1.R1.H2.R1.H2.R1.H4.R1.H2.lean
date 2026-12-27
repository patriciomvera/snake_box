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
private def s25999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126452897726548) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 918839882737614912) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 8191075026037589147668) (lf 114912724033677) (lf 114912724033677)) (lf 3227927)) (node (node (lf 1138699) (lf 981870487116922908) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 126452293746772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794139) (lf 8560289131788860375062) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 11879587985) (lf 864785690750517292) (lf 11879587985) (lf 11879587985)) (node (lf 855785096552530086) (lf 8191029983444245594120) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 131407143297191) (lf 891813892429758502) (lf 131407143297191) (lf 131407143297191)) (lf 3424627)) (node (node (lf 121506840682651) (lf 6443040820) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161584323) (lf 8191291192222633558024) (lf 14161584323) (lf 14161584323)) (lf 811059) (lf 1035922481624170540))) (node (node (node (lf 1138823) (lf 126450951569419) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 105560230592576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 891813891221798932) (lf 6375989319) (lf 6375989319)) (lf 3473693)) (node (node (lf 112711552868493) (lf 94566456066088) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 720657312494387220) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 828752502127362080) (lf 1826911) (lf 1826911)) (lf 3178833)) (node (node (lf 7748434236364146507923) (lf 8486367059599694495788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366039781530) (lf 8560009900915381501960) (lf 103366039781530) (lf 103366039781530)) (node (lf 109412288167125515646877738) (lf 8781650069469870669862) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473791)) (node (node (lf 1302559) (lf 1035947767908483124) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 7674512144379207122956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 17181769912) (lf 9060565044))) (node (node (node (lf 2483134469) (lf 774704904928591900) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 1035947767908483144) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750395977) (lf 8560289130689348747284) (lf 53331750395977) (lf 53331750395977)) (lf 3309867)) (node (node (lf 1187975) (lf 105557948629032) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 5534653800828964536328) (lf 106114751783085) (lf 106114751783085)) (node (lf 1859779) (lf 7674728328156437577760) (lf 1859779) (lf 1859779)) (lf 3539291)) (node (node (lf 12282224791) (lf 94564443127852) (lf 12282224791) (lf 12282224791)) (node (lf 864796144030826654) (lf 8560036922513145774088) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927727) (lf 1071964475802632260) (lf 7449927727) (lf 7449927727)) (lf 981870486713761803)) (node (node (lf 12819095707) (lf 100062001168438) (lf 12819095707) (lf 12819095707)) (node (lf 12101532530700077023240) (lf 6493992581253686394892) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 14093884496544902529086) (lf 105562176553024))) (node (node (node (lf 188423) (lf 8043645193033766928412) (lf 188423) (lf 188423)) (node (lf 11068532859376786243596) (lf 981896876067078220) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728659) (lf 828759098526138390) (lf 1728659) (lf 1728659)) (lf 3522871)) (node (node (lf 2214731789) (lf 112156629106728) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703188) (lf 7010429355525432049672) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 61029942616163) (lf 7674638258362913259556) (lf 61029942616163) (lf 61029942616163)) (lf 3457383)) (node (node (lf 10671579283) (lf 981884780365135924) (lf 10671579283) (lf 10671579283)) (node (lf 106115288670369) (lf 7305766411889671651336) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315529777) (lf 8781695121958818873412) (lf 7315529777) (lf 7315529777)) (lf 9060286504)) (node (node (lf 105563922088080) (lf 8486484158687564480566) (lf 105563922088080) (lf 105563922088080)) (node (lf 44535388921869) (lf 6493929535256949604372) (lf 44535388921869) (lf 44535388921869)) (lf 3211529) (lf 119852807815179)))) (node (node (node (node (lf 155659) (lf 119853210615819) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 918839884214009920) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898132676) (lf 6493992585651732906004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3408153)) (node (node (lf 614411) (lf 85769021292572) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 119855223930970) (lf 4228259887) (lf 4228259887)) (node (lf 12765696389844702937114) (lf 6493992588950267789338) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3342663)) (node (node (lf 1543675923) (lf 981879282806980652) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 828747002958528520) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1071984270166769830) (lf 1044936279760633894) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3219847)) (node (node (lf 103914386186381) (lf 112155823800372) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 5534689831825006821388) (lf 15235342531) (lf 15235342531)) (lf 1859763) (lf 9060286516))) (node (node (node (lf 1204363) (lf 8456585227) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 105561572851776) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 1044936278552674324) (lf 14027448519) (lf 14027448519)) (lf 3277089)) (node (node (lf 112711552966797) (lf 112155286732840) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 1071941381562155034) (lf 16040452263) (lf 16040452263)) (node (lf 12913288357382577569822) (lf 7674593220167616217120) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3342673)) (node (node (lf 5704687637) (lf 981879282807144492) (lf 5704687637) (lf 5704687637)) (node (lf 1548445) (lf 828752500516749320) (lf 1548445) (lf 1548445)) (node (lf 7315742797) (lf 855785096081817648) (lf 7315742797) (lf 7315742797)) (lf 112159246352395)) (node (node (lf 6375612447) (lf 7114326068) (lf 6375612447) (lf 6375612447)) (node (lf 15503843527) (lf 6051207673089068548108) (lf 15503843527) (lf 15503843527)) (lf 1007725) (lf 100060390408199))) (node (node (node (lf 9463472261) (lf 85767544537116) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 7114326088) (lf 11745468587) (lf 11745468587)) (node (lf 6510223433) (lf 828750302432985110) (lf 6510223433) (lf 6510223433)) (lf 3522861)) (node (node (lf 1302667) (lf 1035933474257109032) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 6124949611188743929864) (lf 97318457409680) (lf 97318457409680)) (node (lf 15638225093) (lf 8191291205416773091360) (lf 15638225093) (lf 15638225093)) (lf 3277151)) (node (node (lf 2214780937) (lf 8486484153190006341676) (lf 2214780937) (lf 2214780937)) (node (lf 175926223028256) (lf 828759097586614280) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826438324303) (lf 936859785516154954) (lf 69826438324303) (lf 69826438324303)) (lf 1035913683047514123)) (node (node (lf 1318945) (lf 918834385179476022) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 7453250294686092181516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3187075) (lf 105562445086784))) (node (node (node (lf 1237127) (lf 981870486714122268) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 112158642536524) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304852) (lf 999900282413105174) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3375425)) (node (node (lf 3288473609) (lf 126450682986536) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 8559955857719852957704) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029808136231) (lf 7674728330355460833316) (lf 61029808136231) (lf 61029808136231)) (lf 3457387)) (node (node (lf 18143888236565) (lf 100064014286900) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 7305793433487435923464) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1657385143260282928) (lf 8781650087062056714310) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 119856096297000)) (node (node (lf 2886000675) (lf 100062672453686) (lf 2886000675) (lf 2886000675)) (node (lf 12248998395249496195084) (lf 6272586620770541846548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3195149) (lf 7114129419)))) (node (node (node (node (lf 548883) (lf 119855223881739) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1035933474257272896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 828753600833699860) (lf 1695823) (lf 1695823)) (lf 3195163)) (node (node (lf 1663115) (lf 94561490010152) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 126450951569504) (lf 7449468971) (lf 7449468971)) (node (lf 999920078253867210) (lf 7674728324857902694426) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195211)) (node (node (lf 10403094675) (lf 819749695013699628) (lf 10403094675) (lf 10403094675)) (node (lf 12684976283) (lf 8559982879317617229832) (lf 12684976283) (lf 12684976283)) (node (lf 7047274537) (lf 8191246172719034187814) (lf 7047274537) (lf 7047274537)) (lf 3441021)) (node (node (lf 103914654638221) (lf 112157300195380) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734412161093) (lf 6124985642184786214924) (lf 46734412161093) (lf 46734412161093)) (lf 958517) (lf 9060384820))) (node (node (node (lf 1597587) (lf 85767544438812) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 112157300195400) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 8560145015501272629268) (lf 14966972619) (lf 14966972619)) (lf 3227943)) (node (node (lf 7527046286980775231620) (lf 126450682724392) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 1071947978631921702) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332689952801) (lf 882806692772347936) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 10470203538) (lf 94566456295468) (lf 10470203538) (lf 10470203538)) (node (lf 1564735) (lf 8781388844198808289288) (lf 1564735) (lf 1564735)) (node (lf 7315497005) (lf 8191291214212866113584) (lf 7315497005) (lf 7315497005)) (lf 85765396856843)) (node (node (lf 4228112407) (lf 8456585268) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 7674521151578461880332) (lf 40136939708425) (lf 40136939708425)) (lf 2105533) (lf 100061195714571))) (node (node (node (lf 10000375941) (lf 85769020932124) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8456585288) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791199888) (lf 8560009908611962896406) (lf 114912791199888) (lf 114912791199888)) (lf 3375413)) (node (node (lf 1433735) (lf 5637734440) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 7305541231908302716936) (lf 1466419) (lf 1466419)) (node (lf 15906709669) (lf 828753601907441700) (lf 15906709669) (lf 15906709669)) (lf 3440993)) (node (node (lf 1269787) (lf 94565114314796) (lf 1269787) (lf 1269787)) (node (lf 106115691421857) (lf 855785093397463048) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040706222) (lf 1071984267011932264) (lf 16040706222) (lf 16040706222)) (lf 85770362912779)) (node (node (lf 6510092321) (lf 918834386655871030) (lf 6510092321) (lf 6510092321)) (node (lf 120410282221763) (lf 7453340366678639755276) (lf 120410282221763) (lf 120410282221763)) (lf 3318163) (lf 105559559241739))) (node (node (node (lf 4899282953) (lf 85770363273244) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577741) (lf 119853210615892) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728663) (lf 8560145016600784257046) (lf 1728663) (lf 1728663)) (lf 3506497)) (node (node (lf 5436219409) (lf 1035947767908483112) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 6124994647185017716744) (lf 101717107957911) (lf 101717107957911)) (node (lf 128108608643271) (lf 7305676356389798494246) (lf 128108608643271) (lf 128108608643271)) (lf 3375473)) (node (node (lf 10477894764999764770828) (lf 981890277923356724) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602264933327044768) (lf 8560172030501967134728) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 958563) (lf 8781650092559614853200) (lf 958563) (lf 958563)) (lf 9329000488)) (node (node (lf 15235063971) (lf 100064014712886) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 6125039689778361270292) (lf 114912724082885) (lf 114912724082885)) (lf 3326221) (lf 112156629106699)))) (node (node (node (node (lf 1138821) (lf 9060565088) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 8486484164185122619456) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 6494019607249497178132) (lf 7449747535) (lf 7449747535)) (lf 3326235)) (node (node (lf 81000833945388945089052676) (lf 981879282806915112) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 101164197519368) (lf 11879702699) (lf 11879702699)) (node (lf 999919527894007962) (lf 8560226083593100328986) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375437)) (node (node (lf 12013723795) (lf 819749697295401004) (lf 12013723795) (lf 12013723795)) (node (lf 12013887643) (lf 7231844327605877866504) (lf 12013887643) (lf 12013887643)) (node (lf 61030076604459) (lf 8191291208715307974694) (lf 61030076604459) (lf 61030076604459)) (lf 3359103)) (node (node (lf 8117414157133615939732) (lf 126450682986548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112163408068740) (lf 7010429357724455305228) (lf 112163408068740) (lf 112163408068740)) (lf 2105577) (lf 9060483124))) (node (node (node (lf 1409359877) (lf 85770363011100) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 126450682986568) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 8560181044298291658772) (lf 16040845519) (lf 16040845519)) (lf 3457321)) (node (node (lf 385055) (lf 100061195714600) (lf 385055) (lf 385055)) (node (lf 4362477613) (lf 1071953476190060592) (lf 4362477613) (lf 4362477613)) (node (lf 193520556703776) (lf 1044936279357980704) (lf 193520556703776) (lf 193520556703776)) (lf 3391835)) (node (node (lf 1237015) (lf 8486421102795223040044) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 7305658325498614562824) (lf 12953575607) (lf 12953575607)) (node (lf 1957999) (lf 891820490707484740) (lf 1957999) (lf 1957999)) (lf 85766739034123)) (node (node (lf 10805829783) (lf 864791190456238134) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 828750301761896460) (lf 57729796874309) (lf 57729796874309)) (lf 140753327849660) (lf 100062001020939))) (node (node (node (lf 13221666949) (lf 8043600157037493141532) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 112157300260940) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 828753600967917590) (lf 1728595) (lf 1728595)) (lf 3506485)) (node (node (lf 1695919) (lf 7114129448) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 6051198663690790535176) (lf 12282388627) (lf 12282388627)) (node (lf 127558517031076) (lf 828759099465662500) (lf 127558517031076) (lf 127558517031076)) (lf 3539297)) (node (node (lf 10671595675) (lf 94566456573996) (lf 10671595675) (lf 10671595675)) (node (lf 141300197744801) (lf 936849886690279432) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449944113) (lf 8560199085085080240196) (lf 7449944113) (lf 7449944113)) (lf 3489988619)) (node (node (lf 864779649745649808) (lf 1035927976699134006) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981896882577490058) (lf 8560226075896518934540) (lf 981896882577490058) (lf 981896882577490058)) (lf 3514795) (lf 105561572507659))) (node (node (node (lf 79174032212100) (lf 85768350105628) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486564) (lf 126450683084884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14967005383) (lf 8191246163922941165590) (lf 14967005383) (lf 14967005383)) (lf 3195205)) (node (node (lf 14026940557) (lf 7114326056) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 7231799291609604079624) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108608413863) (lf 7674638259462424887334) (lf 128108608413863) (lf 128108608413863)) (lf 3482023)) (node (node (lf 1279038238836817932) (lf 105561572507700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 8560181037701221892104) (lf 5033730115) (lf 5033730115)) (lf 974899) (lf 864785690750451723)) (node (node (lf 12013887651) (lf 105559559307328) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 7010483405318030360596) (lf 130305886871749) (lf 130305886871749)) (lf 3260687) (lf 112158642372619))))) (node (node (node (node (node (lf 155653) (lf 126450682986507) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 8043699256020504772672) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 121510062301325) (lf 8560009907512451268628) (lf 121510062301325) (lf 121510062301325)) (lf 3277079)) (node (node (lf 106507) (lf 8486484144393913319452) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8456585300) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 8781695096670051434518) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 14027071633) (lf 94562832252972) (lf 14027071633) (lf 14027071633)) (node (lf 855785096552530070) (lf 8559964864919107715080) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1071984270166999238) (lf 909828290939273254) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3252619)) (node (node (lf 86322065875085) (lf 126450682888244) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 8560226073697495678984) (lf 15235326147) (lf 15235326147)) (lf 679987) (lf 94567060553772))) (node (node (node (lf 1204359) (lf 126453166194790) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 105561572769856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 909828289731313684) (lf 7449731143) (lf 7449731143)) (lf 3490077)) (node (node (lf 95118293049477) (lf 100059182432296) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 792714906532446228) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701915) (lf 8560027928508030550048) (lf 69825498701915) (lf 69825498701915)) (lf 3211601)) (node (node (lf 1220629) (lf 864785693569187884) (lf 1220629) (lf 1220629)) (node (lf 104465551409306) (lf 6125057697579801018376) (lf 104465551409306) (lf 104465551409306)) (node (lf 109412288176132714901618730) (lf 8781695105466144456742) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506559)) (node (node (lf 2214846491) (lf 119853881704500) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347334) (lf 8191020978444014092300) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1040507) (lf 7113965579))) (node (node (node (lf 4630618117) (lf 819740897712701468) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 119853881704520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448841) (lf 8781695095570539806740) (lf 5436448841) (lf 5436448841)) (lf 3375405)) (node (node (lf 1302673) (lf 105558753935400) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 5682227753418909384712) (lf 106114751766673) (lf 106114751766673)) (node (lf 1859747) (lf 8560172043696106668064) (lf 1859747) (lf 1859747)) (lf 3162463)) (node (node (lf 819742003734659206) (lf 94565114216492) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 8781397851398063046664) (lf 1581121) (lf 1581121)) (node (lf 8523735087) (lf 936857586492899398) (lf 8523735087) (lf 8523735087)) (lf 85770967449628)) (node (node (lf 14966579355) (lf 1035927976699035702) (lf 14966579355) (lf 14966579355)) (node (lf 12101532530700077006856) (lf 828753600296828940) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 14093884496544902398014) (lf 105562444988480))) (node (node (node (lf 319495) (lf 8486367050803601473564) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 981896877409255500) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 7674638250666331865110) (lf 14698569923) (lf 14698569923)) (lf 3277119)) (node (node (lf 3288473613) (lf 112157300195368) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 7305577260705321746440) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 61029942616135) (lf 8560081973902582349860) (lf 61029942616135) (lf 61029942616135)) (lf 3359083)) (node (node (lf 14698111123) (lf 100062001020980) (lf 14698111123) (lf 14698111123)) (node (lf 141300197695665) (lf 8191210127429340741640) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047094321) (lf 8781560015069509140550) (lf 7047094321) (lf 7047094321)) (lf 4832165899)) (node (node (lf 105563922071696) (lf 981884781439172662) (lf 105563922071696) (lf 105563922071696)) (node (lf 42336231399437) (lf 828744804740546580) (lf 42336231399437) (lf 42336231399437)) (lf 3227913) (lf 9060483144)))) (node (node (node (node (lf 286731) (lf 1035947767908483083) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 918839885556187200) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 7674584206371291693076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3424537)) (node (node (lf 1155211) (lf 85770363469852) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1035947768177016922) (lf 7449485359) (lf 7449485359)) (node (lf 12765696388194831515674) (lf 828753601236353050) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424585)) (node (node (lf 1812111379) (lf 94564442865708) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 7231817306008113594376) (lf 12953526455) (lf 12953526455)) (node (lf 1071983720075411622) (lf 1071957877524906022) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375485)) (node (node (lf 88521223348365) (lf 981896874993221684) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 5682263784414951669772) (lf 14161633475) (lf 14161633475)) (lf 1728691) (lf 4832264203))) (node (node (node (lf 1335435) (lf 85765396955164) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 112155823800392) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 1071957876316946452) (lf 14966989007) (lf 14966989007)) (lf 3195173)) (node (node (lf 6346382602072256233604) (lf 5637570600) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 792721503199559712) (lf 16040583343) (lf 16040583343)) (node (lf 14967070927) (lf 8560036935707285307424) (lf 14967070927) (lf 14967070927)) (lf 3375445)) (node (node (lf 46732801187861) (lf 94564443029548) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 7305649318299359805448) (lf 12953559213) (lf 12953559213)) (node (lf 7315742765) (lf 936849889374634032) (lf 7315742765) (lf 7315742765)) (lf 85771235426332)) (node (node (lf 2080595991) (lf 8456503348) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 6272568601973985820684) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 208915397509228) (lf 100064618414134))) (node (node (node (lf 10000343173) (lf 981870486713958428) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 8456503368) (lf 11611234467) (lf 11611234467)) (node (lf 101553310987325458780586000) (lf 7231844335302459260950) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178801)) (node (node (lf 1433739) (lf 105560230330408) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 6272523563778688778248) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15638225061) (lf 8560226086891635212320) (lf 15638225061) (lf 15638225061)) (lf 3318163)) (node (node (lf 2214764553) (lf 981879283881033772) (lf 2214764553) (lf 2214764553)) (node (lf 1441187619047604256) (lf 7305703361494888349704) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040902862) (lf 999913478834339920) (lf 16040902862) (lf 16040902862)) (lf 1035913685531148316)) (node (node (lf 4362346525) (lf 8043699250522946633782) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 882806691430170636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3195139) (lf 981890277923356683))) (node (node (node (lf 1368199) (lf 85768350007324) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 1035940071595622476) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308434414017740820) (lf 1044936278686892054) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3408193)) (node (node (lf 5435957257) (lf 7114227752) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 5682272789415183171592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 108203214782563847118798918) (lf 8560226089090658467876) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506539)) (node (node (lf 18143888236557) (lf 105557948629044) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 7453367386077380771848) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1657385142991847472) (lf 8781695123058330501190) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 9060483112)) (node (node (lf 11208532131) (lf 100064014630966) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386380) (lf 828747003763834900) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3244301) (lf 9060728904)))) (node (node (node (node (lf 548899) (lf 126452897726560) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 105560230494272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 7674593213570546450452) (lf 5436465227) (lf 5436465227)) (lf 3244315)) (node (node (lf 1155085) (lf 94562832187432) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 126452293746784) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867162) (lf 8560172040397571784730) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244363)) (node (node (lf 12013707411) (lf 819749695819005996) (lf 12013707411) (lf 12013707411)) (node (lf 12819259563) (lf 6125039683181291503624) (lf 12819259563) (lf 12819259563)) (node (lf 57731273269289) (lf 8560181054193896308774) (lf 57731273269289) (lf 57731273269289)) (lf 3473789)) (node (node (lf 121506840682637) (lf 112158642372660) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953832472922519257092) (lf 6272559594774731063308) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8523800679) (lf 5637570571))) (node (node (node (lf 1597603) (lf 981870486713860124) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 112158642372680) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 7674728321559367811092) (lf 16040714443) (lf 16040714443)) (lf 3260711)) (node (node (lf 253969) (lf 7113965608) (lf 253969) (lf 253969)) (node (lf 3288719401) (lf 936845487771353136) (lf 3288719401) (lf 3288719401)) (node (lf 193520556818512) (lf 891813892027105312) (lf 193520556818512) (lf 193520556818512)) (lf 3490133)) (node (node (lf 10000416900) (lf 918828887621337132) (lf 10000416900) (lf 10000416900)) (node (lf 69823350956087) (lf 6272640657369000624136) (lf 69823350956087) (lf 69823350956087)) (node (lf 1941709) (lf 8560226095687728234544) (lf 1941709) (lf 1941709)) (lf 85771235524636)) (node (node (lf 6375596055) (lf 864791188845625398) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 6272586616372495335436) (lf 57729796874311) (lf 57729796874311)) (lf 1941725) (lf 981884783385329718))) (node (node (node (lf 11074117765) (lf 85770363109404) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 981896874993287244) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912791199888) (lf 6272631657866327261206) (lf 114912791199888) (lf 114912791199888)) (lf 3391797)) (node (node (lf 1695879) (lf 119852807815208) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 7674476113383164837896) (lf 3691421747) (lf 3691421747)) (node (lf 15637979301) (lf 8560036937906308562980) (lf 15637979301) (lf 15637979301)) (lf 3473761)) (node (node (lf 10404098780955983101962) (lf 94566456492076) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389105) (lf 882806691161735176) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407076245678) (lf 7674737355146901635140) (lf 131407076245678) (lf 131407076245678)) (lf 94560953106443)) (node (node (lf 87046201075363972919820304) (lf 918834387998048310) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8043708269824413548682) (lf 7674755338759085572108) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3350935) (lf 1035933474257109003))) (node (node (node (lf 79791760605864921497911300) (lf 918820091528314908) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 1035947767908483156) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827015) (lf 7674728322658879438870) (lf 1827015) (lf 1827015)) (lf 3522881)) (node (node (lf 9731940489) (lf 119853881704488) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 6272568599774962565128) (lf 105015777091751) (lf 105015777091751)) (node (lf 128108608643239) (lf 8781415882289246978086) (lf 128108608643239) (lf 128108608643239)) (lf 3408241)) (node (node (lf 10477894764999764770828) (lf 105559559241780) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602263833815416992) (lf 7453376393276635529224) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 958547) (lf 8781695128555888640080) (lf 958547) (lf 958547)) (lf 8456044555)) (node (node (lf 11476983971) (lf 918839882200711232) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301387) (lf 6272613642368306118676) (lf 121510062301387) (lf 121510062301387)) (lf 3162383) (lf 1035940071326973963)))) (node (node (node (node (lf 1204357) (lf 7114326027) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 981890278997311552) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 7674638249566820237332) (lf 5302214727) (lf 5302214727)) (lf 3375389)) (node (node (lf 81000834017446539126980612) (lf 94564442800168) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 101164197568520) (lf 11879702695) (lf 11879702695)) (node (lf 14832853197) (lf 8781695098869074690074) (lf 14832853197) (lf 14832853197)) (lf 3440973)) (node (node (lf 14161207443) (lf 864785691287486508) (lf 14161207443) (lf 14161207443)) (node (lf 104466222563498) (lf 7305631303900850290696) (lf 104466222563498) (lf 104466222563498)) (node (lf 109412288176133265261609034) (lf 8560226090190170095654) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 7114227764) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 7231790286609372577804) (lf 1630279) (lf 1630279)) (lf 17248886969) (lf 9328918580))) (node (node (node (lf 2483101701) (lf 774704901304713244) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331929636) (lf 7114227784) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1712209) (lf 8191291198819703324692) (lf 1712209) (lf 1712209)) (lf 3162411)) (node (node (lf 647199) (lf 981884780365135912) (lf 647199) (lf 647199)) (node (lf 4362477609) (lf 130854232694894) (lf 4362477609) (lf 4362477609)) (node (lf 1859683) (lf 1071957877122252832) (lf 1859683) (lf 1859683)) (lf 3440987)) (node (node (lf 3691241495) (lf 918828889097732140) (lf 3691241495) (lf 3691241495)) (node (lf 12953575599) (lf 7453232278088559411208) (lf 12953575599) (lf 12953575599)) (node (lf 7449960551) (lf 909834889216999492) (lf 7449960551) (lf 7449960551)) (lf 918820090991050763)) (node (node (lf 12819112095) (lf 918834384642572342) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 7453205258689818394636) (lf 44535120437257) (lf 44535120437257)) (lf 69826975096895) (lf 1035927978913873974))) (node (node (node (lf 13221798021) (lf 819740901202378780) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 112158642438220) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 7674593214670058078230) (lf 6107603027) (lf 6107603027)) (lf 3522869)) (node (node (lf 7600842271574581133446) (lf 8456306728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 6124985639985762959368) (lf 1466531) (lf 1466531)) (node (lf 129757540286628) (lf 7010555471708161441828) (lf 129757540286628) (lf 129757540286628)) (lf 3359079)) (node (node (lf 10537361555) (lf 100060390408244) (lf 10537361555) (lf 10537361555)) (node (lf 106115557171377) (lf 999900281473581064) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449747505) (lf 8191291225207982391364) (lf 7449747505) (lf 7449747505)) (lf 9328558120)) (node (node (lf 88521290514576) (lf 100062672355382) (lf 88521290514576) (lf 88521290514576)) (node (lf 981897982089117834) (lf 8781695091172493295628) (lf 981897982089117834) (lf 981897982089117834)) (lf 3547567) (lf 9060384840))) (node (node (node (lf 9195012228) (lf 1035913683047972892) (lf 9195012228) (lf 9195012228)) (node (lf 8707655931444491223180) (lf 7114326100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14161600663) (lf 8560181045397803286550) (lf 14161600663) (lf 14161600663)) (lf 3227973)) (node (node (lf 10805715081) (lf 8456503336) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841239) (lf 7305586267904576503816) (lf 105015642841239) (lf 105015642841239)) (node (lf 131407143526599) (lf 8560081975002093977638) (lf 131407143526599) (lf 131407143526599)) (lf 3506545)) (node (node (lf 1279039888305586188) (lf 112155286896692) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033746499) (lf 8781541966586139164680) (lf 5033746499) (lf 5033746499)) (lf 1007699) (lf 94567328710700)) (node (node (lf 15235113123) (lf 1035933474257174592) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 7231844334202947633172) (lf 112713566560397) (lf 112713566560397)) (lf 3293455) (lf 119852807913483))))) (node (node (node (node (node (lf 286725) (lf 8456405003) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 918839883542921280) (lf 11611185315) (lf 11611185315)) (node (lf 121509793800333) (lf 8781370836397368541204) (lf 121509793800333) (lf 121509793800333)) (lf 3293463)) (node (node (lf 221195) (lf 981870487788011548) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1035947767908532314) (lf 3288719403) (lf 3288719403)) (node (lf 12765696389844703002698) (lf 6272613645666841002010) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3260743)) (node (node (lf 14027202705) (lf 918828887084269612) (lf 14027202705) (lf 14027202705)) (node (lf 828762948696850582) (lf 5903651732698609958920) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1071984270166999206) (lf 936849888703545382) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3449251)) (node (node (lf 103914386186389) (lf 7114129460) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 8560289124092278980616) (lf 13624729795) (lf 13624729795)) (lf 111830139851395718072385586) (lf 94566456066059))) (node (node (node (lf 1335431) (lf 126452293746699) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1035933474525855808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 936849887495585812) (lf 7449862223) (lf 7449862223)) (lf 3522845)) (node (node (lf 112710479093893) (lf 105557411659816) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 101165002874900) (lf 16040452267) (lf 16040452267)) (node (lf 12913153249393756454942) (lf 6494001599448057430048) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244369)) (node (node (lf 3557007381) (lf 918828887084433452) (lf 3557007381) (lf 3557007381)) (node (lf 1581245) (lf 6272631650169745866760) (lf 1581245) (lf 1581245)) (node (lf 1941613) (lf 8781541985277836836906) (lf 1941613) (lf 1941613)) (lf 3539327)) (node (node (lf 2214846487) (lf 119855223881780) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 8559955859918876213260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007723) (lf 9329000500))) (node (node (node (lf 2483200005) (lf 864776894657495068) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783114616842) (lf 119855223881800) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6510223437) (lf 7010456384819777716246) (lf 6510223437) (lf 6510223437)) (lf 3391789)) (node (node (lf 1433745) (lf 981890277923356712) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 5903588682303826657288) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15504007363) (lf 7674737335355692335136) (lf 15504007363) (lf 15504007363)) (lf 3211615)) (node (node (lf 2214780949) (lf 94566456393772) (lf 2214780949) (lf 2214780949)) (node (lf 35738356162593) (lf 6494019600652427411464) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438324327) (lf 1044943977549987910) (lf 69826438324327) (lf 69826438324327)) (lf 85768349646859)) (node (node (lf 12819095703) (lf 100062672257078) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 7305658327697637818380) (lf 1663051) (lf 1663051)) (lf 14093884496544365527102) (lf 918839882200645643))) (node (node (node (lf 581639) (lf 864776897476165660) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1035940071327137868) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 891813891356016662) (lf 14698569875) (lf 14698569875)) (lf 3309887)) (node (node (lf 5435957261) (lf 119852807913512) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461588500) (lf 7674512142180183867400) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 61029942616103) (lf 936849888569327652) (lf 61029942616103) (lf 61029942616103)) (lf 3391851)) (node (node (lf 8043492070650799079562) (lf 1035927976698888244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197695649) (lf 8560145008904202862600) (lf 141300197695649) (lf 141300197695649)) (node (lf 1657385143260479568) (lf 8560226107782356140102) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 9060384808)) (node (node (lf 1335331) (lf 981884782781349942) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 7674521155976508391444) (lf 44535388872717) (lf 44535388872717)) (lf 3326217) (lf 126452897726536)))) (node (node (node (node (lf 548875) (lf 119853881704459) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 981890277923520576) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854107422429315212) (lf 8560027921910960783380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3490073)) (node (node (lf 1269899) (lf 1035913683316555804) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1035947769519194202) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066955) (lf 7453250302382673575962) (lf 122610245066955) (lf 122610245066955)) (lf 3490121)) (node (node (lf 1812127763) (lf 94565113954348) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 7305604282303086018568) (lf 12886417590) (lf 12886417590)) (node (lf 1908841) (lf 7453376409769309945894) (lf 1908841) (lf 1908841)) (lf 3391869)) (node (node (lf 103914654638229) (lf 112156629106740) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235375299) (lf 5903624713299868942348) (lf 15235375299) (lf 15235375299)) (lf 15168323762) (lf 9328721972))) (node (node (node (lf 1597579) (lf 864776894657396764) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 981896874993221704) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 7674701299961603538964) (lf 16040730831) (lf 16040730831)) (lf 3162407)) (node (node (lf 7526974222789667537028) (lf 119852807651368) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 792721503602212896) (lf 1450033) (lf 1450033)) (node (lf 14967070879) (lf 828759099197227040) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 85771907383428) (lf 1035922479140896812) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 7674584199774221926408) (lf 12953559197) (lf 12953559197)) (node (lf 893005) (lf 1044936280431722544) (lf 893005) (lf 893005)) (lf 774704900767711243)) (node (node (lf 4228112411) (lf 126450951569460) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 6493929530858903093260) (lf 44535120453701) (lf 44535120453701)) (lf 2105581) (lf 100060390408203))) (node (node (node (lf 11074084997) (lf 85768349843484) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 126450951569480) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027440332) (lf 7305631311597431685142) (lf 14027440332) (lf 14027440332)) (lf 3211569)) (node (node (lf 1695883) (lf 105561572507688) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 6493884492663606050824) (lf 105564995960976) (lf 105564995960976)) (node (lf 15235326117) (lf 8781695102167609573408) (lf 15235326117) (lf 15235326117)) (lf 3375457)) (node (node (lf 153933775552532) (lf 981879285223211052) (lf 153933775552532) (lf 153933775552532)) (node (lf 1441187619047604256) (lf 7674638242969750470664) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040902830) (lf 1044949475108126800) (lf 16040902830) (lf 16040902830)) (lf 85770967531548)) (node (node (lf 6509830173) (lf 918834385984782390) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 909828289194442764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3227907) (lf 981890281211904064))) (node (node (node (lf 1630343) (lf 1035913683047874588) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 1035940072937799756) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531287650685190164) (lf 1071957876451164182) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3440961)) (node (node (lf 3288604689) (lf 8456405032) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 5903633718300100444168) (lf 105015777091763) (lf 105015777091763)) (node (lf 108203214782563847118798886) (lf 8781695104366632828964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539307)) (node (node (lf 15944730714125) (lf 918839882200645684) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 7674728314962298044424) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1657384043480219696) (lf 8560226109981379395658) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 126452897726504)) (node (node (lf 11476967587) (lf 1035927976967716918) (lf 11476967587) (lf 11476967587)) (node (lf 12249124496039062568972) (lf 8781343814799604269076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3260685) (lf 112155823800331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450683084811) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 105561572671552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 8191102047635353419796) (lf 5436465223) (lf 5436465223)) (lf 3277083)) (node (node (lf 42334217805837) (lf 918828887084204072) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 8456585312) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253801626) (lf 8781559990880253329434) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293515)) (node (node (lf 14161191059) (lf 8043600165833586163756) (lf 14161191059) (lf 14161191059)) (node (lf 12819259547) (lf 6493974564656153624584) (lf 12819259547) (lf 12819259547)) (node (lf 7047028777) (lf 8781541983078813581350) (lf 7047028777) (lf 7047028777)) (lf 3506557)) (node (node (lf 6936696433977169445004) (lf 119852807913524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13758931139) (lf 6493920523659648335884) (lf 13758931139) (lf 13758931139)) (lf 8523800631) (lf 9328820276))) (node (node (node (lf 7158066364012550996100) (lf 85768349745180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 119852807913544) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 7674737328758622568468) (lf 14966972615) (lf 14966972615)) (lf 3309863)) (node (node (lf 385035) (lf 8456142888) (lf 385035) (lf 385035)) (node (lf 35737416605737) (lf 1044931878425788464) (lf 35737416605737) (lf 35737416605737)) (node (lf 193520556818464) (lf 936849888300892192) (lf 193520556818464) (lf 193520556818464)) (lf 3539285)) (node (node (lf 85771907383428) (lf 8043699245025388494892) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732417495893667069982) (lf 6494001586253917896712) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1941677) (lf 8781587024572645507120) (lf 1941677) (lf 1941677)) (lf 864776894657298443)) (node (node (lf 6375858207) (lf 864791189650931766) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 7453178237092054122508) (lf 44535120453641) (lf 44535120453641)) (lf 1941693) (lf 981884780365135883))) (node (node (node (lf 13221601413) (lf 819740898920677404) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 112156629172300) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027440272) (lf 6493992586751244533782) (lf 14027440272) (lf 14027440272)) (lf 3424565)) (node (node (lf 1433759) (lf 6443040808) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 5682263782215928414216) (lf 1499315) (lf 1499315)) (node (lf 129757943185604) (lf 8781397866791225835556) (lf 129757943185604) (lf 129757943185604)) (lf 3490145)) (node (node (lf 85232590831888008332066826) (lf 1035922479409578028) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 891813890416492552) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407076245678) (lf 8560181070686570725444) (lf 131407076245678) (lf 131407076245678)) (lf 94567328481320)) (node (node (lf 106113677910173) (lf 981884780365381686) (lf 106113677910173) (lf 106113677910173)) (node (lf 927853687049044106) (lf 8191264172823892541452) (lf 927853687049044106) (lf 927853687049044106)) (lf 3449251) (lf 1035933476740448320))) (node (node (node (lf 79174032212100) (lf 918820093004709916) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 119853881704532) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826967) (lf 8560172038198548529174) (lf 1826967) (lf 1826967)) (lf 3547567)) (node (node (lf 10805715085) (lf 119855223881768) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 6493929528659879837704) (lf 105015777091735) (lf 105015777091735)) (node (lf 131407277777095) (lf 828759099599880230) (lf 131407277777095) (lf 131407277777095)) (lf 3441009)) (node (node (lf 1279039888305635348) (lf 1035933474257109044) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 7674737322161552801800) (lf 1597507) (lf 1597507)) (node (lf 974947) (lf 8781695136252470034526) (lf 974947) (lf 974947)) (lf 9329164328)) (node (node (lf 12013854883) (lf 105558754000960) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323595) (lf 6493974571253223391252) (lf 130306155323595) (lf 130306155323595)) (lf 3211535) (lf 1035940073810214988)))) (node (node (node (node (lf 1335429) (lf 9060728928) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 981890280339488832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 855785094202769428) (lf 6375989323) (lf 6375989323)) (lf 3391773)) (node (node (lf 81000834017453136398098442) (lf 1035922479140667432) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 693631316280950796) (lf 12819243183) (lf 12819243183)) (node (lf 14832853149) (lf 6125057710773940551712) (lf 14832853149) (lf 14832853149)) (lf 3457357)) (node (node (lf 12013756563) (lf 864785692092792876) (lf 12013756563) (lf 12013756563)) (node (lf 104466222563482) (lf 7674566185375712411656) (lf 104466222563482) (lf 104466222563482)) (node (lf 109412288176133265261609002) (lf 8781587019075087368230) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408255)) (node (node (lf 8117414155484147122316) (lf 8456405044) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027628456416746422278) (lf 7305577262904345001996) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2105529) (lf 126452897726516))) (node (node (node (lf 4630585349) (lf 774704902646890524) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 8456405064) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5436465229) (lf 8560226080294565445652) (lf 5436465229) (lf 5436465229)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 100062001020968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 936856482887630916) (lf 4362477585) (lf 4362477585)) (node (lf 7181492323) (lf 8560145022098342395936) (lf 7181492323) (lf 7181492323)) (lf 3473755)) (node (node (lf 10256632915856606773254) (lf 918828890439909420) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292335) (lf 7674593206973476683784) (lf 12819292335) (lf 12819292335)) (node (lf 8523735147) (lf 936856486981271620) (lf 8523735147) (lf 8523735147)) (lf 85767544340491)) (node (node (lf 14966595743) (lf 100061195862070) (lf 14966595743) (lf 14966595743)) (node (lf 57729259970569) (lf 7674566187574735667212) (lf 57729259970569) (lf 57729259970569)) (lf 69826438225983) (lf 1035927979182309430))) (node (node (node (lf 1105927) (lf 864776895194464284) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292772) (lf 981896875395989580) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794259) (lf 8191102048734865047574) (lf 1794259) (lf 1794259)) (lf 3408183)) (node (node (lf 1187857) (lf 112155823800360) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 6493920521460625080328) (lf 1466515) (lf 1466515)) (node (lf 129757942939812) (lf 7305703376888051138596) (lf 129757942939812) (lf 129757942939812)) (lf 3408231)) (node (node (lf 120407060603027) (lf 918834384642424884) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171361) (lf 1044936277747367944) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315726417) (lf 8560226106682844512324) (lf 7315726417) (lf 7315726417)) (lf 100064618266664)) (node (node (lf 105563922088092) (lf 100064014532662) (lf 105563922088092) (lf 105563922088092)) (node (lf 1679437) (lf 5903633724897170210836) (lf 1679437) (lf 1679437)) (lf 3383707) (lf 9328820296))) (node (node (node (lf 9664798854) (lf 85769021194268) (lf 9664798854) (lf 9664798854)) (node (lf 8707709976289488486540) (lf 8456503380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966907031) (lf 8191291199919214952470) (lf 14966907031) (lf 14966907031)) (lf 3342661)) (node (node (lf 11879456905) (lf 126452293746728) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 7453160220494521352200) (lf 100617327796375) (lf 100617327796375)) (node (lf 131407143526567) (lf 855785095410728998) (lf 131407143526567) (lf 131407143526567)) (lf 3359091)) (node (node (lf 88521223397525) (lf 5637734452) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 7674755336560062316552) (lf 13356277955) (lf 13356277955)) (lf 1007667) (lf 94567060471852)) (node (node (lf 8338730055520019054755) (lf 105560230395968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301381) (lf 7305631310497920057364) (lf 121510062301381) (lf 121510062301381)) (lf 3326223) (lf 9060483156))))) (node (node (node (node (node (lf 548869) (lf 119855827910746) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 8486421113790339317824) (lf 11611185285) (lf 11611185285)) (node (lf 130305886822541) (lf 6272631656766815633428) (lf 130305886822541) (lf 130305886822541)) (lf 3326231)) (node (node (lf 352267) (lf 1035913683048071196) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 119853881753690) (lf 3288719399) (lf 3288719399)) (node (lf 12765696389844703002650) (lf 7674566195271317061658) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293511)) (node (node (lf 1204243) (lf 94563637559340) (lf 1204243) (lf 1204243)) (node (lf 855785096552431766) (lf 6493947543058389352456) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1044962122311188646) (lf 999900283486847014) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3187075)) (node (node (lf 121506572230805) (lf 8456306740) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 8781695088973470040072) (lf 14161600707) (lf 14161600707)) (lf 1859795) (lf 105557411659787))) (node (node (node (lf 1597575) (lf 126453166358630) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 1035933475868033088) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 999900282278887444) (lf 14027448523) (lf 14027448523)) (lf 3178785)) (node (node (lf 112711552835717) (lf 4832264232) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 936830094608564244) (lf 12819226791) (lf 12819226791)) (node (lf 105785658228184424664121374) (lf 828753601639006240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260753)) (node (node (lf 5704491029) (lf 94563637723180) (lf 5704491029) (lf 5704491029)) (node (lf 1548461) (lf 6493992579054663139336) (lf 1548461) (lf 1548461)) (node (lf 893035) (lf 8191291210914331230250) (lf 893035) (lf 893035)) (lf 9060024331)) (node (node (lf 4228128799) (lf 126450683084852) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 8781316788803793485836) (lf 15503777987) (lf 15503777987)) (lf 1007707) (lf 8456142859))) (node (node (node (lf 4630683653) (lf 85766739230748) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 126450683084872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436448785) (lf 8191048005539336503318) (lf 5436448785) (lf 5436448785)) (lf 3457325)) (node (node (lf 1695889) (lf 105559559241768) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 6051162634893771505672) (lf 105564995961004) (lf 105564995961004)) (node (lf 15504007331) (lf 8560181050895361425440) (lf 15504007331) (lf 15504007331)) (lf 3244383)) (node (node (lf 1543675913) (lf 981879283209945132) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028272) (lf 7305676339897124077576) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076833839) (lf 1071965575314260038) (lf 61030076833839) (lf 61030076833839)) (lf 85771235885084)) (node (node (lf 14966841503) (lf 100064014434358) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 7453232280287582666764) (lf 58829979623499) (lf 58829979623499)) (lf 2105537) (lf 105558753935367))) (node (node (node (lf 1122439) (lf 85767544700956) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 112157300359244) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531287650685304900) (lf 936849887629803542) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3350935)) (node (node (lf 2214731785) (lf 6443139112) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 8191020976244990836744) (lf 1499191) (lf 1499191)) (node (lf 57731273252903) (lf 999900283352629284) (lf 57731273252903) (lf 57731273252903)) (lf 3441003)) (node (node (lf 1286173) (lf 100062672109620) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 8781505937789120135176) (lf 141300197630113) (lf 141300197630113)) (node (lf 1657385143260479536) (lf 8560289158177139441734) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 9328820264)) (node (node (lf 2617548835) (lf 1035927976699232310) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386436) (lf 8559964871516177481748) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3178765) (lf 9060565064)))) (node (node (node (node (lf 286739) (lf 119855828156506) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 105559559405632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898083468) (lf 6494001592850987663380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3162395)) (node (node (lf 1400971) (lf 85770363551772) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 119855224012890) (lf 4228243499) (lf 4228243499)) (node (lf 122610245001371) (lf 8191210137324945391642) (lf 122610245001371) (lf 122610245001371)) (lf 3162443)) (node (node (lf 10134659219) (lf 94566456131628) (lf 10134659219) (lf 10134659219)) (node (lf 12819341483) (lf 7674539163777948139528) (lf 12819341483) (lf 12819341483)) (node (lf 7047274569) (lf 7674737338654227218470) (lf 7047274569) (lf 7047274569)) (lf 3416479)) (node (node (lf 121506840682645) (lf 1035940071326974004) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 6051198665889813790732) (lf 1613893) (lf 1613893)) (lf 958549) (lf 112155286732811))) (node (node (node (lf 1335443) (lf 85766739132444) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 1035940071326974024) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 8191210134026410508308) (lf 13893198023) (lf 13893198023)) (lf 3211559)) (node (node (lf 7527046280383705464964) (lf 6442876968) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 936836691275677728) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610177917086) (lf 8560081971703559094304) (lf 122610177917086) (lf 122610177917086)) (lf 3424597)) (node (node (lf 85771907383428) (lf 94565114118188) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 8560027915313891016712) (lf 12684992669) (lf 12684992669)) (node (lf 892973) (lf 1071957878195994672) (lf 892973) (lf 892973)) (lf 774704907143184412)) (node (node (lf 6375596059) (lf 126452293746740) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 7453160222693544607756) (lf 57729259987013) (lf 57729259987013)) (lf 2105565) (lf 918834384642424843))) (node (node (node (lf 13221568645) (lf 1035913683047710748) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 126452293746760) (lf 1417261) (lf 1417261)) (node (lf 114912791199888) (lf 7674566193072293806102) (lf 114912791199888) (lf 114912791199888)) (lf 3244337)) (node (node (lf 1302663) (lf 112155286896680) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 828739306377019400) (lf 105564995944592) (lf 105564995944592)) (node (lf 15906709701) (lf 6494001601647080685604) (lf 15906709701) (lf 15906709701)) (lf 3408225)) (node (node (lf 153933775536136) (lf 1035922479141093420) (lf 153933775536136) (lf 153933775536136)) (node (lf 175926222913568) (lf 8560081958509419560968) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407076245678) (lf 1071971072872398928) (lf 131407076245678) (lf 131407076245678)) (lf 85769020735499)) (node (node (lf 53330676293661) (lf 8486421108292781178934) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410416455883) (lf 936849886958714892) (lf 120410416455883) (lf 120410416455883)) (lf 3252619) (lf 105562176749632))) (node (node (node (lf 1122313) (lf 85769021095964) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 112158642618444) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728711) (lf 8191210135125922136086) (lf 1728711) (lf 1728711)) (lf 3473729)) (node (node (lf 5436088337) (lf 119853210615848) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 6051207670890045292552) (lf 101717107957927) (lf 101717107957927)) (node (lf 131407277777123) (lf 828755801064947750) (lf 131407277777123) (lf 131407277777123)) (lf 3285391)) (node (node (lf 18143888187405) (lf 105558753935412) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 8191237149027105013768) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 974965) (lf 8560289163674697580624) (lf 974965) (lf 974965)) (lf 126453166161960)) (node (node (lf 12013838499) (lf 1035927978309894198) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531337228) (lf 6051252713483388846100) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3293453) (lf 981896874993221643)))) (node (node (node (node (lf 1106053) (lf 126453166162016) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 981890278326222912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 8560036929110215540756) (lf 6376005711) (lf 6376005711)) (lf 3293467)) (node (node (lf 80999653353768227677749252) (lf 94563637493800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 126452293779558) (lf 7449600047) (lf 7449600047)) (node (lf 990912328639266970) (lf 8191291202118238208026) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342667)) (node (node (lf 10403111059) (lf 819749696624312364) (lf 10403111059) (lf 10403111059)) (node (lf 12819194011) (lf 828750301493461000) (lf 12819194011) (lf 12819194011)) (node (lf 1908967) (lf 8781559997477323096102) (lf 1908967) (lf 1908967)) (lf 3539325)) (node (node (lf 8117288054694580748428) (lf 6443139124) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758931077) (lf 828743704692031500) (lf 13758931077) (lf 13758931077)) (lf 7986798647) (lf 119852807651339))) (node (node (node (lf 872488965) (lf 1035913683047612444) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 6443139144) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 8191246162823429537812) (lf 16040714439) (lf 16040714439)) (lf 3326247)) (node (node (lf 385031) (lf 100060390408232) (lf 385031) (lf 385031)) (node (lf 3288703017) (lf 1044931878828441648) (lf 3288703017) (lf 3288703017)) (node (lf 1585320401457250336) (lf 999900283084193824) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067)) (node (node (lf 10470203524) (lf 918828888426643500) (lf 10470203524) (lf 10470203524)) (node (lf 11732696719070564040734) (lf 828753600028393480) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15906480301) (lf 8781695110963702595632) (lf 15906480301) (lf 15906480301)) (lf 864776899690758172)) (node (node (lf 10805829787) (lf 8043645207327418089526) (lf 10805829787) (lf 10805829787)) (node (lf 57729259986953) (lf 6272613637970259607564) (lf 57729259986953) (lf 57729259986953)) (lf 1810621) (lf 100064618610742))) (node (node (node (lf 11074183301) (lf 819740899725983772) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1035940071327039564) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027423888) (lf 7674584207470803320854) (lf 14027423888) (lf 14027423888)) (lf 3473717)) (node (node (lf 1695903) (lf 126450682888232) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 5903624711100845686792) (lf 12282388643) (lf 12282388643)) (node (lf 129757943185572) (lf 6494019616045590200356) (lf 129757943185572) (lf 129757943185572)) (lf 3514795)) (node (node (lf 10404368998033136959498) (lf 1035922480751755308) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691323553) (lf 909828288926007304) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449944145) (lf 7674755369545411149892) (lf 7449944145) (lf 7449944145)) (lf 9060122664)) (node (node (lf 106113677893777) (lf 100062001266742) (lf 106113677893777) (lf 106113677893777)) (node (lf 981897982156300426) (lf 8781559983183671934988) (lf 981897982156300426) (lf 981897982156300426)) (lf 3482023) (lf 105560230330379))) (node (node (node (lf 79174032212100) (lf 981870486714220572) (lf 79174032212100) (lf 79174032212100)) (node (lf 6936768500368374268044) (lf 119855223881812) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1630359) (lf 7674737329858134196246) (lf 1630359) (lf 1630359)) (lf 3178821)) (node (node (lf 11879456909) (lf 126450683084840) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 828744803935240200) (lf 101717107859607) (lf 101717107859607)) (node (lf 131407277777063) (lf 7305703377987562766374) (lf 131407277777063) (lf 131407277777063)) (lf 3457393)) (node (node (lf 1279039888305635340) (lf 105560230330420) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 8191246156226359771144) (lf 4765294659) (lf 4765294659)) (lf 974931) (lf 94561490010123)) (node (node (lf 15235080355) (lf 981890277923422272) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 828750302298767380) (lf 121509793849541) (lf 121509793849541)) (lf 3244303) (lf 112157300195339)))) (node (node (node (node (lf 1597573) (lf 8456503307) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 1035933474257371200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 882806691967041556) (lf 7449731147) (lf 7449731147)) (lf 3440925)) (node (node (lf 112710479126669) (lf 94565113888808) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 936825696562053132) (lf 16040468655) (lf 16040468655)) (node (lf 14832738461) (lf 6493992592248802672672) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 14161240211) (lf 8043645201829859950636) (lf 14161240211) (lf 14161240211)) (node (lf 104466222497946) (lf 8191075019440519381000) (lf 104466222497946) (lf 104466222497946)) (node (lf 109412288176133265261412394) (lf 8560289140584953397286) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3441023)) (node (node (lf 8117414157133615890572) (lf 119853210615860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217785703672605851654) (lf 7453151215494289850380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1908921) (lf 126450682724363))) (node (node (node (lf 1409392645) (lf 774704903452196892) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 119853210615880) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 8781587009179482718228) (lf 5436465225) (lf 5436465225)) (lf 3260715)) (node (node (lf 1187979) (lf 1035927976698888232) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 5460866824533992112136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1892579) (lf 7305793446681575456800) (lf 1892579) (lf 1892579)) (lf 3490139)) (node (node (lf 12282159251) (lf 981879282807242796) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 8191102041038283653128) (lf 12819292319) (lf 12819292319)) (node (lf 8523735143) (lf 1044942878038360132) (lf 8523735143) (lf 8523735143)) (lf 85771235786780)) (node (node (lf 10671579287) (lf 981884780365283382) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 8781370831999322030092) (lf 57729796874249) (lf 57729796874249)) (lf 14093884496544902529118) (lf 100062672109579))) (node (node (node (lf 73735) (lf 864776895999770652) (lf 73735) (lf 73735)) (node (lf 11068532859376786292748) (lf 8486484170782192386124) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728707) (lf 6494019608349008805910) (lf 1728707) (lf 1728707)) (lf 3424567)) (node (node (lf 1140957193) (lf 981896874993221672) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 828743704423596040) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1892455) (lf 7453277329477995986980) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 14698127515) (lf 100061195714612) (lf 14698127515) (lf 14698127515)) (node (lf 106115557105825) (lf 1071957875511640072) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315726385) (lf 8560289157077627813956) (lf 7315726385) (lf 7315726385)) (lf 105562444922920)) (node (node (lf 864779649745649808) (lf 981884780768084022) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535388921925) (lf 6124994653782087483412) (lf 44535388921925) (lf 44535388921925)) (lf 3178761) (lf 119855827861576))) (node (node (node (lf 9664798852) (lf 85770363371548) (lf 9664798852) (lf 9664798852)) (node (lf 8707709974640019669132) (lf 126450951569492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122059885166742) (lf 8560226081394077073430) (lf 122059885166742) (lf 122059885166742)) (lf 3162439)) (node (node (lf 14026940553) (lf 8456585256) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 7674521149379438624776) (lf 105015642742935) (lf 105015642742935)) (node (lf 127008828350631) (lf 882806693175001126) (lf 127008828350631) (lf 127008828350631)) (lf 3391859)) (node (node (lf 88521223397517) (lf 119852807815220) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 8560199052099731406856) (lf 13624713411) (lf 13624713411)) (lf 811091) (lf 1035922479140667403)) (node (node (lf 1351717) (lf 105561572573248) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 7674566191972782178324) (lf 130306155323589) (lf 130306155323589)) (lf 3211543) (lf 9328918612))))))
set_option maxRecDepth 524288 in
private def p25999 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afe36b86be8d671b5c359469f8dae1a7a346c6d70d19188e36b86228dc71be437446e18df21b8234ec6f90d391b6e38d86e28d531c6c36d46678cce1aa233ec6670cf91b2637786c88c531bbc314462b8e1218aa2d5c7170b551c4e38a85aa8e1b1c342d547118e2616aa2e6c7110b5500562e680149bdf018c6f74e8b83463a2a712c06b1c49371e0478dc687a702441e940b1811602c2057c08b015d0876035821c87ab02441ea43d981220f62112c06b044908860358220843f01ac10f422380d6088a126c08f04990eae03683aa828701a40a1407d80ce01f2056c08b015902ae04580aa82cb02340b24e8f81fe3842361c04f0d853a361558e189bf701a46fd4e8b810a042c0b481529d1310042284e878cae191e37c86469d0b14cc2dc419780d206e40a14195832e16dc0ca42bf851203b41a282be8d9703142a94665895e18fe22e84968c2b18fc30a43718d9619921b4c3710b620da234bc6670d2d3a0e2f3860f8e0e183a740c08301c6095c02080968bf306e406d40bd817a17e437786c9094901360268da69cff0a942aa4dfd8bf202f2024c04900ce37f273ec04d0d8539ee082842901b539e60828e778856036a724c0151c9217aa73ac5d3013501fe027807e9cb710cc72d4e73878e234a738c0871c1539be33f85de9cdb18443404e6b87ba1142721c37b1c85382670480bc9bdf0a346f74e69820a3992733c6810d231c243484e65811e0a6406d43d781220f5a2f9c05f017a17cc38385df00e6001437f4e638202076a1edc09107b53986035829b01b519e62f087090cf20e4a72cc1ad010a396272fc0c701b20b2272ec4391cb70aa42a84e59821a395e1748e0a8cef02f42f987070cee0e4a72ac0370135394e06382cc9c8303a420d8e409c9f104c02f837b1c9d394602f8e4f876a0e7a2fbc5f70179393615285508bef17dc2f180729c97035c06184548bfb17f405e4e498e061732254c5bd0951391e0618e4581aa0b22721c5190799390611c83b70b9f017c2e74df18be602f237fcdf10421161638786ff0b09382670482148cc71bbc3314e3f818603541664dff8c02184a2e5c015017a37fc2e546418d96190271ec0d908a919ee381867a8d13199c3444e3b86a60b3271cc6650d96185a2e9c5d3017938de0f682088beb17d405e4e01817a38040a94e358bc617aa6f6c06b1bd9090604382409c670ad41a7463f8dde18fa718c5170b411986033804b0cc101d603380749c5f04041664e2d8d52199c2f845ef8c821b2c2f74e2b85360b32714ce271336049c4284e27824a04a443e4e258536087231cc6570df218e26f6c29b1bd9388e0ff84d69c431c7435cc70f0d71387e28b84d69c3b0aec1a345fb8bf602f2356c70f0d5901d607e80749c3710b42a84e19885a036a70ac2ab0aa137ce03481c51be518ee383863a9c1b013403d46318e0618c22f1c7030bc5382e0308e0a9b13040c0f045e98e1217a237ec5850b56362437e45c38bba170a31ec7090c79382670686308c6b018c70a462d834605ac05e80990ba717cc38385e68ba31a2405e85d30bf9172631686350b9217442ef86871c111a0e2fb80bc8b9f02f42f985f70b92173c2ef86831c1338240394e178e061a0a70ac1e90421384e1bd83a49c2301346d2464d812e0afc2f487090c9901d602580749c1f024421380da8c031c0c3004e0d8e0617da705c0bd0bee173c300813c9c13001c1cf4e078dde1852702c7070c59184638486108cff1c1c33f4e03817a17dc2e78683073938063088dff8e1217d26fec0f300e937ee08781429bf305ac3974df78ba218d26fac71d0dcb1c3c3724df385ea050a6f8c635017a17442fd4def83d2083a325c2bf017a192c38385f29bdb07ac10e46f78ace175e2eb86f69bd700cc1044de9809e01da6f3c5930e3317042eec7190bba1c2e38585aa8cc303ec03a45db8bb619826f2c1f503ee16326f1c4490965194e38786528bb31b542ec8de18ce20d226efc1f1006937762ca85c29bb707441a44dd98966375e356870f0d9d19562d185c28bab19541a485d50cd9375638c871b0ca1374e1708daf8b5636bc32a47018e021612357c7050d5d1ade35b871b0c3518362ec860c9ba31aac6e7c71b0d6d373618e831f05b609326e5c61f1b931c1432a4dc78542093222bc5a30b7e159438c871b0de1113622680c708ad37162ca833305d5370e00d8031073137060f781ed064136fe18e8321011e07b4151824c88f311f423c812080f7019c03d4dbd822604b26cec3851b3936ee048842f070a0f6a6dcc327064136de06380d703b536d634286038dde180a6d9c3ab09e216326d8c0cd01a600d26d7c7050e2107c60f781f10b1936b621c80da8d8703ec6d241e38e0e1b0a0eec1e3018607726d5c42b08a936a616680d503bd369e03380fd00f1369603380789b4704041b082cc9b43112c33f87070d41367e14f85529b3b024421783d29b2b02441bf8d949b3710a46ccc06d06fa0eaa6cbc06708520eaa03bc06701fe01da6cac3f1084e0f4a6c9c5ab068e1c34387866a9b23127c19785b89b1f0cb46c6c49f0b71362e2d586b71b131c6c3854d878b4e14a41e3851e9b0b169c298825d1b0716ac32386f90e2536062d383c7091535fe38d87189afb161c2838503055208726bdc52f057215b26bcc52d07cd35de15c852f04b9) (q (ReplayFast.packedGroup 6 0x7cc10f4f6f85363dba7bbc055015d096e2c886530dae096c1724de78b4614ac2a28de69eeb07e40fd858c9ee71ae436784b49ee3021c14285fa9edf07ac10f43cd88360dec1d28e6707993db6080836105893dae20f837b09d20e927b4c4e907453d9e1ea83db09363c127b2c089083a1a3a7b1c2391a113d8614981b50d053d7e07180ed15893d762c985c09eb704040dd80da9eb304047abc1bd01b53d561f083df17353d4e15c8d929ea306ec0f04f4f820603d45d04e6f9cde0e8a7a6c03707c202627a5c483079117be12985ee9e93015c09945ef812e17bc1204f47835604340a94f458daa1c4a7a1c08f0546036a7a0c2a704393cce084810d17153cb614e83409e57016c01a4f25885e3d02790c51d0662325611f831a991b1afc39186bd0dc614f428d85750b7d09c613882cf81ee02ba163c2cf018a0b1a554cdc90cd92a761b6818f0b71209619c82d50635208624f80a9033d20566bf85be901714fc22bc44908ad200e25a86d50e451fce357871e826f171c2dc4131826e006c098477f8a7a17023a4cf330dd6188c041877f0e9202140bb81cd10291e7e30e86ce8eff1dfc40588031e2a04a43cf477f865220543bf8821010a020c0af8a9d104a168c04480871e423c923e9c2a306811dfe24e87d30b721dfc79747d39e5a20523bfc8250112021c40a87d30efe02a43f9852d1e551f4e2e387d3104a168c04180870a5e0ae412f86490b56163c4014821904a168c0428089010e060c41085271e4614f437586e30d3e3bd43f98c8d079e152c5548710991b323464a82a50a993d061c283aa9e7f14d42dc4f3d8b221c4279dc7110bae15b279cc2d30cb60b7a79bc6b30e253cce4128089010e3cca79ac4a309693cce4108f238a4e3c8a798c52d1de93cbe0af819c8a3f14ac38586db0a3d3cb64128089010e149429987f31e57208477a8f1f1e453ca638886e30a413c9e2c384d709aa016c1c083989e4b1c2c36d88211e4714f428f4f218a4e208278dc49d1e353c7e36d86989e3b1b3c2594f1b82be124a78cc4c300693c5e25184889e2b02140448ef11e27116c788c6bb1e1f1abc2344f0d89363a12785c1d109713c26222852d07d53b562618ed49e0f057c782c45d09253c0e19385b89e030ae412f4eff825605e277ec6e30e213bee6e78ef09df31a7435e4ef783da093277ac089010611141f54ef3810a020c0e781769de3116c2454eef8d3a1882647c0630d0e385c6fb868300160842637c08b01ea036a623c01b0411311662281ab18dd31166238c450366323a623c1b1035a06d46234c6f835e06b46374eed8bd21a0273bc39f1cdf39bc0394db5837a040c73b470980c21c246da813c9dd70a241a283349dd300f40748239077a01ca773c5fb06e20cd2772c42d0a9d3b8e08b81969dc312ac22e84909dbf14dc2064edd818e03142a84edb81fa01fa76cc1bf02853b5e2c681f11dab130401a4ed381ca010c1f2809a9da306e41ab81e09d9f16f42b44ecd89f61632765c18b00a204da764c0fd00f93b1e02481949d8b0e241c3858c9d871a241ce4e01810e0a3c7004ec186ce0d7c2dc4ebf88520eaa75ec10505993aee20b868e86b70d6c2dc4eb9803636922fcc0690bf13ade1ab829d1c5d18ae2f082038c56080a75ac1ad02a53ace14e81c71cf136b60e38dac9d630ddc1ce4eaf80b60e62746c1c500d23a32756c4391d313aae17d858c9b5b0aac6d64ea987ca0262753c2df0ca619ac1a34ea589ea154a751c37d07313a8634785fd0bbe1a24039800707393a7e31b868907413a766e082089d37059c09a4e998556154a30ac1530c2a091a74bc5e300e53a5621b8d989d270ddc1cf4e91838a37ea73dc6730b5509ee21b80da84ef09ec2da82769ceb1a84225427380a603d413981910155396607c8401015d395608181da9ca316ac721c67306910e0e1c183810b1909d60298275080e02ba720c1af0d1d384e15583409c131b54259464d850e089c071804104ae19326f8c103089d377634f87129b6718cc301813c8c03180409e4da9821a04f2326c0830c9935e60418e748dff018c37f471b80c638222e1c5a30b8518b6070862c8e2f01b46d94715811239022e4c0650b911c3e0448e4289531094254470d85263962384c41d1c251c1e0808da880f301b403c470580da39ea381c4151ca11c060418e548df3168c6ee407380be01ca291c5a50a45147e2d2851e8a431694290451d8b4a147228dc5a50a3512262d38488890b169c2424153810a054a107c063041d026e041809a8487021c1214155810a05520abc08502ad0e8603283a0873f01941cf40978106025a1e5c08907950e76032839c874b01941d243a380ca0e8a109c0630425085e03182168423018c108421580c6085209ec06102790f2604483c88133020c04c409d81060272377c4451af10b8e2c882e285c3164417042e58b220b92236c58f08d911ae2c7846a88d3163c23442df8b220b7a123c087048d0f3604483cc8b7f168c2df448b8b4e122a243c5a7090d119e2c784668b83168c2e045c58b461712122c08704891ba638287008dbf1c1436f468b8e0a1a2a32fc7050cbd182e382860a8daf1c3c38646458e1e191230ec70f0c39005638180148d1f1c1c6f846758e0e1a3a339c6750ce5196e33a865a8c9319d432446258cea189236ac6d70da9) (ReplayFast.packedGroup 6 0x30c616a83048f771d5c61887ba989301b40338b5507662d72618c0cf0182078403680670046005c0998c4918621dac61b814515d20ecc5714c498046005c09980cf0182078480a87db0f1231243b04c818026001473b4c498252400261bc06d00d2019c58183b315f530c60368069077e0ed463d8149198d1dae036806716420ecc58d475780d601a43ab859f0ed60ce41834c2f80ce2d4a573c06900ce30ba3b5c7570f761dac5734bdf876a0eec69c476b989232043b54ae78eae167c573806b00d2008c00b8c59028e04cc6084bdd8bbe19fc1ce4ae780d6019c59b47659dda02623abc7570ebb0c2c7db47578b8e1eec0338023002e2f742d0875d076a0ecc5738757026630c43b24ae79fe2019c3ae83b300d60ed45738b408ebb01b4033875d16f21454033806d0046005c3ab81330eca04a4571475d80da01ac03483bf00e2344c3ae8c7a97bb1eac5ee806b00d2008c00b87db0f1204cc0948c3717bd2f76035806900ce008c00b8fb70fb61d843c48133025230dc60b8adb04720524607836117b930de3b0820d186d32a6094846c990311243b04c7985a63a9a634c66b18bb0aec1a74c498a2e3124573c44915cd312628b8ff89603382437d4ae78f6e083440947bb80d2019c3dd8ae7163e2c045bb8c2f97c630bc56f806900ce31060a28af6985f01a45f18067162d2f8e617814902962f8a617cbf7028e3122580c0d30f762b9c0608b1f16ee11545804b3f9b66085a580c59f00d2019c59f8b01163a300657f814515c92dde011801702652c060368c2f199633147ff8b0095cf034c06784af16ee2b9c2cf859d1fda2cfc786806d00d6009c00b8399180230bc6658cc5195233042738c379fe21f92617c06d00d205248079014980301b40338b1d17062dd45b683af20292dde06780c10046005c0f08fed167e2ddc0998c2496ef01a40338b5916c7051c6334b3f8b3e0c2c804900b201a1d8258fc0cf0182078419681da8f771eec7f68d4a95cf034c06084551fe51eee036806908fe161c035859f0a0e1eec5738b3e96030edc3b04ae78046005c0998ae718ba051c0a48c0095cf01a40338b0115ce2c7a3ddcb3f019e030403680670046005c0f08355061604cc6178b77170a2d8c3dd4c2f80da31740a38c2f188230dc17487bb89ce1eea62ec06d00d2320463c83b704621d82573c14515cd2d8e034806716020ba45b14c1596b631a40a38c26967f01ac03480670046005c59f8c5d028e04cc60a4d119ace347c68884e31a41359e8128d6709ca35a2812c4e709d235d2811c5932045205640a86cca03b407432a502389661b346bf90218a7e16fa80fc5bf203b3824391501b86661be480cc3470ce61c9280bc227169d20861978820a02b1f8c0e887c0a02705240a58be4998333041de8ccaa0233724368500f98ee0edc63f500d8eae01b401180170eca04cc0948c35076e30f2805c06d00d6019c5ba8b83167a139c7f8876c986304a4574475d86161d742cf8023002e05240a382e90266300c1aa8c30a01301b403580671fe240245ba8b83167a139c28a87e4a01301ac03480710f561f941068d1b18b608e40a48cf906c23ffa589cb13045e2c52803c0d101820b32802c23104723292801c49d0b714006035806718062fc41188ad69fff01ac0338b1d195208c46654ffd829232ca7fdc22d045233627fcc7ab041a1f927fbc6ff1feb004c1d24ff380d2019c6338b59029232d27f8c06d00d63fbe25f85069fdb034c06084549dd7069c7754feb850e1bfa2e4c5c904213fa616a8fd9864e0c72741c0e5035e05b42418ea91d063f627f3c29504213a5e2258e970d493f96027807a9fc736c41d54fe1886e0eaa7efccaf045a32aa7eec0d7018e0782365c0c70d953f6e1bf83d29fb3042c0b681548c2f379410e45ef84a6185c0a98003001e17ba30bc6171c0e19042f68241000a025a6c6c3291b193f5e24181568bdf0a142f74da9835636a27eac45f071a16327e9c28d042d3f460d8813c9dc3126c1e78ee09f9f10cc1c683d49f9b1b8c35e4825864a20927e5c06b043e00ac06d46b78d6e05da7e4c04b00f53f1e2bb85791f293f160dd8f42991b149c2518c8d0afe15dc28d8fc39bea16fa646c4a30a4e32347e043ef8e221a741f74fc189461212377cddd0ddd3efe29d84bd0a353ef61998348816301540584fbb86d60ab42b34fb9966e33fc1d88d009f6f171c2d04d298af611a2630cc6119ea0ba46944fb58b2e12f437e4fb3888615927d8c091011a127424a4faf805608727d6cf4509693eae79b8f969f5335fc2e04fa7824611aa7d2c13303393e8e24f840a9f430e3c26c4f9f82d605b425c83e508d93e76045808f0a6a09f27cdc2d3024a0b825dbc2d305c12ece0478bb3176e05ac0b68bf2976f2ecc045808f172605a45db4f99878e146a5fcc12905c21e567c88f968e7f04a47cb47338e66049c09287948e671ccc094873e97bb2fc456b8bdd05d208b45fc835317e93e5e22d84689f2b11a47c9c2e11f23196c35a4f8f811600a400c808d026606527c6c01900560822277c4ef0b19321638885d70ac92fa637b87109767022c047808d176632140b78be89f1709f47c4c0cb017e0b327c3c4bf0b193e1677e851c9f0711542054f818946121a7bfc0cb017e0b227bec5d70e213c3e78785cc9ef73cdc2334f798542))) (q (q (ReplayFast.packedGroup 6 0x359e0e38e129aab12747834cc1822e3b6203cc0fd00f11c0606f8700831313cc0c44c81985e02bc00e801f049a03641ea4c7b89d21722639c57f0915318e0af849498b7057c62bc4930b160c82617c0c5018e093401983d48f4710e415280da8c87372c170451f8c8630bc28f87a30a4a3bd440d4c498b461c4261cc5a30b4e2042617c69d0a3e164429287110b4620a23c2c6af1951147e29287a30a3e02240438c2f1e461e1261bc1eb04391e1629a8784985f14942d285911df9147e2d285910112021c28f80890106021c6c1825f0ab62f1e388869d07d51e8e2c885250112021c29987f70b4a3bf479187f88eb30b5418046438c8614d43bb82b70eb1190e3d185350eee14940448083010e097c32186db1e461e9a5d8c6f30acd2d8e14d822296a307ac1104b1f801a0e72109cc8104252c362c4850695ff03a42e44afd8b160c1257dc3551ea12be61bb83a0857f094415f4af7886639fa2e4cc810b912bce21c81c7095d2bc60f48fd295df015c09a4aed8a5e250a575c3b516952b063ce8a4f0a7629423cec53f0a7a29323b5c4bf0a051d0e07e82cc8c9b0c841318dbe8c1f131c01a43c986f20f7c1e445cb86820c94190458189ea3f822a6c1f31b8d152e07d807c887f10c46b34365822e37ca1b1c1c506810d6e2a580d90a990c4629f85c10e3e197c36f82eb0b0213b20c4c5871bca0a6c10f405d9c2e0e72023c2d30df901162748fe6802f01a4033876b008e10fc022818900ba034c0608027002e0c4406980c108aa0ed41b1835b00d21e74627840706ca16e21b1c0cf018201a424f8fed03b6313a1adc0d3018211541db83b500d2033c060806b0f3a316c6278c7f1762134c68f81db1872315c1a181670c9a318a0c4c36302960622188c44f07321e720c8c49f033d0626033876b00d2011c02ecfed15fe167c61b40458ed610fc06980c1008a0e3c1d88455200d011658f806900ce1dac21f836301a603040c88aed15f2011457f844f1d120f741f88ac115fa00fc0b7841b06f62c342f3860f0cea0f24240902515d6042c0d18152808b019c3b5806900d62bc4023843f06c6105461b844901de134c577804503ce0c4457a828706b62b040c4805d15d60cbc0b4874286b711241b1816f04ae3fe457d43118b6e16d41ad4191963e01a409183b51fda2bda055c16f18f5017618880c100d2019c02e8017031202bc0558aeb07f606440858afd15da0dec0d185ca862301a40338087010a2bcc1888aea95ef404c627479d80d2401c1d883b518e51dae1b181470ed60d8c023843f00ce167c3ab902d094210ec814900f0f391dae023859f0ed5200622d84668ed71dac21f8363028e3fc43cec06b00ce2bdc3ce84e71fda2cf23cec80102521e7257bc0671fda2e0a573c6cf09711dae1b181450ed52b3e0f3900a8ed710fc1da80470ed6033c0608027002e076c58f836507321eee24f8e8486cb0d9468f476b8b3e1daa394cf4509710fe60418089178d09ce1a784b902131b54338404786c6019c21f8069008e2bdc1da8fed16c5011e1b18147008e019c21f8c2f075a3fb45ac404786c6048c3dd806b00ce0d8c0a38b371fda2d645a88b2903ce011c013801707320d8c0a383dd0e5204240918ae7087e033c060806700ba076c0b3849f04e6101c1fc8acf16ae039404c837b1c912d461b1814709a63122139c06b00ce0d8c0a38b3702462b9c0348b1f16a216e2023c06b00ce0d8c0a38b3702462b9c06780c100d200fc0238045159e2d4c5948d5504e63a2413a85b916b207845a8c359060e2d441748cc09d13034c0608e889aab009c00b8405073131de2698ce4887f0d8c034806d18ee31940a3843e98ef0d8c21f8fed0b3e31da63dc257012d31de0a3806d00d231dc1df8c7a96c30ae41a74b4b96960eec1de8d649697354c1df8d5495f711243a141898182005c0c48327015510fe036806706c601a45aa8afb087e051458d4b0d82de038404c443f80da019c0348afb021210fc7f68b74887f347c033806d00d22bec1aa8b61036201ac59c836116960a1c174902f01e210fc705870d01062c340bf8ad0a05f033c06081da9d07011c741502d9dda2dc41d68b82a01f01b40358506a00f01a40338af9075a2bfa776c3b31dd93fce12b809a9ad312fc26a43638046005c09983629a4305245c64c399ad20d6a1b1d02d1872403c7f983b70b3e34821add00706c60d6a690c0d3018234827f9c0671fe540b661c900f00ce0ed41d9859f15d130e6807806d1fda2ddc61a806d00ce2b8c1df859f187140ae0f3820ea05301b4034858708fd409e29f83331eb940960678023202f0ca40b250158cb60b92807cfed201d2fae2418beaa01f403c5bb8c24a01f405403383b5201d40560368b771841403e5bb8adea01b07a437f4635851a18d2805c2271fd540260af900185aa0c727ffc22919c93fe6197877c9fe73fb45724eed875e2db2753c6d11cef182c0a74e09897e135a6d9d017168135a606880c10a6a0b226b3c48f095d18b6042862c9a43115461e4d1f819e03040f04c4d876234f25fecc4d028e2ff2582c5370152103a562c37b07912b0e5618ac502da2c12561c16f02d22b0a3ddc0cf01820784573472980ce020c0448729159e0fec5ab47578eae1eec2cf8d13819e0304011801703c204cc5734cc597be2d52660c4490f6d) (ReplayFast.packedGroup 6 0x111404a83eb0d361a743578d290e21255686489431506296443e85a3088a02545e3474d9dae3c4c82b849b0a661d3457690dd0a5e35a41ad89550a7e4254420812b1246073c09881dd18091d36789849b0a663b5c82b90070e9a4254447812b0936164451481cf211604c40ee8aa08e9b3c4c24d8533212a3b5c82b8f130122126c84385910b461b5c37987130c461c2c6bf8e270e9a3c140a890c49f4b14fc42dc2b90ad11d362998d6909361d344208865111a0ae429f845d0ad2159c835843b0a1a216c20784dd05aa3e92803c5330936164454185a30e26188c80390cfa12a284a803cf0502a221f47138fbe9daf3c4c82b859101220f1453d8951152a222429785a30e261a7c76b8a67012a0fac7d5c44314913b5e2c889510a5e168c36b86f30b9a3724095849b0a66421c6b48a910a7e433c29989510a5e206415c8bb70ad2159c4f4843b0a1a0b5420784d509ba014c2c38ed69e27415c6dd90db078a3eac86e8aed0a5e21040958f129f5714cc86f8dbb0b220f147d590d9104a4384547888513c6168c80350e18b22169c869c45b21a5436654190d51ad20d6a7d5c59121c235a486c888f151e04ac2d38faaa1c32a0c6b490d8a1bf164453d8a8712a222242d3845b0a5e04ac78750579aaa36ec82b90db87ae0f6406b904aa1ab168c2c885dd20be435a82bd0d5065214cc24f85b921b62bb482b90dd8a5e256282bcd69078a14bc4a5905712a9436e2e38591078a35a486c8a8f12b228a454b85a70dae1bcc528902f0a1e35ea86cc5910b461c2c36b8d7f1b9e1bcc86b8d8b208e2a2c50d853f057215a42248a42a1af29d48638a7ea1ab164453d8a8712a2169c22d852f21a717343579060a1a321d444785a30ddd433e84a8a20a19b095c17250cb840223e254fc6ef012a2a7a864c52d0a5e24ea863c4a3204143160e681748bab04940e585d4a187128c6e350c180e2053a85fc54d063542f60a88dcca1770c8418e82a3049942e622084b2a16f0cc418f464385a604943218178a16b254c10088fa9bc3188c6f050b385aa0cf418d4fbd839e3ef279cc5911e71424e1998d929beb15148498df51eb942c616a858ca06340c412650af85aa0c8a856d0931bea42aa6c5c5a30b1e252c6c58950a063130c81850a39b9e1b6c85150ab8a8a164c2df50a98722429e22d8f7a9e27252c7898950a14b16f46c950a3a126268482389a69f273e4c236482585aa209419c830b0a9a0c02850c30b0601427e0ff8f1989ba135c1cb8f189f8b406483543cf83a21ca204fc3290936421c1e7815f18b6124c2c3858b1b7e0c7426d82a307f60e5c126819b013e00947e2509d8b1236fa719c6731c6539de73b866c9f4b014c76b4f7b8b1e3dea04fc09f1f49422e84585aaa13726ac2a289a6a1330b4c16f4c5b893a0ca462d5015a02a16aa84bc7110dc6424a84ac325026d424e25e85450a352416295852912093ce679c85aa87db0254389869f07d9423e0e78e5085c7423c17145d586661752848c12b0e26421417086b3211f160c235508d83fe0b7a5f6cbed180a05ac5d3508b8c4a42267df81511e09421e23281630925421632c865b0d6616ac2bd846a9ebf04ac7af846a9e6f3cdc2365067a0ce26c2841c385085e0f52721ce430e4942064ea833314ed41fe2d18728a0fb0f6c213840ea0f70734394507981ae0d0283bc32b026d1f0600b87c0a0eb1ae478e50738062007c0995071941a28546468a0ea0df112428a8564a0db0b4c1714c7382520b82013c02718e541ae2ca83330b813ca6778812302a20672639c0d307b515ce63985710ae614847e6848a98e71c2c7948dcf18e507b60fd81ed09ad41564ca9055133541a60df811702c9419e19989669ec3194c3568f60a0cb160c2345063820611522eac5d5176d418609484689e273c4c8235055a0aa267282fc5170ed535a628b8d68a0bb3cdc2354d8b9b16411a374c15106621ba41688fd8a0b71b943798564a0b3167c58b50578946411c7109020a0a7145c82950218b264082829c75d20a541566468996a0a708742845051889230f2512c53f1449413e29f8a7ea09b3724172504b871600c423f8fd505aa050a824c4a3089235c2823c45b1f8140e60959038a08b00d4821c2dd208311842c64dd188b63bc46e88466a07f118409f847ea07b04fc81dc461024140e60e78bb715520d3a81bcd7f1b8d39ee6e786cc869739ec1a5503581aa0782819c53b1501148e25e85450a4540c60f684daa05f112452850078256401a816cf230a7a1b8c39085c0a04b0e5c10384da983b307461585bd184d403e29f8f5ca01706dc06d50078b9a37245db5005872e103a794c5a51e513fe600b87889fe70aec79d4fe785320b327efcc2517ee12c46134fd788da3e441724fd3802e1f6a7dfc1cf02e91e7e0e784b90f3e05d27b4c6e31d093d862348f5f8b060b827adc5a30b4a26c274bc0eb1d2d17be14485ee9c0306b47004f5188663d9a055c0ed01553d168028fde9e0f018c7b0470983661c2219bc28f066d2bae21d8aea9da304047684efd80823fca776c3b71dd9323629e8c8c9deb06bc7eb4ed988463da2754c0e51d51318e14e8f5a84830a3c120470f88361c3a254c1b5095110fe24e8c628793104c1e441c3838610fa582c49f16093a2614f8da29d0b149c7df4e4981d23d7a6e3c3330df1)) (q (ReplayFast.packedGroup 6 0x175c2b3851511dd444629990b108b2443e26a910d871e442e094846a9e431bcc37886e51afe16fc2e285751e4144262b38a370a2a239a883c53d0b2a16fa640c44518af1b5c367815f093a0ca439484b3039212840cd8c5719021252882c43107a940c6190831d054640c2881c5a50dad440618f823f0a3943fe389870b0d7e35fc36d8a04a1fb0b4c6e950fb923e43d450c50f9926a43d452f50f7897e1362824c329209143d66f38545097a3c82879c3311f3d43c60e8834ea1df116c1c8844107ce20041e386ad21123c721f3c3910882119c1f390ed8d3a1ac2499c9330a6214a44a1493394b214ac49950eb920a0ca422d90eb111a11a40a8838f0246412684f8dbf2176136c00e85b3015d24164829049121943ae7c08ef113260f1c4d850e987222232873c989132a41564cd83c720a943961c88ca8815f06640ce80f5015d360622d8d80a1c714f42b25031a062093486fc01d00660e6286ec5a70b4a2a1a86dc9f70722280a86cd09f1b7e135a1a5c5a506953e0622d8f80a1af435c294852b126d435e533853112a1435653483911495434626184c1203d433e530839114853706194909f0a66135426b83951b82407a865c5070a0a0ea42a840a5893e14cc00f80a5072e1032864c53d20dd2bb62938aeca17b0adc12e42db9c6e082416d831a8623165418850b7a1ae2a0a058c1c3016141d60ad815902be023426184c11b6241d480f509f8b12130c85d507186520c7418f909f05b641c2829c13320a5429e15a834687db03241f6409f8a66027c21f4f838116024405f80cd1f05427e0468021208d07b60f69070a13b401c18d5071a0e2407a848c08d005642ea013c0c101a6009c22a8408a1171114224897aa11326c425189a289130f1c2445087897a14ec28e50838b4e16944d14e7b9212268c4b8897f13420ae4224853b1a6912262598e7b091141f62228564a0eb12bc814507181a2093282bc329217606640ce801d03ae02ba829c3291f7e0c740dd8198a09314c44c85047863a0c7c0479006a03f0ca4803803502b642ea803c2db05ba00d2800c1e10335374e2c88dd29f8311246bd4fbf8332067407a81e0881b41f42064f9f9b1625445438a210572169c6c94f698e16373c6c04f378a7a165480f4f2986fe0f52789c2db0986163276bc3c719193b3e76785290a5624f2767c9590a6229ba72dc52721b9373625e85451e423d726ddc5270a5e252a6c5c5272191361e80c85c09a53080416f4a058a7a0f1c6c383eb0a3608fc198857f063e05446c0493b940a41ac4e6478389aa427426e469fa1960b7a1f6c0d5038e3732058c0b1078a35541f6893f128232344a243ed816214ac2d28591078a36ec3c1869f0e221b8c74283ed15011a7e6dd852b065216942c883c50b8614f449d8a9f141a171c4aa869f07ae00cc06c843320a61c447b48a72953f275415c90811f8924ee6dd82d5104a28341f68a7312763f5434f49558a6636323c1c52b065216441e28a7d0a7a1e0c299849f026e41c415c895513ae41ac199901892ab14cc1e28329093e04dc8388a7d1b7624ec53c83ed897e145c1f6493b85aa0ae4299853d004e36ec295832901220f147428df50dda1b9419886490de60c6c2b3903f1faa08fc286909f1aed1e0e29e8a710b4a02441e283d714aa0364388870b0dc635fc6e7851b07d615fc19890bd1b011d3628685668b8716943858dcf0e221b8c2518f171f8205442bf85770a42170c1fbc23f216d0fb682f8e5b0a0d0fae29e851b0aea17021a5c5a30b4e2a3a165c12303920662058c2cb07d60dfc1c78591078a0d2c86480b107aa109c1f6895521a20fdc4ac8a6f088a2a7a1fbc3c50b2243246c590d087db254454a888914ce168c1f6434b85960fac1bf838f01220f1429983f707e20e5c76b834b0e9a421c2978783006a0b6c261888f88ba16321a5c34b071e16441e2893b210e04d4694888f205e04ac5538f369a5316442d185cd0d5e0e3c713846c927734a42c885a312761c2c0958dcf208e22121a5c59112862bb4541887d1476168c22487130dae1b5437990cf0b4616440e782b906963b3c25b4ed78b2229ec4a88a95111214bc6c5c5a321211a6e100909885970fac1bf83c50d3e14cc04f869b05961d3657690dd0a5e24bc4a58449094641d482342cb86fe0f6c2198dbb0a6636343a685c7059534a6547888d8b4e429a165c37f07b610cc06380d91b760fc41e282cb20be30144468d8b12b130165148a1b13fa2894824488d87f60fc41c7859105722234091893b14a240bc54b8ab3178f143c79d493b8b463cda446c3290b2206440e4888d205e2acc394488d8b22168c43ac6d7108319ac1a7474da1aa2a0a34dc3eb06fe1a7c2c88a950b461a6a34fcd5507b11a6e4a8852f14f60ca41c783c50a660fdc1fd809f150e116c2e6870b0d5e373c794846a87d7415c2c883c51e263b5c3a690c912aa1a6c8648591078a168c2e687131b921a7c42088750256209444686ef07d60e44497488d976e274243ac87521a20e4443748418b22168c36b86f30e261b5434f86230b9a1abc6e49083078a2104095888d039e2edc7df908902f605442db8bc71f3e24ea5e3c591057202541a589d106624002446c92314120fae222809507d52106420886510ea0ae422285690a7214fc82f888c8d3725644478a6f0256) (ReplayFast.packedGroup 6 0x252c4a7c50f129d29c65418a6f14a242a45474a3f8b221c4c35f86d70e3a28947c08a611436290c4a589e3219e11041998f3907de095c6c94a2594ea284c86189da919b162c16e8497086222861ea801f026602ba3cec9b91b161e742d285170a1a097c2c886d70de62894466894f114128962d285911b161b5c379853d0aca111422489f3129e2492505ca5b14ee2a044f6c3c71d0927ae5058d81143924de49b89448fa70c843e9831c914324c445089e712ad27a67c0892921922262466c8cd13fe289c4f3c53b20dd253e15c8d7b0ace112456049378b4a1b5c37989371502285429d8818926f169438586db0dae1bcc87a853d1422206615c85668f3b0b1c28b850d04be16444dc8d8b089a1e746aa84a1129e206436b89368d3f42ec232869e929f168c8178a2912b20ae455949378de61c744a748198652057c84f82d5216240c485d8465099e007409990488f3b26e42268d8b0a2e143412f859106961b5c38e90b71032054449b86f311e61c743ce835b0f6e24ec2508333180924de19482d5206242ec2d9801d126d26e62cc8954929f23cc3dbc7b70b2a371c51285be8f6f40844f6479d8e3a1e744a5892312b2430c48c479d8e3a1bcc3db893b0b2a17045128fc10f3924ee4f190c713d924de19482d5217600bc829481986961b5c38986f30d7e2064479c7b712b120667c08a8b11e6290c3e7c53f20dd1ede8178d7b14511a7e00e905288133d2426c425f8b22097c2e3882512aa435c2048a9513d616942d5865b05a642d416f44098652102412f85c712aa1a7c2d190d7104a164436b87130e161c7435f86db0a7a1f3c50287b71aaa128440c47b78b46164438586db0e261afc36b871d147e1eda3e7c25f0b8e255434f85a30b22435c36b871d104a29544e69107094235544dc8a5c8d3f168c86b88250b2225444f482d30b56196c34f440b8d521bc212fc3290812427c2c8840b21ae097c5118a69152a254c2d286d70b5619ac379865b05721f3c40e880713d520761699099069e0b840ff81c90246135c2d981988f9f14346bd84431495097e20590d70812164419485a304be1d3436b87130e161c7435f86db0f9e3554250853d103316fc2e28575066244023e7c32921ae14f4403893b140a1f3a403d09f05aa1ff66df90bb21be13623dbca55140a29c23a6c5a321ae0ca428685170a7a1b5c389870b0de61c7435f86db0e9a355425090ab11ee287c4a782b50acd1d3629e8567100e24dc502894684bf168c20590d70652102484f859112a2299c51086d70b56173438e86490d5e0ae43a6825f1aaa12846e389e905aa0c7485d83312222171212fc95114420ae453d8a6721ae0ca484f8591150e116c3db823f1b0a097c0ff809309ae13642d9838f1f4e06723dbc59121e60c7a3a6c50d1f563cea205c4090b2220642d285270dae1bcc2058a23103a254c6e082b90a1a145c2b3846b8a762a4a205c591081220642d283290a4e1b5c38e840b013e12843ab87b72156370429e85170b7e16544f3440b865214cc20480a508161e0c86c8dc1072a0b54067c0cf01a20d04838440b814a10242c888190b4a0ca424f85330a4e1b5c379874d0b9a1abc2d586490e3a255484f85171d3a14f426d8d2f071e0e5422d846b20e2048c198819d1eba0fec50f840b129d1d3629387fd1282283c6e0853d05721d3240cc95110322a5451082b91b82168c297850d0a2e1b5c54886f30a7e159a6e0c49f0a660ca43c183971f063702403c2b922191ede84f845d21611026194815f21ba10242e3882512aa435c40387b7137228fe3be89de9373164486949178d5e1cfa3dbc5910dae1c4c385871d0d7e1b6c3db4807a1ba29ec4f4877d85a604a46e9440982be43740a885910652102486b86d70b9a1c4c38586f30e3a1abc35f86db0efa1edc403873f128e285c52e82b90a7a15a42218a3e900f29a46c08a888f6f29c452a8a0514f91df62c890dd21ae1c4c35f8a7b150e2a5422d8ef1090e28844a8859121ba435c2e686af150e299c15c845b0dae1bcc3be856907be442a3bec5bd1f3d10260af90dd0b22255488490a50a4e1b5c2d587130de61c7432486bf100e14f43be84090f6e1f3e50b906b13bd1ede29e859102be437419485330a4e1c4c35f85ab0c921b5c38e86f3014a05440468ef1078a1edc4dc87cf0b2a43442e084d706620b6a3dbc49f20d61edc48b90d108170ae420544098b22437438986bf0b9a1abc36b86f302a234bc22d8ef1078a1022403c15f014a127c2998151011a288c40e895315120ae48688ef1078a102c29d8519152635dc28b8e228efb0b54299815f014a127c85290dd0b22149c38586db0e261afc2e686af0b56192436b86f302a2023429e880708b63bc41e284090efa204c3e790d10816443615b88c68efb116c3be90d1221d204e29e849f065243d415c840b097e204c8684409893e14cc28685650876443420450a5893e057c05290dd02a202342c88a8712a2206454a8a2108b6434415c852f0dae16ac38986f30c921afc2458487078a4294205c52f0a6615a42b3843b0a1a102c26b809303fe0982888c5390a7e2a4428b821b0a0944260af90dd0b22250453d8a0f14fa2bb415c853d1efa4422697c947142e0ae428b859b058e0d6c6974807811a057c052880721a2251c50b82b912aa166488886b1147e)))) (q (q (ReplayFast.packedGroup 6 0x25541f681511b1602ba1f6c34b0b220fb44998a83147629d436b84a308823c721f6c34b0b220fb420485311d9e24bc7c083910d761abc40044098e16373c7c090e914a10fb61a585911b16433c3c285cc816307b4294834b008e171c4aa82e3015e05442c8834b008e171c4aa81ed0a521b5c379870b0db6373c6bf82e304be0ca422683ed088a02c42048a050a7a28d483788e4881328f453b83c71ada145447643ed8b2214a42e6870b1b9e360420484450dae1bcc4f4853d0ad20adc1f688d2881329141f6c3910f0907b602382e303da097a165c449145507b62e389550eba0d2c0f68a6f14b22744530859505a6362c22d85910dfa1c2c25d8dcf1f02054416541ed8b8e25543ae8d8b0696164438585ab0b9a35fc32d86af03da1cfc52d83ed13910b8e02385c712aa209412f85910652143428b844d05c6127409b84cf1aaa12842048d8b09c2169464044e19b16111462b85a3157a29441c88a82881316446c584090b4a1b5c38e8c57089228cc8558a2e881329bc5188a6b13a2165440543ef8daa1bea171c5c712aa145c2868d8b104a16441a586d70de61c7417183ef088a15b42b2853d0a7623f415b895687df16441a585cd0d5e1b5c38e86f3216e11142b290e515810b8e17183ef0892159429e853b14d90fbe5168a3313760fb6251910685c729bc51888e30f9e29aa16dc2bb113102be2c885ab0cb60ca484f87fd05a2374c16f812303fe135c26c85b3015e01540ce41ed926a272c84c820111bd033e2d2870b0db61b5c37980cf078e11147428d7b1e760aec44e40cf819e249449c89e71129033e15c8d7b0ace112429d8a2e808f0ca43ce8047093a057c6aa909f09420fb43ab8dc1019e1f4c2c582dd092e10c41ea801f06fe102405740cf82be0ca424e909f05aa1a7c858404786961e7412f8591008e033c25f84e105b6362c2d5865b03da0b8c4f2894d2132080447a42e3897e07b41a58d8b0b2216ac32d82e3078e1bbc1c784d903fe42644e3839113b90b8e2c885ab0cb6274c52d909908b607fc7d08f7a83db0d2c2c88d8b03da201c29e870b0db61b5c38e86f305c6247c4fb8a0321b611241f78f7b0ad215fc129851c85c741ac48a82e31395201e49f8a0d0a7a2a7a0f6c5911b161c4c35f86d70e3a0ca447985c3094605441e382cb220e2722067c04706961e7412f8591019e362c36b870b0de61b6c0f688071416203c2c88d8b0e261afc2d5865b0dae19ac194845b10b629b44ab8a2713de360415c8151213e207242dc5910e161b6c49d82d310b524ee38586db1f6a216e4f689d28ffb427c3fe48078b2207b41a58d8b0dae1c743798329100e24ec226885a9277278450c89378a7a41aa42dcd8b06b6151442d89f7140611142878d7290b741ac48a894f137d201e2e184a3078e42ac5038dc7139d07b619482d5100e05440f6480f94c62a344a68a1d088a14ec42d42e3888a216a0f6c34b1b161c2c36d86d70de60d6c22681ed05c62914546894d129e2872171d0f921f6111417189490f6714f442d42e38a8a43d46b9850f125107b61a58d8b0e261afc36b871d0de607b449b89eb1b0229b449e894f146507b62e184a31f020f1c8558a56819f011c3ce825f05c6029406781510a4e02341a58591004e0e3c40781ed148a2a344a68a1d08920ae45e341ed8696029406781510a4e0234013838f101e0e540ad81590a66164449d81ed0b12401c26b87b303fe3ce20f6c34b0b221c2c36d87130d7e1b5c3798533014a07b4194831b0682034478c81ff13d23ce487a89e0901f164436b87130de61c7435f880f111a2a0450a8945129e28f2407c4a31f0242ac29e89d920d62842171c0470f3a097c293832905aa4244013838f014a14cc1a5859113e2280453b880f21a20b8a500c2d5111a24da013c0a5093e14cc01390d109a924de5408a3d0a1e24da4f8c3290a660b5486c8151014a0d2c2c889f10e161b6c500907505c716442e686af0b56196c26b84d503fe0e3c09482e2940324fc87a8a7293e30ca416a909109461c4c3ab86bf21a2121c22c90b092b337ac1cc493b927e29cc50690811bcd23ce2e18f8109460f1c5008dc71391011e3ce825f008e12fc27082db1b160d2c53885911b1616ac32d86d70e3a19ac1948a25147e05441658a1b129623cc4f142cb8b22173435785ab0cb60ca422d84a3127616cc23482cb1f5924ee86c84d705a2423216dcff1097e0ca4299849f014a370426b84d51f0605641ca901f05b607ac709850489c3138425f90b105aa0ca479385ad0b4211bc28387b78a9a1e0e179831a89c30ca416a90911fe212fc29980a509ae13541ca901f05b607ac19e90ca808f0d2c2c88ab30f06362c36b85ab0e2619ac379871d0cb61afc85b87b7145225645378a97151e27c415c84450b2e116c2b6856909c2011a3dbc329180a24ec3db81511436252c84f88f3857220723dbc4a30f6d1e0e05280cf02a223cc5768e5b1b76128c7c08e210f6d033e29983290f0637041ca80ce95670d2c2c883291566362c40386d70e260544379871d0d7e42dc60290e1151d30166c58f8114c22a2c50d894b088a3e92559c32905aa14cc86c8151014a42444798aed1cb636ec2518f810eae1aec86886af09aa0e3c40048f386961b5c38986f30e3a1afc85b8ab31f02294454b850f11e52ace5458a1b1486) (q (ReplayFast.packedGroup 6 0x7cc27b821e9b8312040b24be189e61632537cbe114de2b7233ec145172d192e043828504a2192a2f8c67d0be1221e07f807c90c7221c0e8886290d321c443584a310d136fe25f8e1e9b7707cc150821c9b6331ac111811b01aa050a6c9c0fd1c55360602581329af703ec0f04d35801a004c37f4d2fa01e0aec80c4d2d86fe4412640c12708d90e362c38493092e0e348824af586621bcc7dd477f8efe0cc457a4aff8dc21c82471d05b0a351a5602d89f08c770a1c57f441f8a4e14b447142459bae119a121c5190516107c1f0824504a6001c00283cb0486190434a424587c2094c28c828b01e2026c2f3863b048931ce0c181648bef017c2fb4c6b9bca088262bc41b06f60e721a8c35906a216e2623c1b302792f860a5814917c131060748072980b0ca418e4be982562eda5f1c3b11ab92f1e0a3814516412ca6036806b00d2141c2c48308927b12fc036806b12792bd6156836a8fc7005c3f14abd8a022772055c03f015524ee054893a953b14dc8124a6381c63bf2484c49d1211210629a8a6284b70cb454e4259957a16a412c825b10812af636b85cd0cd63724866834e85830b0c16080da956701646e1812e953f0aec6c94a9780b20e62547c1031c312a0614f8f58940f02340458a0694eb279c8204935811a022c05f80c9126929c62c5830294df052c0a28af494db16241814a638986081426b4a61818a40d251fc19f033628f60888f48945b00d40ad9046944f2f8c58b8c4115bd2896046808f064128362d8819e94171d54038877a940f02fc064900093e302444f8490982ba2422332c665092910260618408940b016c26a4a0380863aa204fc58903de027a500c02f188d27c61bf803487a7239c1068a7887170e2c1e949ef854e087a19bc10b1d6a38e419b4939893a11940ae8939220a125a49cc49d1272124c1ea815d1b611d8600b894f0ec127b64f3858c929f253c5948ffb19a108ee100823a93d70ecc1df8b5493cf0b5c4f349e980aa39624e9c4710b19253e4e9894e93cf0b6401a49e1802e1d824eec2a9043d06660cc8fbe93a708cc1138b36939f2d74696822d1a11268623082d90b19263e65c8b5d029231aa4aec0a91f45255e15d88ae929f33d47fd8b489293016409949458cbe1c7a08ac113022a163249ec5170a0d23f647e8cf504622d220ccc1bd033124ee24f8ede92731274248493583c206523c2c78520d524ce1068dc4922b0aec80d490588862412484c465092524162968f3a91fb08bc11c8b3691e711242228a2c919b0aec5f448a187ea16e2446c0c501860d0242dc3330bba403a412c5a51ed1183e2c684c5898a183a40ec53d0a391916322866a902b38b422548138b12140a407c6750bcd202e323823f04b91bc67d486f0900f0ccc29e8fc490070b5485f875888d714f423547fd85a631ca32ac8030ca91f4e2bb84868e53111439447cf82521ece2e68dd30d5e41923cec6d70cd62d823ccc81509691e466e387859baa42623a6c1d104e5113e22783468dfb03ec0cf46bb9bb62aa417046ab897a165c29d869f841a13b2324cef11f9a146a13dc06d04f5170e154861689c30b4c5fc445782523e4a04fc4d500b60822013c02702be115c4aa809f09421d5c2cc8dc088af009c6aa832902be427c24e845d0956163424b82dd1141113e2eb866e8813035c22743ed8b1e0f3a1a5c2bb12350b8e15c82b71189011e2b386f3008e1bc20f6c1d11c6616aa067c2b70acd029622f858c808f1b946bf8dcc804f011c013850d0a2e02942e3882512aa362c22690e7019e26344d4899f135626041e3909b0886428c3788564819f033c8448991130a02c44d140cf9b160d6c067898b12fe269448489a1115a2584220853d056e083469a8b631a39033e067898721de264a067c53d0946033c877898f0b26115a067ced712f5029601389b9014902be15c8be8814b009c28b850d008e0ca405289a9132e26ac2c7874c814b11346c582c706b639ec057896d131226442c780ce804f0d2c02381ed07da127c05285331f06009c1ca82e3135626a44b9899712161e644cf85270b1e3704803870b0dae16ac0a88dcf0db61bcc3248ef1078a204a171c1ed07da0294299849f06523e0c0138395008e0b8c483899b12fa26744ca879112de2bb4224853d0572128c8038f210ad10b8e0f683ed0a66127c7c18027071e0d2c023858f0812268c4d2890912fe25c46dd844905c5102622d84670d56373c20484a31f021d5c0a88dc08813396c44643ed87da011c4c683ed008e26241f680471316163c1f681ed0696011c482899312da128c38587131afe373c3598dc721d60b544ae43ed83da011c19483dd069624141f689ab1352265c4cf858f21fd0fb61ee8905069602bc4d189a5121226544bf89710b1e1104171c6d70de61eca057d05507ba241487780af130907b602383290b8e255448281ed135626044c68997133e0e444d488010d621aac3718d7f1b9e28120f6c75d03da264c4ae897b1316264425184491e6d07b648281ed05c643bc82a42e3930e3b5c4c241ed932a25fc1c8844112fe22b4038844d0a2a35747f28b82815f0f1c2c7845b0b860f9c4c340478652011c2e38955015e057c24e8d5503da42ec82b825f803a00bc09941ed893a057c19488cc81630e442208dd9100102be0f6804705c6097c058834b0b8e) (ReplayFast.packedGroup 6 0x1772411cb8908fa2e8a3fac365172d1f565cb81978fea2e340cb81170faa2e2c5ca81af035a2e8c5cc835515f6359c7a788178ab62e9a3fac1a319822e2a3eaccc11716068c0d68b8d1732040457d47bd89d20ddc21183a48f0336a46ff8f468eeb429c5548d288ee311bc2c642558ee209541288bac8ee32ea41298c548edf279c181476b8ed620fc094883a8ed704940938906826b014409a476980b204d23afcca718b2052459b475590f604a4427474b91fa273a3a3cf4516262c8239bc129024e214a397c22b04622cc2242c45b1e221212395c72b03a20734416472b918e072c41a454f895e00ac06d423384661cbc2a7872b04661cbc2a78b268e5f08cc11a823704562cd2395c22f164519961da83ad16e118fe29488248bdf111425c42438256374a0cac1cb0e26188c0ba40e188b6049c234402b819a0324048808d0cc90086121802d005200640158fe3017e038400c80c900420784045808d032a00a409942ed8b5e16c450340e1803200a40978021019202fc0ef80cb0116023c015850d0e661cdc07085a10b5a16c41668ac30e5d038601080bf01960b34010830d003200a409787330e6e02fc6d280c903be090c048808b011e00ac046872f041238cc31f847708de11cc7c382d105da0bbc3958c450e8e2b5456b8add01c22b842f78abe8e8f08c411c8c0e8e5f006405f8da50116023c13b872f141617447364737819202fc0ef808f17662fcc39b81d10e8d1cbe047808b04ee023456a8ad7104e37e455f4021805a090c0658021017e02440148019011e00ac046850d0eba3edc1928da5043a0c84823846f08e60b441aa8353093204cc7c788230e660824395854f15b208d456e472b8eb61d9c5fc87688ba309541298c088b9714dc6c842c58a5e3d4a12cc50d076e2d2a121c243019602fc2e5872b04b20b347ce425984b21cbc2e580bf01960b1411b823900be024404580810032023c015808d04121d2c66c8cdf191233745e08cd7043e0bdc179841b06f60edc06f84df18aa336c1cf81ab051e1742395c2590e5e172c28685b10b422b1c047808d0e960bcc85742598e5e0b9c2e580cb019202fc048808b00520064046850d0ebe1dac3b782f305da1d6c2c88a2506522b1c395812d03b21dd41628755039604945d985a304b238aa3b7c5a10b622b2a3b5c72f011a023c857472f8b960c34397474b819602fc00c802b058a08242a7472f8192032c2e5850d06821684010802d003202342d890468b97008406480cd017e032c286875d1c3e022c0148019011e00ac0468b250b962c347db835306aa15547c7812d104608242a787710eea1dbc3ad872b0a8a04945f6454f846208e411b8cce84871dac3de874b0a1a39243ae80cd0196153c015821f019202fc04580290032023c12184531c66127c0ef8209026a209c397878088a714cc7c142438056032c10f80cd017e114c121876f0faa205c3fa82bb088a2d32121c24315922d0a565c2d51449090e0478acb0122343404584e509c6090a565cacb09ca138c6784acb9a4a139c6794ac989ce2dea3dec7bd0e952b1e047808d05aa36e23dec0cb017e14343ae82cc8ed714343de876a958709f410447bd819a032c2a8474b8e962b1c7bf472f8116023c04687bd1586139c5a38b2b0e5e2b8a561c08b011e02345998b2315b61cbe12a8ac30e5d2b1e3a5850d158e2d141a98fb6958f3e243a5ce490e95208e045808f0a6a3a723decad109ce2b223a5cac70f7a033406580c90116023428683411d32208c5b98b3b1f6e0d543b78f8f045e1d2c5668b0702d62c52563c7bd019600ac286821d01960324047808d161a172a413c08b011e2b2c4138ac704a22b32413c25304aa2c9a3dece49164a14343de8ea910461f523dece491d9e1ef4411c0cb019a155401582251d6a3a123dec0cb019a155441387bd104614f41998b669d9f0334065855120bd3ad62738b3a9d5302fc01080c9019a032c70f85510a113a76193827c9cdb022c0478b93171e09445ca4e49817e00646d24b3b819603342a980cb005608940488b3b011e39245a184e310453926599851916852c96047808d16492d16047808d064e0c7a592c325063d17be0b585ee95a739b477a40e18192022c0708acd1c9203c46c48ad281c3038c07280e1169a362458a4acb95962c9412b8b449d0b2dec2728b3896e7023c5a3809116e62dec28c905f104539ee2998f189cb714cc26a4db3864e36cc125909c9b6700d40b190469a2b0c642c64d0f9cc2141267dc1e7050e084267bc01304211a7e2cb869e847718e411d46518d521942671c24b1b71334e2d385cc978b14d426b4b2f81f6076a53aca7500692a0621c8a80846708cc6d98b2e846708cc116822919c508ce669823319f5090e6878d1519ee090c5e24e598576225a0e9c4b103a538e62388616804b00cc0158025003a0ca484e4e338b6616dc13e4d6388723852101c2030c5d31ee29984dc842b0a4c10a45dd884631ea28dc0df00e50fae2d285271ac61b8c28d83eb0ae217726b1c7210e2215bc2e047d3894635fc6e787d30b7d15ce2d285729a2f163c36b4d0d9ac634342718d169ac7139c2728d629c572e545c88b8b171a2e745cf80631bde068c076841b1bee3dc2711c01f1b4938862978f3a9c3f3ebc06d4e139bca087a6f5c037012d379e08681549bab))) (q (q (ReplayFast.packedGroup 6 0x2e9c3418e17018e041c00d8b9f1dea2e8c21a842b173a2e842748e4f08fb369455f4479820e12a20abc1171716041c23c847d1c0e055c254c43908662e8c77a8b9e82af11f470384790952045c5c58331051a2e4408d8119005200bc56984df1d9a13bc5ce8ba515b21bfc0d68015020e00c44278157083612041ed8b9e95b307041178231172a2c4c55f4ad38aa611e223ec4790952045c5c581ad051a2e4403180850236046400a80311bfa2b4c5d18ad9082a11f45ce4ad98062046408d8479022e2e2c0d68085002a0a345c88063095237f401480230382104406d8ad3174618cc198802f174239e407f8b95157e08b42a984df0c6a1bfa569c421173a3b347f044a9804600a40e080dd10a6036c2168ba088f3045c5c5828d1722008c01481c1174e11e406e885301b62e84214842b084e2e745d18b9f090612a237fc709172512a67b58c09095111e65d38117171606b41468b9100c6021400a84790d06385c23b8b9d09d21ef476c83a51736004c37f8fe500e22afa23cc119022e10942118ba308f22e72384cfd904990a364e7828c8c9b02dc5d3842309be02142c684f3174a0edc3ea85ce8c332e847a780ff0a9b2cc45c644fd805e087a146c02f0439005600a8283005e087400a828d174e0a5c30343c9876a2b6455f430f8e122e22146c0290506008c00a8031003600bc8038461043e02de27e858c816b3f642a68322802b0a0c5c88295174e15445c88295174e10cc5cf8437173a0dec21c8ba300462b4c5d0828d17260a1c5ca8293173202dc05a81070062006c0149007062e0c3c5c584831dea184c30c869707922e6c3268b8f03ce005401d8edb157d2b4e14a8ba7038210b4571436589420d946f98b8b020e11dc5ce83b5188e2e7c5698c56988f37cc01882f506ca0a0c6238b9506a60d8a623c28b1ea22e9a3fac1b3035e06d45c48b8b0fea2e62620c419052e1a0a03cc22d1881006621b81c1053e2c4c00c8078976712042524af189ce167c5d24abd820a01f2386c29f1c3119de5ca8ba50ab22e9a2f9cdf715e1070664481c11c962e843868b9d01ae0eec1df8b9b174a366427a8bb3174d07067258ba10382105c5d1870d03cb11cc5ce41c19c962e8442986770be62afc0e08e4b1742214c0f28b910342030c7088ec9171e2b3c5ca41c19c962e8442981e51722021405a8b8b037e07045c4800b173117ce55e8b8d0be602145c581bf04a117ce7258ba110a619dc0f28b910342333c5d28231188e17ca667c59f172d2af67258ba110a619dc0f28b910342152c0db81bb157e2e2c5cc8085052617cc1168b9717662e547448ba690a703ac0778abc8cef137c33b8abf0e1a2e7406b80c31c460eaa33bc4df0e1a2e747258ba103ca2e4403181a101ae214c1d58f2506ea0df45cf8b9b01123d5401e867690a707946238b908e1b07945c8870d171207145cc8293034206fc5c580851c962e840dc8b8d01de018c4298abf076a10543418e1701ae03546674cd7875a3ac2667c3a31db2137c2a98ba68e1b1c345c6814919111c367258ba1082a07945c8854b036e06ec55f8b8b173203ac3864c8990a62afa623c293188e2e6262ac477171111465cd83f108a1311e0dd81c504a22e32607c0ed01d22af65c6854b157d07960f280d5181e2e5a0f2c1e510a7030c03e460790a62e620fac4f9043d07960f28ba717662afa0f2cb8901aa07d410f821d09ee0b9c3038abf02922e345cb81b7037a06ec7998ba3173207946234607974a3b245ca8887167d07d6061801d1b4a07d455f825182922e220fac1f303ea2e340db81bb064507962ff86070c7a1a2455e81e503d607cc5c78b930482093c1288f6d17292af610f8abd09be13dc5ce8ba508420edc1d14c4585922e52604c6c90d092ece6048bb31719302606a814917122e5c6048b91181f0bdc71c4c0997e605245c48477173a039c0d0805f038a2e6414b81bf1716021434186311c2e302476c83a500e233da604c4e917812ece0dc8bb317112fce2118425173a2fb62398ba2978311dc5ce4bb382922e345cb80d7018603546d18b950ab62eb622a8ba0975303ac2fb48fd80422ea45cc8bad11fa2e4a5d4c289052e2ea25d6c28505222ea65ca8ba7020a10b47304213876e08c4273821296f7281c11b8b8f172e0bdc6f64b7388260de41e54b67910e2e825a5ce231b2d2d1e2ab8ba095f318dc3448af8967f158c5d04b3b877a085e1d5837d1735002e0d8806105d200243418e0b0c62003c10b40098012002c59f4b35810e07a45678feb171e08b47088abe85ff2e2417f8b989667282c5d04b3182922afa595c149164f050c5c44b23836606bc0d48b8917163b8c5c64b15823a163401782a709fa214c11242f985f213fe27f858c9627019c07e80da834f069c144868e960f021c147868295c70a1c1468b951cd22e4a570cb9705ee2e421c1c3831e552b762b18ba495b70a0c142828705162e4c5c88dd5174d2b661d68ad59fca2e6a566c55b17292b0e0f981eb04ee2b0c1958acd15a30d4c5cb4acd83e607d418d4ac383e607ac6c9827683ef07dc0fa87709553156c5d04a0b8ac62e52503c0eb00e51b0e1da83ad157e1b0c5cd49cf85ee2e5a483c423074523f66dd885385e62e5a427c087201920b62ac8ba4904f089c1168b8f157e156c7478ba0904b03c414a822d076a) (ReplayFast.packedGroup 6 0x2b5420a83ad06ee2e5c2a58b8d001207040a18df305ce2e641ce86850cc63baa1e4c415075a3a4a151c41500fa3f9403d80c5173600741d68377043e137c1cf4005973a2e44143806510a610442ad8ba7086610e45cf8ba301120dec1e48e03001207040d481b3171a2e242a58abf18ae1a1c3448df70bca0a8c00243cd83522e320f9cba708662e7c21c8ba307920dec044806510a610440f98b93050a380c59182ff836606d417f42f785ee10dc5d381f70aae2e920fbc1f703e90bde17b81c11f950d860e08e6105ef2d8c0808b8d04a32e5c17b825085470b9c0a142a182860bc44e942258206070e2168454832f3a645cc416386fa160209ec42d020f041422a40b3957e01160738b8d181e2e544298ba10382065c5cb40238cfe315a00ac1a91ec9004e082870c801300245ce84351716004c210841b1746070c5cf401380262e240118029038219dc5d180b3020e2e9c21c80db0c32005427f8b8c802b00245ce804517221b0c0148023020e2e9c33b8ba315022e5409e854b157e18ec26f80131712005403080b30dfe058c75081b11d5a2e6209ec107174e01145c886771746008c01484ff171a152c5408abf045a2e52083c0131712006c0838b95027a2e340a48da7157d04f605986771746041c5ca8013171201145c886ff002a00245ce84e90c99041e0048b9d008a2e442748677174602cc37f8013171200540118029104e11e40d28b8d0a9636d455f8825174102ce0228b9100122e740098b89002a089405982a1174e13a40058b99053a0a8c5ca8b93104e156c31a8ba10c6e1a247b587bd173e36545cd40b381b201145c88677174600245ce80131712041c0598853181e2e845ca8361053e0a6409e8ba71726181427485f2854301145c880131712005408382ab054a2e645c981b105d239c2112c045172219dc5d184351716004c5c48015020e123c5cf8089044a0a845d382ab173206c472b42a1844a10d45c586771746123c5cf8481008a2e440048b9d00262e2400a84e900160f345cc851905462e4a112c0d90cee2e8c0098b89020e02cc4298c0f17422e541b0829f053204f45d38b930bfe1a4427e404589fe2e342a58abf008a137c0098b8900c2089414d8b95181e00541508b93010e0a9c5cc81b10d06385c21a8b8b023e04740048b9d07460edc27944ff80262e2400d814909fd13f621a8b8b00122e74240848f0e1e2e7a022c22505362e54607801317120a9c5cc81b105422e4c0438044844b19dc5d184351716047c08e801317120054083802f0dfe13f45d380b702c608941738e0b03622c545cc44fd957a00245ce80131712041c0178ad1157e0ed427e84df07461a14301821d05ce3f443034ad19d922b32279c58d09e62e9255ec6771746004c5c48023005207045d08db508562e3406d80ff16611bfe01180290382037442980db08562e8233bc0130012128421a8b8b023e11fa326c00b17322e5c1a98e2e82c710d45c5803102c513fe03d8abe89e313a4413847889df11e4254c4e708fb333c5d2416381122e7c219816307b511e66478d35074910d6014802300260544018801b200e40ea03bc429174100260048013171204ec0098b89001211f45c88b9705d22e6423c8abf086a01dc26f82e7002a070425484ef172a0d4c1a044ef80ee13bc27d904289df2e9c2ac8ba500ee13c482144a9853a0a8c5ca8b93181e08b4427447d80ee0024173802f0a0213e4712867688f3006c03d443580ee00c400d8023005200bc5f98ba709f64112217cb991e862e4a1b0c0131712008c01481c11d6604145cc8e6105d22e4203bc0310756002417380131712006c01780d9018e08945c882e917322e5c6d28afb0a9900260098b89002a041c0048411086a10bc2148ba3173e2e840d9808910a6382a004c01b00122e841b08077157d0d860048ba100262e240a48b8d1e9e1152004cbed10a600c41d584df08c2004c5c48015020e06cc20b8e0b010a00245c58b91023a13fa002c00500e5046e1168079000b00141074045802a041c0178e0b05ce0882009c013008a2e9c15281170556046a146cba1171a065e1b08d88808b004c0228b95022e0a7414c811b82320c8a022c11b023200bc0228b91032e2e7427f813f0441065e0228b91181e065c55f802f0232046c1468b97022e2e2c08c811b002a00bc17b864d04410a3611c8ba5172e0bdc5f08220832f004c0628eb8808b209c6078475174610940cb8063022e2e2c04280150d06385c2fd8df708ee2e742748ff50089065e08b8b8b035e055a009c013178103a624083da8027065c5d380e90052008c0e0801301b603741468b91022e2e2c042801509d2108c23c8b8d0346323c7fb447981ba152c7a786c30bba2afa0cbc0130aa1055e23a8ba281d300a401181c10026036c0ab8b99051a2e440748ba7104e2e545cb82f506a62232074c029051a2e440098ad9174a046c08c84ef0aa5004e0098157173207044298ba1032e2afc07480e7172a2e341ab8d88832f214c5d0854b171a03b455e8b948027055c5cc8013172e0bd40cb40138822031c0ab8b99051a2e4403181171716021400a801b1bfa17ec3418e071bee385c23c8ba7095210bc2138b9d174213a423e8013008a209c5ca8ad1059911f6063870308f912a608b8b8b010a0054208828d1722018c6fe8e0708f2)) (q (ReplayFast.packedGroup 6 0x6455f822d0c6a18bc31e82468167002c5cf808900062e74214800500da004c0d28b91050e006455f822d181e070409d884f016610ba09dc013034a2e441438c0f00162e7c0448019157e017c00285fd0d2e2e9c0018b9d0852137c1d5837503ed02ce0028013034a2e441438019157e08b4607800903821c6c17380b281772e640d881b51045002e0018b9d1e4a137c0d28003173a004c05d8b99000a2e441438c0f0016315205dc003173a10a4002806d002606945c88c0f03823d0c5c98f2509be2cd423b807988e62e240d98ba2800b10440028ba3082e2eb2002c1e50007001405d800280ef0b9c00481c102762c9a002c019157e004c60781a517220a1c11684a9042611f2001c00300d201dc20d8421173e00145d14077802606945c8828700322afc1168c0f09dd00160028ba10856006455f81c11c1e01dc1d8845080ef004c0d28b91050e006455f822d181e17745d3847d054a139c5c986350c6e381434485df0742001c03c4003802606945c8828700322afc1168c0f17122e5c03b84df032e2e9c23e8021076e084c2108ba30a9a000c5cc8dad06aa347a001c22d05d208543198e050c06177c7e8800300f1065e00981a517220a1c607819680ef004c0d28b91050e303c03b8ba7032f108c2784077800a2e8400981a517220a1c00c8abf045a11f421684e70e2a2e7c57b8b930c6a38142ef8ee908a100161cd8013034a2e441438019157e08b460781c1104a00141da8415174e172426f80771726023c15280db00d22e240cb872703e5065e0d8820f173101de0d28b9100322afc009822d050e105460783b50b92137c4128ba70736001403b8196841f06cc7568ba283e7017c7504077834a2e440f48087082a006455f83b500260a1c1168c0f00be3a8420a8019157e0ed400981a517220a1c1168077041e18dc70285df00f2001c7614077836201da0d2c1a505522e9c0098ccf1059069603581c1034a2e847078b9f042207cc5ce4211834a2e8403581c10852036c0168021174a13e475f41f3834a2e8403581c103e62e8c21580db004211f20fbc53b089a0f741e541f3834a2e84035847d0026006455f81c10042036c2168ba709c60a2c3fa8714834b004c15681a514162e920d2c013034a13dc40b41a583ee2e7400982ad03822b3410f81f31f9502ce1748b268027004c5ca407785ce1f545c44045876a281a011c22903ce00ec3158a06802711f400c8abf0042004c26f81a5008a2e441b08f6f04222e3c01d8077173a138c1db8ba700e610cc2ef8023173d01de14d8019157e0bdc03b4045802600840e084e509ce2e9c5ce829f04f5004e00c8abf002601ac5c882310eda2e5c009804501a238ea022c019157e01ac5c8823100da2e74022850d001207045cc8b290526084c20a8b2b051a2e5a009c019157e004c118823717222e3c5cb829b1bda09446d18b8c8027004c5d380210a1a00640e08217057e2e4428482a31cca036c5c980b3053a021c31a8b990c6211cc5f98f0717450afe10b80130042143400c8abf0382398420883a9173a204c1788ba1084e10ac47e8b9f17460bfc6f68b8f008a0afa17fc019157e02241db82ff008a173a178c019157e0edc010800910a60afc5c781eb07062e6c1e4803d0d12179450342178042006455f81c1042e2e441b0829b1ede2e3c10882bf173a1c1417b8ba0857f006455f83b700761044737421780262e9c00c8abf03820a541518e65172602cc31a8e050bbe085c5ce84230425085e00c8abf1676006455f8073007a085a151c2950042006455f81c101b210441088213173a1c145a34213876e1722108c0190165004e01081c1053e004c06d41a580322afc118823717223dbc5c74013838200840098ba100322afc2198b9f086e2e7472786890bca1a1c6fb8e17011210e45d18411077e214c14f81a5172208445bd8b89172e368c690421180322afc0048003007a00ec5cd8b8f1bda07ac1c182e705fa0c3a0d2c019157e00240e08f0704262e641738b2b06820d5c5c640198422137c151801905e22e5200cc2a30422137c00c8b9d08f22e9c0d28ba50042019c0e082bf174210b46f480db17360aa415283af06ee2e445c9822f1d3e18d215fc1a515b908460d28ba5042200645ce81a5174a0afc5c884e708f22e9c010806703820bc45ca8563045e2e842168de901b62e6c15283af17262be431a42f180322e7423c8ba7034a2e94010854b171a019c0e08013053e10d45d080db173e214c20a83b308720dec5d1839f0962385c352844b00fe3d5215fc479174e06945d2802100ce070415489dd0546036c2168ba11586158c62242a3834a2e94108c0fd01fe2cca00cc1a5174a11e45d38019172a084407f8b3e842311e45d38019172a10dc0d28ba50042152c5c680670382036c14182a9054a0aac5c88b93173208bc0f482a309be0844318864f057e38445c742a388f22e9c00c8b95034a2e9459f80ff1695069623c8ba7034a2e742c0801f00f5069623c8ba71d922e5456d88871742214c2a58b8d05e22e240d28061082a19f47f28e0d17362e3c1d684f30d06385c15183c915e22e42279c0870ec62e4c1138b9109ee3de223ccec9172a221c55442f185e22d9a21ac433053e2c4a178c2f11d922e52178c009038210d45ce8b9700fa050c03d80c708f60bc400f8716886b) (ReplayFast.packedGroup 6 0x10c41c541f385aa07ca00ac4b100290fae29e83ea8a330c9c18d44fd8a3213f2209c41307c2112c716809a814b029453a464f8b1a19362328463006918f675e80d9020d18ee577876909b50c8e2c8812b202907ce0f983228c7310cc1ea4637811e1e8a31ac0851c81005620980ef002a39d2319c325063517462e880028c5f021c14286828837106c7338c56847b18e411e462b9c86403a30ccdd71e69181e0e882bb089209ca302c4450ad9180e0e78c5c8be703942f945ff8a4e345a2fec73710fe04944ce45f387c2104c6bc423998062b5c11c8bf48bbb300c5e38c508b9f163c2c8896e8b93164409587b28b83163c2c888aa8b53149c52c42938a4e02c2147c293051e33ba105c20b1442072c444456b90ba074443545578a5e2062130c59304c115361d986648a73149c40e451b837a0782233c02f08cd13fe1168f628837106c56244fd87be2dca27cc41519ad13ce01b851a842f05f410b44f18b463ce2277c32914590e161c2904a88f3163c8424467803624e219bc1ad066d10be192904687db015c6ef43e784a637aa152c2a51ded0f3e6628d4287830a9c111420b839a074443240e1839e09ca058c0e1078214b42978991121a26144d48449041626b428789b10a7e02c44bb83cf085e15aa1e7c9a9016225dc37d86d51e15082e2d680b112ee1e843d28517097e35a44208a9d072a00d423089ed04150f064c289a908923d6c058897707da266a070c9a901c22644222898501c2264429680e11322266c1e0858f135202c41e7897687830e444d480b112ee16a42bd908307ce119c1e286ad0d9e42e425c84a1039e10fc42840e192aa21444d480b112ee073c4c2844909721b3c356899b024e03843cf89a302a2126c1e08f04886b0aec43a41758a7e3212058c17510a202c4059c49f065a02cc09b40b181620f062508478816326c47ad899113520f044d184a3130a02c44cd43c1932226a4296817510a210fc1e289851336163c1c886ee82eb26c40ba89a9086a13bc4c286d108921a2c1e04175935213bc36786d30d9a175c6bf843508fa26440ba85930b2a26b420e896682eb18744d481cd042a16fc4d184a109363c140a88175024e266a21ac435130913be4d481cd097211244c2420b92ce419c27789b10b2a26a425189a308ba13c433686690cbe35fc2e090270a7226b425f858d05a2371410585170a0913c6217834689df22cc4b38915136113b682f8fef1c120aa461b44a98ab60d3a243cccb0b3e32d223ec52d20f911e64d88479135a408439186d51352378c4c2447988e612fc28b8fef1cba140a0fec21b03f9114619780a9089f28fc14043c18a7214fc4d688b300e20f041cd905e887314bc2e644358a2a22ca217c2bb1165108e1068d0a883b145c3ae44118a5e42f2187c98312d6256c18788a6879b32ec636814916bd0ea6180814284c312f42a284ec84ab02546c182608127024c12a8baa874304040f0439f8a7e403c57f84ec86cb1444355413380b2370c099430586060c141538e1286c314b439443418b1e3c3a187c3331a5d0bfe2cb82ea85ef168c42d42f18dea1b7c34f42bf8b221f3a151c53d1f850a86092812910bd024e049825518a6095c62f428d8eaa049c092899884f710747a54251808a10545ee42479cfe3a6418d41658222059210bc111036e0592056c0510159085625187988427128c7b984868423128c3e986cd0969083e1078d2319da08a45c3420f8e5e2d0c11b8cd483ef113c2b341f3a02e0c6a0f2c1e510ee04944ca41e5824e04a442541c1812210c47ab41a598ce30940a38b588313171c3ae90a106060dac0c489d2800f01ac0034197820a36aa0abce8705bd04ee2939086823714ec2878564817736bc34d40b38a6e009a03cc53712b900662c483008027105c0da868e801b04c4513400b822231ca004c5af141900160778eba8007000c0028b8900322afc0a48b8d1e9e04045ca8b970b3e2b72003c1eb070500160028007172211c46f28e2515c2001e00c8abf000e08c41148ba5171e2e5c00481c109960a82003c003000a04045c681051742006455f847708ea2e745d18415035200341498b9706ca2e62002cbc1000e177c5ca800b17220a1c2548475000a2e8a003c0090382050c5ca800b17220b9c0ab828700322afc1168003084200340d48b8d1e9e1b0c022811b000e3b0c31b400d80060374277400b801207044e78142800b108433f800301ba006455f805f07460e941da800d1e9e0f34347400380062e7423b8003173a01e40028b93011e002c5d08003173a01b400981c10166036c15288168167004c0018b9d00162e8421b8816800b002c5d0800500062e7400981a517220a1c00c8abf045a303c02f8087109e1a0c26f85e300ee2e6c1be8fe1102d01de01e83bb140d002e0028003173a01b400981a517220a1c00c8abf045a303c02f81c10852002c23e802101b60a945c9808700ee1a0c42785e309be3ba46cd8b9a80ef002c0018b9d00da10a40e0847d0042036c15580ba8017000c5ce842900da006455f8013034a2e4411681c1016602ec7a18b9300161a4c31880771bdd002e0018b9d085204ec26f83ab06ea002c5cf8ba7038201b405980bb1e862e4c28c80051cd60f2a09dc00b173e2e9c0018b9d0852070403680b301763d0c5c98519034a2e440f48013050e))))) (q (q (q (ReplayFast.packedGroup 6 0x29c423f418985aa0ce419281888de316b42da83728aaf1bc42ab41758b4605d2525c53d016128b6054832f093e2084506ca0d0335288671a84f2941b04444a4440da0e6252420642dd9982050c16e8c04941706ec60e49f189023672263c5a30b9907f626381fc867f169419f47bd86861ef20f2c16703c9214e15b82548d0b14fc3424495811a024424a4729865a400a326c32f10a5104e394864c85af039420941fd85ae07f24f6c45f006a162c1d3847e93d70ae472c46058a5a18124f3c0fd05012786221908b1301277629a8280922b292c2218a688f0716dc1404717907a24445f489028c8b1c5c7ec45ef9ef21e0a137c91516c9097612e8645214d014e029826e80db01b42f740af8a5e02ba4e7c5270a762072022d013180100ee01d80449363174460346a98d521c2a4d6c1d100d51fce3f98f969273052463845dd8bba24e457441df83be418a4d4c1bb1af5268e06c90788fd7268c29e904e8c9f38343f54033803e00cc048864f07ad268e8198a82933734cc68d822719d5264603888de820f397c08348979ad6225c5c34985874e170a4bbcac106b6083a4b7c48316fd259e31380ee8bbb17740a5814917cd1dc63b8850688bf410422f803492bb112422188e0927b330c5b8814918e924e65e38b02922b2c0c1748b40921b243459b45f7828e319206fcba90bee037c5e744e589ca2ce42718b42921b34041da8d0491fb38947a0836e89cb139456448e3818a03540ed454d9c8a076a12cc2590a99225e1da8d728fd71fac47143cf879e225c6268b5891c72d746a683b51a8922ce28b8fb6912f2f7c1d68b5290ff2c042b6486b9b6e37c2432cdb720c5217e22481cd00e2049c42ecea709710bc6178847c90b741645904853893a3cfa428c2011175023e047808b1f15213e047808b04fd213629e8684905b149c881482789a62c12211c34d00ce108a412c07d00923f2437e47db88921a1a3bfc1270252211a1f3c1cb0efd0586014816080d33ec403441d381be0f9a077c0ef03a51c56260871481831274060451b8206146a233c03108cd130626087da891b02142464823831e04c240ec5a51f09062618581889033149c47144ed8a2e13b2128c3b504a1046e293811a834f03b40d34005835200120e9c1a903a51d8e5a287628eff074442642cf8a7a1bcc38e877f0acd09be13782ce902f225c15c88c28f9f168c3e74747839a12e238dc15b00690586193803100361d1c38d824902c2036a3fac12b1f25096612c8eed16d20ee45ba47eb93d62d641db8d428fcf0ccc46d47e58a4e14bc49747e3858a22423efc32f1e7d1f6e1ca8e5a8f833de43e0412f822a04ba2d4c52d0b51193632684908fab0b546e644d99e92252426c47d3899a02923e7c5a511fd1f0610f829b04f1070e76e81c28f7b072c43147b389462902298c5890a611eae7068fe509b914c604f84d683bf031c06b81de867f14a41e39096867b0cf419f80da860f319c0a48b5886030c1c1808477161911ee2c3847b0a0d095629882548f4b14b466947198512004a139c55d0abe09ca307c5a30e31117e22f860e8f47111451747a18152127c0cd4717a0d20c2235bcec50e2d122e35b848a8f3327cc22289f88f131e241efc79907c20f7c5e547999a760f945e64789979e35241f18d3c8edf0ab41a64423865e108a31bc2571125005e00b86368ccb005c332464f802e193a326c0170c99029600b80a48cfb005c33e43ed802e0fb2217c017085d070600b81c0898b005c262460f802e183a3b6c0171c1d0e0e00b83828d2b005c34a4769802e1dba3b1c0171b651d8600b89ec8eaf005c76a454f802e153a3aac01720891d1e00b909c8583005c1604737802e2a3a397c017150113be00b84ee8e53005c4f84727802e279a391c017200d1c6e00b90468e2b005c73d470f802e3992386c0171eb11c1600b8f428ddf005c63146c3802e31ba349c0171b69036e00b80da806b005c01a468b802e35f2344c1cb069d176673988d88aa7073c1b044598a6e41da211c537015209fa166c32b06e5034e6af8d590906324a068c5a50b462942060c3291e5d01b61f7847c80d7176425c4069802e316c78d824b0c99019e0808fe6802f1d5c25087e300da0b3406980d100d601a449e80671fda167c00b868913c21f943778357060e1fac2a987ab0d16108a033c757094201b406880c100d6019c4f0902904662f14164406d8d861a4c0ff806d00d21d5c250847f08b2005c3ed87ab0f1204a483086ff9f2241b2349c75709421a4a37ac5291f311bbe03386ef00d601a403386f504521d7a37acca119ce12c467246ef962e2d6c2588b588623083428883108d870b34185801700da01a43ab84a108fe3f4c3d58ff908ba13843ef42cd9a26167c035806713c2034406082cd0f8201a415d8d1f0e8e2ddc53746ab8652402234bc53b01610d3619780a90a6e0a02084c10906991a4e036806b00d22bf423f468b8a7a1f9a344c06b00ce1d82343c5270a7615922a6c54d17062f8c6b245c38b12162c28385c310251536575854d16f111e623c82e10afa160c82e46858a5a3eca0f5c1eb044119f6789904483d7130c0f584d6881f0f8438041918322127c2da840e8cef19dc0b6816b17fd19de001816917791996046900a8cc70e642998e0883e7123c0f9448d810602245da438b891a) (q (ReplayFast.packedGroup 6 0x3dc67a828519de0a2c68580f3166e01cc68280a107f60a9467f894f00ed03fe07f8404884f05ac645440599ea040407e8404881b13fc279440588ee1d7a07fc0731a0a156c2b18d0b01fe3422190c0731a0a341c20b804f01ba020c23b8c5900c206cc1904403966e00dc02f8cf5010601cc6828417009e03741f082d70896094c3508cef0c6a004c645831719f90c8634780bd0d42120422583dd07c20c821fcc16319ea0f7e2ad8d0a809f01cc682804f1a120efc59b80fd0ac633d2190cd9d1a05013e20180731a0a031c027816309ea11dc23983211e4a316468380fd01e603ec1ef83f900c233d45e18ca703f6179c00282851cfe33ba027c4031a161014683840d19fe11dc62c80610366013c2138cf502021d7a213cd0b084701cc2ad8d04809f01cc682841901ba03f40798cf517860a2c04185d3009d10360398d0507762cdc07e855b19e91016239840380e634144868d01075a0f6e7f28cfe809f013c0fd83dd07c2340c1ccc37f073107ee5318e0d19a103fe06380c51d4903e66b18cfc81c70a94677407381fe2cdc02f80f9178600dc0418103194e041467a80c3017e1d7c0a582c31822043c23b847508e2340455b8d0703520f6c03985df0bc619fc0d380e31d620e7467e8cef19fe0dd453781fb00b200d21edc0ff166e040c653875f0296304423b810f056725247dc407380be03fc08280dd017e01cc4a783ed06ea0acc70143a388ea1d7a1acc75f08ee0e8c680434d89a6253a190cb371a0a24341dd8d9919fd0b0e6538b370ebe052c6fd8c1084bb0ca416a815f0d560c84198823f04b909fe2cb83330a7e361a12cc35b1aa1083e86f84c2840f07fc3b741618a6635a425f8727111d048603c84c10046081c4208121097e1ccc3aa412180f238a429a85b90936082c2608733156a1eac146853b02c2083c26a8121080609647f08b871ac20eec6b9420b8efe219c092897c824338a4146853b06b60a340b08bdb170e35840908117041504860918121193611d423b816d1aea35ac1d88868841f01e414681611c5214ec29a84c10e662ad401187ab099a0d6c230858d02322e1c105c14719050586288850f0efe0572011c5350f56210403c8e0918f6008c1468e290b4a0c9c2dc87c1080a09fc11f835b0aee149c09d820f0dc61704388415d90620494455402380f204c45e284bb18f614d470487ab1082093c105832b0b72213c0ae87c107fa101438a82c304fe08fc1a685c102c2008c1ed882f106a0d6482843db839a23e423581bc82c33adc6db8160869b25dc28a8c0d15d208a460b420b80f204c45e2858918f614d470487ab1082093c1938f0313de05741fe8707069a2b140118d9f0e56082c29d820e86b320bc2878836869b04c40ee828d0f7a008e5f78bff17e22b5c60183bf004506f6293881c833b12f44e7415d8b7210141404079881a02447ee8079037a13040ae407980f2040c56a415d893e114c0ce80911fba05741ed41bd8122418c4138422833b024427b842282bb0244054849f065e05742328909033a146c0de8113160a0e842c684cd06990246048835909a624ec582842720c60d641978821147a1e821acc49f069a0d64206c821065e1e8408880a9093e14d40af840c86b314d476040918122127c19785351082130455a8aa5003613742dc84ef06b228b2048c091017e033456a4aa589820cbc55a8aa5104204443d04aa58982081c420849f0a6a2a9256ac45500f12a961a884ee88f3163c23c49b1839a2a3a0bdc1251f3607340bd441184021042407c5a321251f9e3f388b686f3149c2968a3084f70de41f1827b101e0262090c5870b1204824c2c97503a2269a2e8c5d11361151e6a78b5f076a351a1e5c54707950e8e75883a31a8213a467f40db83ae036a016c02d130a117a4a2c1dd17ed1a6e2ca82eb128a1be211dc511056e083411d869a8d2b001c6df44f7840e081401a41f18b4617f4552411d8b1a07c408e8694816f0aa470980b709ee0bbc2e14287850e089c81548638b5a36fa37ec8631f921bf42d987aa833f067c0cd81111b01218e2da87aa8f7b218c3de81cd143d2b4e03e807b0186006c0a14ac996ae2d6c2418b0894432b241d783bd1635235e2c890148ca30d943288bb687930f946d083c881c7038c31748a1914220bc56a88d09143235c2d085c711422b4c1ee824f104202a47e48bb9162e28843804ad5824e04c45fb48d78a2e235a569cad31181235e46b88db0a7e0d6c65d4ad3858e224c15c8cac95a304547a448a191aa233c226844519690fce1f988a0959b0aec15b891c84bb0ad412e4ac9997e0edc58c4ac581b2394a561c3a101aa38ba4f3c04913ce01f255fcfdd20c51bf602486fd00f92af65ff8b1d028e313a2b5c56b039a072c4fc4ab79a02108468345778bfa14fc14642458aee09120fec24b03f9113e197844e93df3de44f7831a956b210401a82070e29130e29a84c3040a136a554c4a31bb23e5a54ec49b08b12a3e79a8dd71f2d0e7e2c9839e85b30b6481e46858a1e1a12540cab7156a3cea067c52f0a2214fc0674a758a5e033e7be80ce94e3163c2c8897c9247149c2978922814b135426b805b014918ee29981150c75227e2978527113d1c9e1ca83970e4d05ee6e5817a8427116c10946198c321cfa2e8c0030ba2095c60c4a6f88e23aaa19cc141037a) (ReplayFast.packedGroup 6 0x3b4c2f88392817300cc06180c5018e1b0c5e1808301f62cdc01b810119ea01cc682803d1a0e105c02780df05120a1467e831319dd028606180c5018e1b0c5e1808301f62cdc01b810119ea01cc682803d1a0e105c02780dd129e334427980df04ae178414585e91a16103c04d826b1a05015e0808cf50186031406386c3178603ec59b804f00e6341402b8059129e334467f84f304ae38d4769404b807a00cc2c580731a0a120405c804b1916124c2d985b7093602845e1816b02da329c60880fb020233d407a805700b2253c668828119fe095c1f2889481eb00cc24080b90096322c0508bc302da30440898e9a814300cc240804b191602e40b380f5194e05a460881130269012e01980c305aa012c5e180f301ea0b0a025c033062a33f418c828f19de00f468381b500e6341420b80dd009633d408080fd194e2cdc258805f06422c1c0508d00809700cc05c8167063233bc043831519fa0a3c01e8d07036a0ab412980f7166e03ec653816f1822012c6de40f780e6341401e8d07082e00cc2c4858b009e0374037805f006e2ea42f98d79129e340c1f2811d19fd02e60398d05007a341c20b804f01ba03dc5e1808302ca329c07d8101166e33d402f8037017203fc68081b308ee31641238de7191603e40fd809719fa1c642f34247806e017c04186131c0e178c2f68dfd09e60abc04b41fb862a00ca0d9c03d01fe340468381b3034f11dc62c40b982ca329c08080fb01ee2f0c01e8d07034e02e419084031a02005600a8d02834f03740398d05009e00f4683841701ee2f0c0b28ca701f62cdc0808cf5094a00dc36386c50bc617a427982b7012d059601980c30392059467e81a718b205146088fc90ebd078e1f288151405059601e8d0700e6341425881c901ee2f0c0b280ef068a33d407e8b370ebe11dc1348d0082cb00f468381a900e6341425884170c4e078c25385bd1dba342a07bc0731a0a00f468384170066030c07b80f519ea329c25881a902ca069c67e834501de189c0f184a4834f046417d814282cb03d4079875e81f300cc2c4858b04a6069a01ec03d03f6059467f80f301f22f0a01ec47502ca33fc0398d05166e11cc68084f90d0217a401e837704a2031c06180c50ebe1b0c5e183e5079107ee2398d00834f3454677416588ea31647f28033166e051c6088113129101760b28c8a806700cc1528d0106b22f0c02e824719fe03e60398d0501fa33d41ef806500e6341420a83e5034e33f407c8af2834f03ec65380fd19ea020c0d385e703f503e60398d0507ca1054032804f090203e4645848f0836340a07cc04300e634141f280fb194e03f467a862d051203e2123cfe500bb0d645e180731a0a0a946808033018e031405f8b3705ae329c3868cf506f6091c01d805d194e01cc682804f06ee0dfc27983c9073217aa1e4c0bf018e03143868cf5056e1c021ccce1709f10dfe01b8678807733d4668803b1c6a298a1bdc3dd00660d645e180731a0a0f8468183e51a5a33fa16bc2d7166d0d6601980f3166e03d465382d788ea052462c42a588e600ce0398d05018e341c01984b1194e040467a80ff1a02091c23786b6848f01cc68285631a1103fe0398d051a0e111406180c5018e01cc68284b1194e1b0c5e1810119ea03fc127825704a6334467782a507bd03fe06180c5018e01cc68284b1194e1b0c5e180fb166e040467a804f0e0217ac70b85e3081a00ec27c805d89a633fa019c0731a0a341c20b804f01fe340402e8bc30066329c07d8101166e33d401b80151a060f8420182d7055e3a5a00ac0fb166e00dc0808cf5002a01cc6828417009e0374123844b1d2e1a8c4a785e90e02093c12980e2848f01cc68280c707ba0f941234033810601940398d05082e013c06e80c700660014350844b07ba0f841f282471a0500ce00a80731a0a105c0278269166e03f467a8289050a33f467780330d4a1a8c70b85e906b2315c681435980e6341406e80c504d6298c6688ef7049e0c5c213809c84d70f741f2863906fe33fa019c04f00e6341406e80c708960f741f080331a0509a60d480731a0a105c02780dd018e028435286c708960f741f083e51a0633fc5d98fda814301bc0e480731a0a385c3af814b1822043c27c8077929233fa00ac06500e6341420b804f01ba342c2118cf50202329c03b8d0306f60f8422580150d4a1a8c0508691079501de685842319ea03f4080806500ee108c67a8101194e06a40398d05082e013c06e80c70a82150c1e48cff01421a94363844b094e0f742408fda8143013c70b890680ef2cdc65381a9010601cc6828417009e037400286830d42385c225814b07ba30441ac80590731017607f8d011a0e01dc6838d0306f603d465381a901ee33d403280731a0a105c02780dd014233bc02e862e8143340c07b80f300e6341406280a1007609a477b403b966e253c01d8cd081430dec0398d05082e013c5ee407781ee33d40398d05082e013c06e80770bbe179433f86670142112c2ad837507ba18e4685407781ee33d40398d05082e013c06e80c700ee112c2ad83dd1a1600ce7e780330c71091e7948cfe8143013c0398d05082e0e7203bc0f5194e01940398d05082e013c35286a11c2e01dc58f800480ef03dc67a80f3166e01cc68280c705160a146858cef00ee0f54617837504d61c0c26f824680ef))) (q (q (ReplayFast.packedGroup 6 0x16444cb40338a4e14bc4a84029864e277200bc9b706ca286a007c4cd15a1002e062829f1a1d00060058ca70002003c68280171c96076a00bc00b194e003c6828abf002302cc226400f801e01240058ca7000200440ed81b918b2003c59b8147002d00460088d01082a0194007843b0016329c0008167031605fc0c98c111916042c0148b37121a03ac0a3803918b206e40f08037006633fc1bb84751a0e00ec67e839d010a1a0470b86110d0631040aa82831a16120c36184331a0500ee0c9803906a23b44128874b09a2253a01bc1af08ea341a019c343166e03ac042803306a23b0467e8cf505122ea41a6874a806701540008275080e33447bb827104da33d44a7864b19dd00a6024800e8023003c024800f0016329c00880179d963042008cb37028e069a007cbc30016329c00b81b71916003c0148c59166e051c608810d037633f401980c900220184072813102ce0754700806719dd003e00783da802f00cc0058ca7074200cc0058ca706ce00a462c8001001e33fc7f28b37028e304475b8cfd036201845e180e503b6059c0be825b1916043400b8d07082e38046778267004d005e0728083000211cc68084151c0233bc14c80170382342c68182970ba63d32014c0370066002c65381b91982050c018801b000200a416e842f03b100a60dc814300520d5c4d186ee806f00cc0058ca71da21d62019c001001e33fc03f843b007631640198477121900ce0198167178600040078cff00fe2cdc01b8cf5007a33444a78e811c6a281a01ec03302ce2f0c000800f19fe01fc59b803719ea039402d84d3081a17842f481d3007a025a01dc03302ce2f0c000800f19fe01fc59b803719ea03940058ca7028e304402c818d007634243a583bf140e17842f48e8103a6025c668803d99de093c71b403b87f210ec4868cf51786134c2678cd1129e0a0431b40338002003c67f807f166e33d45e1855b0ac6342c68481631a0200cc62c814718222acc1ee84d3007500ce0058ca7000206e40ed4013821e2522007c001001e0eec03e8b36801f2f0c0058ca7001e00cc00980cb1d6e2c9471740138016329c0088b3700be03940418eb719fa004c1278ed30bd22b0c1b3835f007a398c0d081b90bea3164147814704ce304441185b8807b002c653835f06ce093c76985e719fa00440ea82c1007a0a3c14b82671a1616e412d872f086606046088d071a063a0c645403d99fa0394041868f036206b462c8c8b022e330416a83a88027002c6538eb719fa004459b805f01ca020c000803d02ce280c2f386750592391c1418299053e1a3c0098cef1a1606c40d68d0709fa31646458d03022e07cc660403d8016329c000854c8067003c59b8bc319ea00f433d800f166e33d45e18033007b0f942f5870114c6156c127825319a2038c685403399ea2cdc1f280431c2e178c20684f91a02156c685858106ea0e4a00ac609029d004620c84171a161cbc683400b80162cdc007c00100f9002e0e4806f0ebe11dc008806f03920e8c0a58c110ebe002c0198131038a059c06a8d070352043c073894900de3ee467f8cfd19162adc680805f08e200545e1800f1eea1c22019c00b00de07241d18011029630443af810f13a600cc5e1808b00a21d5a019cc8b156e340468381a901ce05ac01b810f010a017c0008949006633fc758827b0d02385c01e8d02801701bc0e483a3156e004468381a9029630443af810f01ce017c000808d037e33041d4800b1786020c01f8167039a41a418b8481067a33bc05e84a505221b2468586a71d1a10cc682890d1a060f84225400b811a060c005833d1dc202b201fcd01021e00dc01f8d03129200cc67f8c5707c61d9201fc083037e043c02f8001129200cc67f8eb10d02385c01ec5e90d06280c141876d1a09004616a80108067043c4a4806f08ee3ee2008c011178601bc0e483a31a0e06a40a58c110ebe043c07382c31d22330423b80d51916340455b816b056601dc00accfd006e020c02f80011d621a0470b85e90d06025c144824f059233d2008c58900de07241d18d070352052c608875f021e039c02f8051007a07140df8c8b08ee04bc55b8d01010a33f406a80510116059c00781f9006a0dd4008839d1c2e1a0c1448cf504ca0932008c90d1f721004204400f9a020214677828f1c022c1c2fd8011001e385c3208241073a093c48689e91f7100060198001178603cc00a80c3007b0b541614001807a341c00a8ca700e634142588417009e0374041805708961a8c35086a70bd218a401f80ef013200040208037000a334459b804d19ea0ac404e403f807e304400a8ca70096030c0b3816b00b9015e0398d0507ca015c67f403f80e6341401e8d07002a329c2588417009e037401f816f03c633fc02b88150131015e02580731a0a031c1ee83e11fb6340a00ac03d1a0e031c06180c50d8604045e18cf500ae304400a8613013603e464581af02da042c0a9409b802a17ac06180c5018e1b0c5e180fb166e00dc02580731a0a0374769840f013633fc68183dd1fb5005602b8c110186031406386c3178603ec59b803d1a0e013c70b814718b211dc68080ff18ae005202bc0c3018a031c3618bc301f62cdc01b8101009600f468380330b16013c0398d05017e044c10b8c8b035e015c05081ef07da0dd405c874b0412134c1278cff07ca) (ReplayFast.packedGroup 6 0xb2090c15d024e04a4415411d89920452048c5a30dae1c7433585cd0cbe0ccc4078349057a024204eca210139045e3ca8bb6821f06ec19c41058a1e1f6a07fc1ab1bcd03f629382ce81f7144417840f9892a104a07bc2ef0bdd03d62978f0081e70494862402d897e14d4420807f0eaa117c16a802c81df145c87b40dd81ea230407980ef0662037446a81d111b61aac46988d5114e186446840f5831203ce45b80f301ea224a079c0f31182236c2e380f7119e229c06e864d11aa234c46885d9094604a424240f78b96037207ac52f114e03443be88d081e71f9c077c8d101de229c46a812901ea234c07984a111b6062446081d11f8e195207ac8a70e7e1ad40c486731bb62302079cd5501b903be45b88d111aa229c16981290d76230406e85c7065a034487e84e10a4a400c46940dd81de22dc07a88c1105e23540e780f301a2077446888a10b3e229c2e4852501ba137207ac82f114e234409588db01a223544d888d30b9203d454e852d119d03d6297889281df229c417812505a603440778dd281e720bc45381ff01a2234419180ef8a4e236206ec38f0a4e236443780dd0cd606244fe860314910376356865314763d7c43740bf8652289438d90ba8133271c45b8099017e26ec296850d0f5a1ea42c880d10dae1bcc38e8517138614fc0ba900f2042159c223843d051206d415d8ee6817f143445b8591017e215428b89c30a7e03bc48880dd13660aec4e285270dee3122077c59101a229d206ec9bd025603ba05fc079004d02664e388b701a2026405f80dd12aa215409280ef01be2442077ca9d137e26f44d889c081bf164421c82012099037645b80bf138e0c3471889c30a7e144412c40bf8b2203442e389b31382074462e866b0dae149c4e24099916e164406889bb0a5a02642e389b31382074421a4099937614b44e388b70b22034404c8855024a374c2e686d70e220b446e4871d0dc60b940ff82011222271429a83271b9a36fc4e140999376009c2c8864d137e1e9448b89bc81230b4c8358dc709e2371421281a9159d00fe25e86f4801702c401f800b083a037c01f85270b4a002c19589a70a7622bc28885c7061626ac1ad859315761b5c167403f81be14d401f88af00ba269c29d809101be00fc1078963041a144411080988123037c01f820f131a258c28b89a70442278422688af0a7608341ad8d1c807f003c2c7800b12c6169406f8a9d133e22bc22d80910a1a145c01f89a70dba12f42cb820d0dca161409d82d1047e18cc4d58331073d024606f88af0a6a258c42080911ad2269c110853b041a144404c409181be210400588af12c6260428a8091134e088429d820d01330d6c69140918b8e024419584bf0c763f9409080be807f258c28b80dd115d002e01f89a7016225cc45782bb1356145c25f853d013226343cd898113c2113428a8d331ae638fc562800b0aa1039e0a38c7e813322bc0738973135602644b188af01d70aec40380b0813326ac058853d0a4e037c29b8973007e269c3cd80990ace07dc37983310dca0c9c16a831b047e092c29c84bb0a2e029204cc95712e500fe4d5897301be003c2c78099204e403c4b1833105aa02c401f851881331c7400789ab0b460262072c5970a7e039206fc8af01ce037c48588af056e02c429585a50ace1bcc68b800e81cf14544c040df81be02c2072c3330aad038e28980710f562d0206fc53d135503761b289a681ab16442978712819b130455a40cb958a38fc0828ebd0e1e42ca061c2b7040208f469440bf80e22ba205ec59f184902ee5a4859f169d02e609486ff195102b6094889081430a84422409d998e330c1d88b2081371d8418640998bfe02c204bc3270fa9023620583648117256403fca0509ad01de16a864480e7032c066855480cf42ac57f826080c3049c092895e80bf01240cf4051864a092419d831e808705441988fe8807b01440888183025900de1068000801f265c01e8a7900ae283c473800f066234bc53e400f807a29e401b8941064e003c16a859100860c6a01ec03712820c9c00782d50a6a1ffc7c38d691b7e0e0401e84f704c6047c6dc40578312003e4cb8037128214d44eb88e7001e0f4c02b832b146e01c4030820f0442017c032ce0d13cd018647389d7006e250453d800f14f201e443c81250ca1017e52a8a37089a110c59e400f806e2504007853500bb35a46df84ed00b63a8a007c8e7146e145402b8037128214dc6b48dbf0a2e171c01b89410a6e28dc19588e700e204843d5800f15d1015e4eb88e7141e0aec02b8997006e250429a8c7905a607fc1a38dbf0cda29e41e9865f05fd015e1998a7c80972d9449c8cbc807b012c01b89410ffe0b5429a85170079013e25f80a48097012c53c8a7d0a7e239c2e38a0f0576144401b8941009e34bc19882d50a323de41ad87590b3634da025c04b141e29e44738057146e383428980710b3e0aec5a740579c1a283c4738a3700e20aec5a4404f93ae2d441e9830d0001012e53c804b06de0dcc4cb83310616275c2cb83d305a60bac2ed8725201e29f2025c18914f2239c4eb8b5107a639f40008a370a2601c42cf8b40808729ec01fc23f033900f625f8205014900de01b8a0f0312275c53d89970b4a14bc01c88e6807706ec59740398b2202ea01bca7b049e009c43c852b0b4a072c5b0866b0dae)) (q (ReplayFast.packedGroup 6 0x7f2048ce0d1fca136a01ac0350121001601a800482b300d46fe4157806a17ea082cc771a7903d65a881b281530b4c15c8c7907ee02a2033c20d00cd038e15b8e20811b023408240d790c638c206ac1cd0396285a054c1571aed028e17182db123d021e52288f500e2028c043841d134a279416980a90a6a2534060c515018502a604389a5014610744f282d31ad20e3c22b8a768147028c04385c7134a167c0c480a88103152c04040a9951a23d44f2823b006e06044a640a788921d32051c0a313ca1d74043ca1d010e2692051ca8d11ea022429a894d04762692044c20d05ce07ac071408794ee2a240e8844915ce02160948f60810714bc0e7879c810301241958ec91c1a1bc4140406996822de42748b86808f1444023405786aa077201ac057006a020403481250f0d01a601a8085010605e402b80810fb2015c04085a30f0e188c02b8069010203543bc408180d202043bb8081006a01a40428083039604940b886230ce231743a94081806a020c04382b901ea191c3378688806b00d439880350ea2168c01a80570e6a164403481730e5901a604080690146003c40480850112020c77886c10c4a3bfc00540a3810200d43a24081806a028c3a8874f006a01a404087408147015c03480850112020c05188110fb2073c245845b1009028e0348c39010a02240518ef30c3618946e78f170f2e16442d585271019028e0348057010a02243c387cb1e2e1b0431280f2810302246464069810201a402b87d9103e3bcc0e786230ce231743b9408180d200d43a84069806a02040518069103600d404480871e461bb43128745010a020c0e5817680d3168c053852703c201a439d40a78e9e1fdc7798eef1e6101a604480871de6188431286e300d1028e04080570fae1f1402b81e10fa102062d180570112021c04087d70a4e3c8c3718f3d0f0d020622e80810146128401a8089010e02a41518f228147126c01a8491014e020405180a98e9e206c0e78ef30c3618943118d7f0db219c42df84a9096d0206043856f0aea164c2ca8749010214f40de4081810205843df40a7806a022405385bb07d61d3c40d81cf1bc23bca053c49b092200d4051874f10363bcc31286d9035a1fa2051c3d10936022404385271e4640b429e86e506621bcc3b180350a6e029c02b8083200a10ec0ef81c30ad20d145df403580ae00d401340698a4215c42d5403580f201a405480350106030400180690112021c5e4848d062e2f440ac8fdd1776028c0bd80d717a905ee04280890106021c2de8bd7085a2f4c25887f1101207bc40d4159806a020c044848d010e2f2418b8bd102b201a40bd40d78112020c0a28475175d030603480350112020c04380c11792123418b815917a2035c0bdc0830112021c5e48e4d095e2f5c5ea85bd0145035e01a848d030e01a410b851f158a113a060c06901530f5c06b843103c501a601a832f093a057c0cd8fdd00f20204060815f091a147c8399105093a0cbc0af819b018224242498f490b160a043778fd8806b02a401a806901470214044881f10221fe479886991df62012034c03501520214044808700d220240fb881a80d302240f987ef191a1fda01ac17b03f2028c054849d010201a4233838d094200d423190b103f61f143eb81e10fb107ee0fd87f90a5a20a43d38f310b4a16446ee41fb8112021c0fd87f70f5e1654199902c83f73cc40f08699206e1efa0fcc49d02f6028c0548089010e1f4440f81f900d20e3440d838b0a7a3c8c85886e30f721c8483541f98102125c2328463006905ee0af80850112021c0bd881b103e20240fbcf230dd61afc778800e82f702a40428089010605ec0f98811100a3c2477c8ef083e707cc0f0880c83e702140448f170d7a1a7479841ef8a5215ca0f1c38507b105ee04487f90fee32340af87ee82e7020c04380f50a5e360a02bc17300ae05ec0f18793011202140f78f17100907be2e380850112020c35e86c10d3a1894079873d12aa3c243f641e38a3e021404480871de2374435e838f0dc6078c05887a70a4635a43a4417b8b8e020c3cb87fb0fc2147c09481890f6a07bc0bd87ef1b1a1d020f7c089010607ca02bc1731012002c02b81e382523c520b9c1890b8e021404181e30a3e4254394849b03de07dc0e6812702e6187c6e486af190211a42c182e10f160e443c741f78112020c39887390e7604a40f9c441072211b487683e883df0214041800b0f72190c3a241e3801e06242e380830f261ec428f817b0e521cf20f0c0890106021c7848f1f1e45076e0e88f3483b3164483d4045808a2af201ac0350e46338a0e9c00b07ce073442241c18e4e1f4a0dfc9d3060506ee09880210e6630a20dbc125107906ce6dd8b6304f1067e09880490cc2067a0d8c1311e92172c50041af818a38f204ac09502f506b622487468353196436a874680c3018442b81291085069e0e690c0834311243d1419d904a16cc03240cf8b46033a0bfc17f006d064e2d1860f0dae2bd20c1c00119ce08a45ad4181865605fe1e08b6306d505f66708cf90456266a0b7c0dd056e0d2a0b6c17d026105ae7ff8b5882cb08344e6416382c605946528235195505961158227195d058e64f8c9d045e328a0aecc4b1632051c5fd415585a61e44199901b044e1a6a0a9c12908f104d62358a90825f14bc01c412d8a2e) (ReplayFast.packedGroup 6 0x12fc0b0808a813302a404c803901720cbc801859b007235a425f807900fe3a8c793905f016e141a05cc0a9006a026406e830b0072034409881dd041615ac05c8d691b7e145c7f281ff180608e446b855d0c7a2ffa05cc0a9006a02641858a7101a2002c3c6884712d6154c0b0897a815300d404c80dd0616025c5238983147227ec0e8808518d1026601a8189006a00e404c8d691b7e145c25f8e3100b616bc015816121be3a8c6e1905f0a0e397407c409994e2025c5238983147227ec06e809910da04a404b898301a2037c4968079145e14b415f4099812e180c335882d149900d601a80390a2e12fc03f84ed074e11bc04c878d0cf9026601a80391b7e35a40ff838f013202e406880350132037409787dd025a249a01ac0a9012e171c4c18097149e270c4fd833301a228e42c782c5125a00d42968a2f00f2037415d81768153025c52389c301a202a44c180dd14720b4c097892d019e2fe452040cf8656025c4c1803901a22a7480181a1145e21b429681d88153025c52789c313f60ccc52380d11472163c162892d01ba0aec187817702aa19343d9409794e2033c0da8593012e0374054832b0b8e20b428886dd01fa0d940b740a9836a02c42c880dd0a2202a41bc8a3102ea111452440a9812e02c40c9886f019e0cac2e381b51e1a29245218a3b094604ac3f99020812f137c0548097061e06d2054c0dd012e06d404c82d30152197436e893306ca27f2054c097013216440da8311105a077a04bc193036a033c054809710de27f452480dd1a5e180c198866b1fd218740a880f2812f033c0da852701521644416871d01a21c2c36d8096815306d406780b10a4e02a406e4193836e137c06781b50b260d6c56080dd0a22064c18581bd0162149c05441bd837a037428884df1582033c0688591119a01e41bc41bd836e137c06781b50b260d6c56080dd0a22064c1858039065e06f4226879903c235cc2cd90028327037419780d1157601e41bc844d1a9e23343cc85c7032507864fe89f713f23b5c4f941bd80f2033a0dbc0cf065e06d426f803901ba03d40db8099037a0c440efc33313f906f60da8545041a137c068835b0a4e0d9455886a8836f00e406781b50b8e1ca40db80b112fe172c538833f12f506de04c85910072171c39480cf01a2172c0db83790ef906de0da8a3b14560cfc51a417f89be05fa0dac98714a2149c0da89c701a23cf4370836501b906d652884df130e164406e8ac10a22149c41686f30ace0aec0c489fe82df0c2c04c40cf819e05bc15c834309be03441ad8ac101ba144453a82c7157105be0678343126214fc06e816f0a22240c2c8892f0fca20b45d840cf94e206d448180cf130d06d60da80dd09be14440db859101a22b0453a41b78b8e00e40688931124e14fc094892b036e11a47cb858312521ca441e87e5048506de2e386b10d6a175c32d847d124a25540c48716836b25ac48d89ff0b22033e06780dc816b083401b859f182d02a64b5853f05760c9c16a8047016100e60548039130d02a601c81b512d602a415d80dc815314d405482d500721e342da85ad0a4a02c429e80dd008e02d44c140a9807202c401c895b036a25ac2da85b30b5a3cfc48182b9100e261a01cc1b5015227fc0da80a913fa1f0c2da85ad0b663cfc292853d0072026406e816f05aa011c05a89fa807316cc2da81b5015216b479f8039123502a605485910a4a034438885ab0dae00d437186730e3a026406e8e1d066206dc0de40b5816a38c20dec5b50b5a16cc79f85250ef624bc16a88031b9a02d449641b78b2214942da80d10b9a372438886471a5210441688c9480731494068803901b902a62d985b50b5a3cfc49880a904020372054c1b70b6616d42d68f3f12620ae42998a330b22034412a909910e2372405487a502be021a0dbc5b30b6a16b479f8931057214cc5198a510b221494068809901ba080442982d510e206dc12e8583010e361431f88d7066e0b120dbc2b50b6a14943ba82df0662195c405831a836b14d406e81b50312149406881b7138a00e449741b7816206d62da85b30b5a3cfc01380dd0a6616d42d685b31e7e062429280d1036a14f404c81bd21fa00e40db41bd920606cc0058847056e15a41f78746836b16d42d685b31e7e03742928987126221c410080d1024a235a0d9d08b001500d62c882f70069066e7cd9011035906064ae80dc82f730f4073c0e71705055e25f8fef1d461352034c4e500d104ee25f877081e33f742fc40998132256a046c08d02f6284205ac4bf21620b5428b80b50a0e141421b8e1508f60c2205ac4bf21620b5417980b50f6e047c2da86951ad10236046853f1429023650a808d123a230c2e780ce811b023416a8a15064e03c47ae871d0e3e1c8437286df0bae284c2938157055a14d450a859309be12f409d835b047e09f4461851109d61a1c1cd843b13ea01242a3859f112d03c61938a1303020a2407841818a4e023416a8a1502af011c46140f1811a0b9c50a82d50662284c29384bd0a3208fc28e86e30e4240840da833506e21b9437987c701e2159428888c281e303c420b8156811b26d40bd8a1113ea284c007808d118505ee4fa800f0892230c28a85170f92284c293802d058e2b3454041799ba6160c1a04177938621b44c18a39148e40e44fd4173809a3b6c26e4171840a)))) (q (q (ReplayFast.packedGroup 6 0xec1b542198446185c2c3850283f333ac596819519d107ce0ca819b16e906766b281b71705034e2c3868b0a0e140c10c8e1a8133034c0fc8099033a06540f98b0e833b355c2418c908133069c0ce809883f307e40d3819d16dd07e65c081951ab5034e0f580d3035a07e20dec1bd16aa08ee0de823b1a8908fe62e88f8847b003c11e8195002908f6007859119521ad43578673011e08f450f8a93069e157c263423d9fae07fc06b40158252021400a423b834e350a043c001010e1d2c31e81bc8473149c46b40c382ee030a118c4b3048a40720e3c1c702e908be19681550b71085e29a8f26841f06d42fb8c2084173abc6df41cf89c6139c5af800105523b920dec1cf034206f45ac41cf839e2d72104c1ef183d08160b89105002d07f609d8f8683f70c9c565802c83f332646b784831ad907de5728c3d034230d20f9cb7d09062e020f8cd3d16b206dc6a141618c1605320afc19310fd036e0ea80da81a304ec00b815f02c2153a033c4a30a22019a01fc3c7007e034485641ef95be06dc61041eb970a25bc58841e5979e34ac12b8ce483c7319c0a28cb483c306845fe41df911a268c22a41db811e05dc45f41cf836a3532054c13b0151001e1d68006837b0ecc00341b78762001a0dac3b5000d06b61dd8006834f0efc00341a1876e001a038c071000d06761dc800683370ebc0034195877a001a0c9c449000d05de28a800682eb120425740178926005a0b8c497002d05be24c801682c312ac00b415f895a005a0abc15f002d055624e80168277117400b40f194c203c2096c52721c5047e1138cfa823713144f640f9826207c207ac7471bae320201fc4bd0b26168c01f83c708b61b9c32486e91be903ce25f90b0814f128425180a681d7167c659409d813a001a06eca6703a2282206ac1310242307a012cdbb04420f0401240d18946003a067c2b705762482060c43f002d02e64168a82816f149c47540a98922005a053cd55002d02961c88006814734cc675825717b10266585848316d502462d98782811704a455440358b4a00d2044c49b002d021e6a2823116a9017e003844d1d46193a00bc08b0122001c0448391010e005c45680a31131005e048800701120e441ee844d014e110400b80710152145428b84bf00be2e0a044c0870132001c4ea8995127e0b4c05288e4810f024400b832d0132001c043838f0722275429a8d6911ca03d40448a72810f02441ee8099000e14d402e80b711ca22b44788ca90d62175c3428086816f02441ee809900ba02a2044c0370b3e0222054c00700e2024405384410a2a0f0c34686fb08fa021c29f884d1515029e0488099000e277c005800f05a604a41c88f92814b01c406040a3813204a422b8fd705a6214204fc3cf000d024600b85c712aa294c52e898b000e11344798129013e167c46f80910a2a30f47e48b82813f02644e585c7002e0cb47188a5f02fe237a04cc189011502464c880068117022c0488a1912e2001c50b808d08920214379811b14350246045808d000e231428a84bf0a2e25c400b80710252017c57481151e922524077405f8122152c2d9805e812f0cbc0ce408b800e022c00586071159023e287800680bf16d402f408b8116023c003801700f2025c52e80870b46164447782bb0a2a241204bc01700f2021c47985a30b22074478583610d9e0214529408f800e251c1a180a3014d022e1278027002d01de22180068087072c72880430329013e3008612806b149c0bc4017810e168c03b808b009e00d404785910baa2314097891f012e286400b8a1b105a1b7204bc0350f9a04b2047c03512e203ac456408b80ee013c01a8961136e277c45d85910c0619ac41689e280ef013c01a886110660aec42c8885100e021a027c087009e221442585a30a4e0afc43b404f810e00d4045808f009e247c03b8331143616442d180350a4e14f4307857904860232027c08b009e251c0478591010e168c03b8331150e149c54f88ee809f023c2c8808b010e025c027833100ef0b5428c824b1fb241a429a8ac7064e01dc18180f71b7e3e1c6b4811f0705013e29a8ac7039e168c16a862b211e149c54581710a2e013a04bc1cf012e0d3c335882d1295025e01a80a2811f00d44b8800b039e021c2d180b10a4e023c36b866b18ba22b2045c0870b4600d4045800b12e2020c047c58f1329022e2d1852f0b221b5c3358035011603545b0408b806a17240464035831200d201cc1ad000d00d60038087006a002c44089df001e07943fe82d30cae19643fa86e10d660e3c1c8846914ba15fc29988ef1ad214540458a84806b021c00380390b46001c04b803510b221dc3fe82d3025202140bc84570cb21b74292838f0d6611a46b4857f011e220a04bc833000e06b40cd86cf010a2752047c513011714fc34f40399096265442f88ac806b07940d386090ca602145db89d48057003c094800a800f00ac01a8097000e291c4c18a3914821cfc35686cf0312293c0ed89fa800f00d401c8dbf0116023c50080391b7e107425f85171ad2037404882c71f1a027c003874a811f00e46df8035097e10740458e310b62145c102808f05aa0292045c0391b7e00d46b4805b0a2e1074045853105de0c9c0ab808f0e4d022e02d84bf0276086c1048327011e0292015c0b9013202a401a8039093a00ac6b48dbf0a2e) (q (ReplayFast.packedGroup 6 0xc2c00e8061025e1daa01dc00506160144297852700762464292801d022e362c0449094807700142cf852520ee0074293852d00a6045c0aa813101120c2c420804d044229ac01d841e80a7007402980891f2e1ad432d82e503fe008e002859f0b8e008a029c00506162742028c17900390136002830b00b900de002859f00ca0902002c051009a001409888b30b8e1684007800715be01c43b3883111da07345fb8db711c6014c00281311166001c01b8ade80a7001409881cd17ee02f41128e550d26282a028c005024201c42fe802b11660a342bb8193048a1284048835b16bd0136026805102520072028c005026222cc008c011000f3f94443807d00f6307c61280c7003e001c1d58c20809b001409888b3003a0484026883711ee02140e686cf17ee005425c854b1b6e00de0d680371b320352026c01d010a013400e8005024203e444f8178809b1c74367800502420cac02688fb007220e2026c005026222cc2e3853f201e30ac198836b06da36dc6cf401180e22b7a002c005003a013402880110326022c00285c712aa1684286804d00a20044251824503923cd436985d7032604b43668d7f03120cb452c8605055a0dac19886f911662762008c051000a01342e385a10a1a06244aa832d001e014c40080110d5a01dc4e6859501fa299a029c00f0b8e06244aa832d014a27344598a6502fe2382008c5c712aa004402940518b8e25540088051001e435448a8053805634f40998c2480a3001402685c70b4214344aa81c9003a064c25c86cf0d5a1cfc52d806d11661faa026c1d7004e05540ab805101a10016059844d065a171c1b980b3000a0134029818116b232d40a48c670b8e1684269805880a70cb42e3837301660014029804d0b4228fc269815500e2027c239847713e2289c564815b1e910016059832d0b8e0db401385a1000a370c2648133049a07145378142800b009c2e385a10a1a0cb41b98081016611341b6829d02ce0d0c04f847308ee039c839825f0b0207d4002818101b500160008063089a060c0b583cd00e20a5458b800512cd039e226809f08ee0932040c081004d034e1d5809e80b311dc04f403b8a2202d200ec00b0326007201bcadf036a308200ec01d08ea002c01d830b0122002c01b801d007622d420e88b12046128c185875d115611dc02c8131105604840f780f480b3171c19687bb045e113426781f0807700dc00e847708e201644588517007501660588037003a3304455805908ea11c429d84bd0d0e206437983c50d5a05bc7cb880101ce048201bc059003a11c403880370eba2b4c5c1844d1c96050c6fd811915d21634039c75d15a6171c25f85331b62363c5a0828d041a018201bc00b003a11d403885c70b3e02445ac844d1c9601cc6fd8adf116614cc6d88d8f051a00dc0304073803a167c038800b08ea02445ac859f083a034c03982250d9604f4746836881a72d7c5258697135d02460248fc91d9238342a5888701023f7c0f280910ed50166286875d003a11dc23882470077170c7c3401d8076007402c817701cd01660058059039200ec00e84b90d9e1ab40bb85c7115620040aa87df004d01a6038819508da22aa02cc03b0a1a00740488011008a091c25f811509b1012e02c86628077007401d80710096075c2a580d30eba3edc5c1906315f60364214842d04321424034826f12c9034e2e3859f16b2028e4aa844c8097007419685c70122036c083801d0122036c196803b00e2171c3ae8fb70bba097c47e80a304660d4c09e804b04de2e1c4b485bd032e2e12051c5c703621132048c32d00923b2470688250122009a01dc01d065a171c01d80491d9238342a58825110e0dcc048859f0146224201dc01d065a171c01d80d301b6040c083c59f06e6041c2e5844c820741cc19685c701ce24f43dd8a9681cf22ac19685c7014a1eec45440db890e0c1c2cf8b83029231fa069c03b003a0cb40e4818f026e14942e0800b20fe22d201dc00b0076289c0d29063085210ac45a847f182a128c09d403b8b3e177401d80d920c605ea01dc59f0bba00740ea81d706161d6c455800b01b622d401d80e70d261cdc214847f043204ec06984a31a2222c201dc1c9187a2a3c349876d018100760988249003a238c02b8db70a962c94129803b06ba167c2e3807117062ba40818df10d26057c33283f303d60222129c1770077092400e854b00ae238c2cf830b026204844518865185a07dc5f282e908de185c609401d801600ec124859f0262007402285dd02c6094c0e6815d04ab05dc090425382ee20aa0aecad7032a05720b1c44d07fe0ff484a401d8616167c00580491d923834443807b00fa0074062821d02c6073441d882b04a305dc05141638262058c0908bfe849304c42e385a10492289c44381e301790926098854b10ca069201dc1310b8e0cac124824d10ca0694764803a849b171c5138ec905990926124854b10ca167c098800b04960484455882b187a2b940ca80f4849701c40bb8b82849304c4124804500923b2470680288493167c22688870a6e11642ee83fd1ad2091e0478177116109160c9902282bf05dc84a85b50b8e057c15b824482bf00ac0c9875d212a1494098815f0ada128437d86d50972072403885dd17063304238844d07ea07ac00b42459e7e1daa121c131048301c40bb8ae88077) (ReplayFast.packedGroup 6 0x14340108003008a306a010c50d186a07dc0cd8fe51865000e03480050006302c0208c3300b60df401080291d2a13ec237809a808306547068ae4800707fc034800318660654572807b003e03bc7f04003846a01a40ff850d1d2a018c28080551826000c0f3804100c101a62ac8c3e80c70df43318e9480c3023c08f40418082095c101404580c212fc03185051fde0a7c23b80050e8638bc0224063800a018425f8c3d0042364c16381f70a6a2104239807f1c4a11dc4d0811a80c3001403081730a6a0b1a030c005187a2b940fb819518662b146cc405d80f216a201ec03d001d015e002830c803b0074418403d800a005c046859103a23c2c83f86d90ce6317405b40178052002c00b805d007a013e02c859d05aa0ca44aa831d131205440ab80b10946122201ec005001600a401b859f007a229412580490a9638347648061108a025c1288900807b002c02e8017006e074478586cf0d7200f416a8c0502a2015a01ec0050052167c0ee8bff04aa332a00bc037001600a400b82f51982001401482f5111a2bec1b182ab054e0a0c4d181c50e0a3cb401e8475027605bc1c28f66807b128c0ba8c97199230ec6988d191a4e35c40d180ed02d23a2c085806303d21854703854902b1005e0028331006e002c00b804f007a26b4046403d800a01a47ee803d02ad01a60028317008a01a40e880491c1a3b2413b89010ba20514049406982a212e436786b900af3e040ab404f800a00dc005802900b2015c030884507ce2ffc0908177090d005e00b8331006e002c0148057009d01860e6812717fd013e002804503a601245ff8c870cee01ac0504017800a00dc005804f007a055409d80170652066201ec4a3038e00f2027c0051fba3b1c022403d800a30ec63e8145028e33244d48b80806f0014091800b006e2aa404688ab03a201c442e4037800a00a402e82e70262059c091800b006e167c01e804f10ba07444528fc90495013e02781d11e16321c368878102c1013e0028071114900f601b813105ce059c091800b039212e4368860b029a00f40d5810d009e03fa01ec0290392002c25c86d10c16053c36786ad0b3e01a464c40378262055412f800b030a00f4088816d033e28fc4a480290b3a16e42928037000a00a42cf81d1114a01c40308b2d00ce08d45a6829b01de087a036c005020203c2033c0671a3608dc11a8b3d00ea05f2033c22b0452089c5c180751a650186030802880cb02f461e40618b3e2e0a02ec005061a00a202cc01d1091014e08e89488053016465a802900a606944118b5900e201740b6818d00c201942cc85b9099e027c239846f1a96005c251803e80cb00140298029034a016465a805d03163f74839816d10462d646a6823b0b420654239846f075616b469e8017041603a47d14061800a014c5ac802918ce051c02c800b00c208f46a64061800a016465a80530052069402e818d1fba41cc41185990b7238c426780d280530014029847703e2004c612838f16b208ec02c8cb5037229847ee86c3179e0e846958071020a134c12b8029015a205a02cc05316b2052c1838c250026016202ec00500a62d640ee8131196a052c612405380922f3c2a58cb51f923f94706807d1d92309469e8ce5018a34ac0f180ab15a611dc23a85eb05ce350c6a584711c2e18c41bb8421074a0a1c26f8e1300010146038817716b9013604e850d0b3e03ac42d81b7196100fe47687cf116a23fc29382be8077003c005802b1f2500e601c800b001e00fc1c790d500f214cc4a98d691526023c01d800514461644057853b152900fe01c803f001e054c005403f8a5e14b44a9807914d100e6005888b003a04ac01c403b8b4a2a5201cc035152900de557907e804701c473b8c5c803b0074002808d0576003c0c980e0803b00743b388b90b8204840028131011a072c011800f03ba064c550879f17fe03840418151089a167c72c82d90199008e0028944803b23b40078005011a3ef43348d7f126e23aa002c0230b8e0cb43dd803b003a16442d480270fbe14d40aa804d0fd6001446e88eb11d200fc47640058046171c19687bb004e14d402687df02aa001401d800f006e296452b806714b500de01185c7065a1eec013803b001e111403240058046001429a8026800b00ec00780050046171c19687bb0616272422288b9003a1644026822f13b2169c28880e300ca244a011c03b000a0c2c00e8051007200dc4e480610a66425404485a701be244c01189db03fe08e201bc03900a20014098803b001e167c00e8037024a21cc299819302ee1eac038824b02c6219472d80730bb900de00e803900a204c401d805310e614cc84a85b70112169c0978037107d014e01c803b001e00740e68f9b0cb21834038814e807300ec00780050616007409088b910622edc32c86d50071014601d800f003a11140298051024220c40d48bb680a700ec00784450a5a0f740028131061600740308857039a0764550886b154d0146296801d00a601742d2805121f9017601d800f003a250c04a887c80a70f7429a804d00a600142cf8535009a04c401d801d1c4e29fc10b805c80a700ec00784450a5a00742d281d910f612f40294065800a167c226809704950176002830b09be144463580b48077007401d81290afa15ec7ca801c80770074094803a80a714ec07d4051800a))) (q (q (ReplayFast.packedGroup 6 0x3416a80030b46009401180b11496149c01485c100c622c402181d10b2620ac10a801e8053003c0588527004a000c2d1802900ca266404d82bb0b1e21d2014c00f0162149c012835b0006292c0118327001a006c16a8511008e348c621822d0262025c5c34003804a008c193800f007e00344d780610a220aec058835b0a76310c69b8131015601e400180870015009601181fb0019008e02a800f0016064c001809d110e00740e88009195e2aac556827310e9007601e8063056e007200fc15500f204ec0ab81711faa0812007c01f001e01d40128525006a14b402d807300f21eac121401f801e01d40488024803b01c40bb80ba801f007400780850cd6009401a823f039600cc296888900f202da00ec0230b4616440e88361005243c462e801f015e007403c88dc8053074433886d5032612e200fc2bf010a007a011c029007e00e40e88022805301d401a8036804b05e42bd857d1f2900860e881091e1500060278000803703dc00040198b3e0002009c075002621d200ac1510426055a009c9eb00e90046222806a801b015c000400985720aec44840078012001c09882b9049e01540348aa317ea022c06f80ac801301d400381310012003410082e50cb21acc03890610b06030a006c0690262001c004808b000201d40428609029a04e42cf8c03002a01bc02b81a703c20574001846f06fa03cc75f40098002018c03480ad0b3e05dc6014007818238a429585a50242012c002c1ed0055000600080050a2e001c23b8fee800300046188007800a000410d8517000e001400085a10b5a06ec25f80d71ad201fc0e08024800f00240028007001a000400882fd097e06fc00040118002006423b850a801b001400480070a2e00041818a6d0b42204c2d68089074e01fc3b440078386001428b8009000a001c1808000800f0014003850103790026004844d013a024c24f8045004d00260008007000a00240de800d05f211dc618400d8012001c23781bc8013145c0024007800a383406b4005801a004c0038b55002216845ae81bd0b5e16c40cd8005089a073c5a98b170166100450680088023001c0098599002204c402980a3013d0046286800d000e2b7c006835b16be1fac0088a9b1532006c094803f00c20a4c0c98ff280370d6c5af8a4b02521faa003cfc9110e001c0108028801b01c40068013800211dc23782d506090036037800d036e06d40d080290036052c00980b504121664051813080270014000844d08020fc41fe803108ea050409f8013005e02a46118c271b822faa018c06f144e014c4c7402f802600244aa401b800a01bc0268cb9089a0fc41fe859900a6289c5fb8475005632dc05484a312aa17f2006c00d08ea319400d80051ff9006e0378029037a027c029820e801b00341ad8d46801b000481f800d129230842bb808d00ce00044a48c210e4e0e5c3ab89d30bed0036037809f1a7200ec22681951a8a1664037814b019a07ba002c001021e0202000c00d0002392c0a1802f1bf606bc66084770082087400d85a1000a16bc2d880830189006e00680011c96050c08c804113a6024c0d7802f043a00c400d844d0b32132c4a780c50b9602fa000c00d08ee010401481bd013e145c2648db113a6000408c804902860e5c1ca80c90e450106569800c8077027c04e804c804b16842d6805f1ad1007e36790f10ac23c2a006c0250016007c00688bd00ce0b4c25f85170a6613541c7803a801b007c00680411c61011629b8450808316bc2d88599104a0142012c01f001a064c0148887013a289c839825f1c6216b42cc8089017a13bc25f807e803f003400f844d005201240128000803f003400f8077001622f447b808f007e011429f80e504fe1e14103889a803f00340c98029017a06bc11189b90126007c020809d131d0106006808f03b601e40208c6080ef007c0068955004a1664002874b098202541d5404980ee019c0c9816514c9007e7e48887005201247f2800d00f6007c2a5807d000e064406381b307aa04a43c482cb0055004604c8038801b031403480110056064c0148887001900460bb81311852145c00840c5826201a4090808b17ed0306050812700e902d669f8d3903422d4a020c0b5113a0ae402040998a7e04d2043c4451325019e0c0844d0051012e2c7859100b100860c9802a8007008404380290006167c02580290b3e000c7e4806701960312033c0290b3e0084001846f21ee3d240898f868043021c014800301a2034c06780290006021c0688fc90b3e11cc069846f075603647098f2502620ca406085a7013204440c38f490b7207e429280670041034e1c483872162015a068d07300523f242cf80cb018a033e54b80cd92aa04c2065c1f3033903165b68d5d0342354a025d073026606c402540878b3a00a2002c005010d02f600281de8143001405040b7800a037205ac005019d02ce00287bc815f001440b40ad800a074a055c005019502760028abe813700144c24095800a2b12049c0050c7902460028922811b001449a408b800a1caa044c00505d9020e0028fbe810300146c44075800a0232039c005141101ae002896c80d300140ee4065800a25d2031c00511490186002897880b700144654055800a0b1a022c005118d010600288c8807b00144804037800a28a2010c03f006e05e401e400380ca) (ReplayFast.packedGroup 3 0x2c6028015007e018415d83290006048c04680b1001e26bc00d835b0a220c2429d8d3700da3332007c02d004d001e00580050662000c2fe8059015a04840038127064e3fa416a80a102a202c415d85270a7a011c10881fd0519002602a801c800b000c005800500b2048409380a10576064c01040058006003c00285a3001217043f18062800b243c4ce8061007e14bc2c78f5b0009003e005800f00c200fc15d8021088a01e44c9400f801e029c005400f8006002c091800f039207444108075002201ac0528230801f002c25a86cd1afe292c2e24007800e1daa004c05500e205dc37e801d00122d3a001c00f0016)) (q (ReplayFast.packedGroup 2 0x4a403a802b03a200142d1859110ea149c02e8e28800f000c000812900ea00ac0e880050b4616445768012800b0004001812900ea164447682bb005643c405c866a8003003400580030246001c00081c903a201840c98017089a221c41080088003003c4ce800b000a0cc40c98000801f001c002833105aa) (ReplayFast.packedGroup 1 0x32001c0018001025201d401581d1000a168c2c880090576048403c836111b9002600380030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25999 : (runProg 6 (evenMask 217) (s25999,get4 s25999 0) p25999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4570 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z875,(R Z5598 u106 106),Z875,Z875⟩,⟨Z1963,Z7079,Z1963,Z1963⟩,Z3425⟩,⟨⟨Z194,(R Z5029 u112 112),Z194,Z194⟩,⟨Z1128,(R (R Z5782 u106 106) u127 127),Z1128,Z1128⟩,⟨Z2295,Z7290,Z2295,Z2295⟩,Z3644⟩,⟨⟨(R u71 Z368 71),(R Z5195 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1389 u123 123),Z6761,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2658,(R Z7590 u28 28),Z2658,Z2658⟩,Z3837⟩,⟨⟨Z682,(R (R (R Z5356 u90 90) u100 100) u112 112),Z682,Z682⟩,⟨(R u65 Z1694 65),Z6875,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2946 57),Z4236⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4695 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R Z5634 u112 112) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),(R Z7130 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3455⟩,⟨⟨Z289,(R (R Z5072 u84 84) u127 127),Z289,Z289⟩,⟨(R u71 Z1167 71),Z6111,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,(R Z7401 u28 28),Z2401,Z2401⟩,Z3689⟩,⟨⟨Z436,Z5242,Z436,Z436⟩,⟨(R (R u93 Z1498 93) u125 125),Z6791,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2744,Z7631,Z2744,Z2744⟩,Z3884⟩,⟨⟨Z705,(R Z5392 u90 90),Z705,Z705⟩,⟨(R Z1789 u43 43),Z6896,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u124 (R (R Z3119 u122 122) u123 123) 124),(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4933 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R Z5682 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2041,Z7170,Z2041,Z2041⟩,Z3524⟩,⟨⟨(R u71 Z319 71),(R (R Z5115 u84 84) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z6714,Z1210,Z1210⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7463,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3741⟩,⟨⟨(R u107 Z538 107),(R (R Z5270 u106 106) u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1604 u127 127),Z6816,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u56 Z2832 56),(R Z7747 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4091⟩,⟨⟨(R u71 Z745 71),(R (R Z5447 u100 100) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1843 u44 44),Z6948,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R Z3233 u64 64),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5728 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7238 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3579⟩,⟨⟨(R u7 Z336 7),(R (R Z5141 u84 84) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6739,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2614,Z7517,Z2614,Z2614⟩,Z3789⟩,⟨⟨(R u93 Z637 93),(R Z5319 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1649,Z6849,Z1649,Z1649⟩,⟨(R u56 Z2894 56),Z7817,(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5483,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1928,Z7042,Z1928,Z1928⟩,Z3352,(R Z4483 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4623 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5604 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1971,Z7084,Z1971,Z1971⟩,Z3433⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5038 u112 112) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5822 u112 112) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2319 u46 46),Z7309,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3651⟩,⟨⟨(R u1 Z389 1),(R Z5200 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u123 123),(R Z6769 u28 28),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2664 u123 123),(R Z7595 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3868⟩,⟨⟨Z686,(R (R Z5363 u90 90) u106 106),Z686,Z686⟩,⟨(R u65 Z1701 65),Z6884,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2962 121),(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4719 u117 117) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R Z5649 u117 117) u127 127),Z973,Z973⟩,⟨(R u71 Z2010 71),(R Z7135 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3472⟩,⟨⟨Z293,(R (R Z5077 u84 84) u90 90),Z293,Z293⟩,⟨(R u71 Z1174 71),Z6289,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2427 u43 43),Z7418,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3696⟩,⟨⟨(R u12 Z456 12),(R Z5250 u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6796 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u62 Z2780 62),(R Z7688 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3931⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5399 u90 90) u112 112) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1808 107),Z6903,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u62 Z3181 62),(R Z4321 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4942 u90 90) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1051 93),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u56 Z2047 56),(R Z7192 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3534⟩,⟨⟨(R u71 Z324 71),(R Z5122 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6718,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u114 Z2589 114),Z7480,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3754⟩,⟨⟨(R u12 Z551 12),Z5287,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6829 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2839,(R Z7754 u28 28),Z2839,Z2839⟩,Z4103⟩,⟨⟨Z758,(R Z5454 u106 106),Z758,Z758⟩,⟨Z1893,Z6976,Z1893,Z1893⟩,Z3318,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4994 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5737 u112 112) u127 127),Z1108,Z1108⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7254 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3614⟩,⟨⟨(R u7 Z340 7),(R (R Z5152 u84 84) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z6746,Z1358,Z1358⟩,⟨Z2632,Z7541,Z2632,Z2632⟩,Z3806⟩,⟨⟨Z653,(R (R Z5326 u90 90) u127 127),Z653,Z653⟩,⟨Z1653,Z6856,Z1653,Z1653⟩,⟨(R (R u56 Z2902 56) u64 64),Z7831,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4160 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5490 u112 112) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1946 u46 46),Z7056,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3373,(R (R Z4499 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4647 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5612 u106 106),Z940,Z940⟩,⟨Z1977,(R Z7097 u28 28),Z1977,Z1977⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5057 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5843 u112 112) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2342 u125 125),Z7372,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3663⟩,⟨⟨(R u65 Z418 65),(R Z5210 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1481 93),Z6777,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u56 Z2673 56),Z7615,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3876⟩,⟨⟨Z692,(R (R Z5369 u90 90) u117 117),Z692,Z692⟩,⟨Z1723,Z6888,Z1723,Z1723⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4911 u84 84) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R (R Z5659 u100 100) u117 117),Z980,Z980⟩,⟨(R u71 Z2018 71),Z7143,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3501⟩,⟨⟨Z298,(R (R Z5083 u84 84) u90 90),Z298,Z298⟩,⟨Z1184,Z6445,Z1184,Z1184⟩,⟨Z2463,(R Z7445 u28 28),Z2463,Z2463⟩,Z3712⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5257 u100 100) u127 127),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1553,Z6805,Z1553,Z1553⟩,⟨(R u62 Z2792 62),Z7724,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z6912,Z1822,Z1822⟩,(R u126 Z3203 126),(R Z4331 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4948 u90 90) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1077,Z1077⟩,⟨(R (R Z2079 u100 100) u120 120),Z7200,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3563⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z6724,Z1235,Z1235⟩,⟨(R u114 Z2599 114),(R Z7491 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3760⟩,⟨⟨Z599,(R (R Z5294 u112 112) u117 117),Z599,Z599⟩,⟨Z1635,(R Z6839 u28 28),Z1635,Z1635⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7768 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u12 Z777 12),(R Z5460 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1902,Z7003,Z1902,Z1902⟩,Z3326,(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5001 u100 100) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1118,(R (R Z5761 u106 106) u112 112),Z1118,Z1118⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7263,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3618⟩,⟨⟨(R u7 Z344 7),(R Z5167 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,Z6751,Z1370,Z1370⟩,⟨Z2642,Z7571,Z2642,Z2642⟩,Z3826⟩,⟨⟨(R Z673 u30 30),(R Z5344 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1657,Z6861,Z1657,Z1657⟩,⟨(R u57 Z2935 57),Z7847,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R Z5505 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,Z7069,Z1951,Z1951⟩,Z3380,(R Z4527 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4658 u112 112) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,Z5627,Z956,Z956⟩,⟨(R u7 Z1987 7),Z7107,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3449⟩,⟨⟨Z269,(R Z5065 u84 84),Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z5989 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2347 u125 125),Z7390,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3671⟩,⟨⟨(R u65 Z427 65),(R Z5218 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1490 93),Z6785,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2735,Z7624,Z2735,Z2735⟩,Z3880⟩,⟨⟨Z701,(R (R Z5377 u90 90) u106 106),Z701,Z701⟩,⟨(R (R Z1760 u100 100) u106 106),Z6892,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u124 (R u108 Z3114 108) 124),(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4920 u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R (R Z5667 u100 100) u106 106),Z989,Z989⟩,⟨(R u71 Z2023 71),Z7156,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3512⟩,⟨⟨(R u7 Z314 7),(R (R Z5092 u84 84) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1197 56),Z6529,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7451 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3735⟩,⟨⟨Z493,Z5263,Z493,Z493⟩,⟨(R u93 Z1580 93),Z6811,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2825,(R Z7741 u28 28),Z2825,Z2825⟩,(R Z4075 u100 100)⟩,⟨⟨(R u71 Z736 71),(R Z5436 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,(R Z6936 u28 28),Z1830,Z1830⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4958,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1092,(R (R Z5713 u106 106) u117 117),Z1092,Z1092⟩,⟨Z2083,(R Z7217 u28 28),Z2083,Z2083⟩,Z3569⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z6734,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7512 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3764⟩,⟨⟨(R u93 Z628 93),(R (R Z5309 u117 117) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1642,(R Z6843 u28 28),Z1642,Z1642⟩,⟨(R u56 Z2885 56),Z7806,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z805 u76 76),(R Z5468 u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1922 u117 117),Z7029,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3337,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5014 u106 106) u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1124,(R (R Z5769 u106 106) u112 112),Z1124,Z1124⟩,⟨(R u107 Z2226 107),Z7275,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3633⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5174 u84 84) u112 112) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,Z6756,Z1378,Z1378⟩,⟨Z2649,Z7583,Z2649,Z2649⟩,Z3830⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5351 u90 90) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6867,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2941 57),Z4203⟩,⟨⟨(R u65 Z854 65),(R (R Z5591 u100 100) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,Z7073,Z1956,Z1956⟩,Z3386,(R Z4551 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4571 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u50 50),Z5600,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1965,Z7080,Z1965,Z1965⟩,Z3427⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5031,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R (R Z5785 u106 106) u117 117) u127 127),Z1129,Z1129⟩,⟨Z2310,Z7292,Z2310,Z2310⟩,Z3645⟩,⟨⟨(R u71 Z369 71),(R (R Z5196 u90 90) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1390 u123 123),Z6762,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2660 u123 123),(R Z7591 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3854⟩,⟨⟨Z683,(R (R Z5358 u90 90) u100 100),Z683,Z683⟩,⟨(R u65 Z1695 65),Z6876,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2947 57),(R Z4238 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4696 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R Z5637 u112 112) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),(R Z7131 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3456⟩,⟨⟨Z290,(R (R Z5073 u84 84) u90 90),Z290,Z290⟩,⟨(R u71 Z1169 71),Z6127,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2404,Z7409,Z2404,Z2404⟩,Z3690⟩,⟨⟨Z440,(R Z5243 u117 117),Z440,Z440⟩,⟨(R (R u93 Z1499 93) u125 125),Z6793,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2745,Z7632,Z2745,Z2745⟩,Z3885⟩,⟨⟨(R u7 Z707 7),(R (R Z5393 u90 90) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1790 u43 43),Z6898,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4937 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R Z5683 u100 100) u117 117),Z1046,Z1046⟩,⟨(R u56 Z2042 56),Z7172,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3527⟩,⟨⟨(R u71 Z320 71),(R (R Z5117 u84 84) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z6715,Z1222,Z1222⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7466,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3750⟩,⟨⟨(R Z540 u76 76),(R (R Z5273 u106 106) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1606,Z6817,Z1606,Z1606⟩,⟨(R u56 Z2834 56),(R Z7749 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4094 u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z5449 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1844 u44 44),(R Z6961 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z3234 u64 64),(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5731 u127 127),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z7243,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3610⟩,⟨⟨(R u7 Z337 7),(R (R Z5144 u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1312 u28 28),Z6741,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2619,Z7520,Z2619,Z2619⟩,Z3801⟩,⟨⟨(R u93 Z644 93),(R (R Z5320 u90 90) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1650,Z6853,Z1650,Z1650⟩,⟨(R u56 Z2897 56),Z7822,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4143 u84 84) u100 100)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5484 u117 117),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1931,(R Z7043 u28 28),Z1931,Z1931⟩,Z3353,(R (R Z4486 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4631,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5607 u127 127),Z917,Z917⟩,⟨Z1974,Z7090,Z1974,Z1974⟩,Z3434⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5041 u112 112) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5828 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2320 u46 46),(R Z7322 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3654⟩,⟨⟨(R u1 Z392 1),(R (R Z5201 u90 90) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 Z1427 124),Z6771,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2665 u123 123),(R Z7596 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3873⟩,⟨⟨Z689,(R Z5365 u90 90),Z689,Z689⟩,⟨(R u65 Z1703 65),Z6885,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2963 121),(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4905 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R (R Z5653 u100 100) u106 106),Z974,Z974⟩,⟨(R u71 Z2012 71),(R Z7136 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3489⟩,⟨⟨Z294,(R (R (R Z5078 u84 84) u90 90) u106 106),Z294,Z294⟩,⟨(R u71 Z1175 71),Z6305,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2438 107),Z7421,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3707⟩,⟨⟨Z459,(R (R Z5251 u100 100) u112 112),Z459,Z459⟩,⟨(R u126 Z1541 126),Z6799,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2781 62),(R Z7692 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1814 u100 100),Z6905,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4944 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1054 93),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2052,Z7194,Z2052,Z2052⟩,Z3545⟩,⟨⟨(R u71 Z325 71),(R (R Z5123 u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),Z6719,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u114 Z2590 114),Z7481,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3756⟩,⟨⟨(R u12 Z557 12),(R Z5288 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6832,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7760 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4104⟩,⟨⟨(R u12 Z770 12),Z5456,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1894,(R Z6993 u28 28),Z1894,Z1894⟩,Z3319,Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4995 u100 100) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R Z5743 u117 117),Z1110,Z1110⟩,⟨(R Z2161 u46 46),(R Z7255 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3615⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),Z6748,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2634,Z7559,Z2634,Z2634⟩,Z3808⟩,⟨⟨Z654,(R (R Z5340 u90 90) u100 100),Z654,Z654⟩,⟨Z1654,Z6857,Z1654,Z1654⟩,⟨(R (R u56 Z2903 56) u64 64),Z7832,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R Z5493 u112 112) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1948 u46 46),(R Z7058 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3375,(R (R Z4510 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4654 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R (R Z5613 u106 106) u117 117),Z941,Z941⟩,⟨(R u7 Z1981 7),Z7102,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3445⟩,⟨⟨Z247,(R (R Z5061 u84 84) u100 100),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5846 u112 112) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2344 u125 125),Z7375,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3665⟩,⟨⟨(R u65 Z421 65),(R Z5212 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1484 93),Z6780,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2676,Z7616,Z2676,Z2676⟩,Z3877⟩,⟨⟨Z693,(R (R Z5372 u90 90) u127 127),Z693,Z693⟩,⟨(R Z1735 u50 50),Z6889,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u57 Z3029 57),(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4913 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R (R Z5662 u100 100) u127 127),Z982,Z982⟩,⟨(R u71 Z2019 71),Z7147,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3503⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1189 56),Z6515,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7446 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5258 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1560,Z6806,Z1560,Z1560⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7725,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5431 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,Z6920,Z1824,Z1824⟩,(R u126 Z3207 126),Z4338⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4951 u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5709 u106 106),Z1079,Z1079⟩,⟨(R (R Z2080 u112 112) u120 120),Z7203,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3564⟩,⟨⟨(R u71 Z329 71),(R (R Z5130 u84 84) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z6726,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u114 Z2602 114),Z7499,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3761⟩,⟨⟨(R Z620 u29 29),(R (R Z5297 u112 112) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1637,(R Z6840 u28 28),Z1637,Z1637⟩,⟨(R (R Z2876 u120 120) u127 127),Z7798,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4123 u84 84)⟩,⟨⟨Z782,(R Z5463 u127 127),Z782,Z782⟩,⟨Z1919,Z7022,Z1919,Z1919⟩,Z3328,Z4451⟩⟩,⟨⟨⟨Z164,(R Z5002 u106 106),Z164,Z164⟩,⟨Z1119,(R Z5763 u106 106),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7267,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3619⟩,⟨⟨(R u71 Z361 71),(R (R Z5168 u84 84) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,Z6752,Z1372,Z1372⟩,⟨Z2643,Z7577,Z2643,Z2643⟩,Z3827⟩,⟨⟨(R Z674 u46 46),(R (R Z5345 u90 90) u112 112),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1658,Z6863,Z1658,Z1658⟩,⟨(R u57 Z2936 57),Z7848,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5587 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1952,Z7070,Z1952,Z1952⟩,Z3382,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4659 u112 112) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5628 u117 117),Z958,Z958⟩,⟨(R u7 Z1990 7),Z7123,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3451⟩,⟨⟨Z270,(R (R Z5066 u84 84) u112 112),Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5991 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2382 126),Z7397,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3674⟩,⟨⟨(R u65 Z428 65),(R Z5235 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6786,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2740,Z7625,Z2740,Z2740⟩,Z3881⟩,⟨⟨Z702,(R (R (R Z5378 u90 90) u106 106) u117 117),Z702,Z702⟩,⟨Z1765,Z6893,Z1765,Z1765⟩,(R u124 Z3115 124),(R (R Z4288 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4921 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z992 u28 28),(R (R (R Z5668 u100 100) u106 106) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2030,Z7164,Z2030,Z2030⟩,Z3517⟩,⟨⟨(R u7 Z315 7),(R Z5094 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1200 56),(R Z6565 u28 28),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2507,(R Z7452 u28 28),Z2507,Z2507⟩,Z3737⟩,⟨⟨(R u12 Z499 12),(R Z5264 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u93 Z1581 93),Z6812,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u56 Z2826 56),(R Z7742 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4079⟩,⟨⟨(R u71 Z739 71),(R Z5443 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,Z6940,Z1831,Z1831⟩,Z3230,Z4350⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4962 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z5716 u106 106) u127 127),Z1095,Z1095⟩,⟨(R u57 Z2089 57),Z7222,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3570⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6735,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7513,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3784⟩,⟨⟨(R u93 Z631 93),(R (R Z5315 u90 90) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1643,(R Z6845 u28 28),Z1643,Z1643⟩,⟨(R u56 Z2888 56),Z7809,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5469 u106 106) u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1923 u117 117),Z7036,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3339,(R (R Z4474 u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z5016 u106 106),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1125,(R (R (R Z5770 u106 106) u112 112) u117 117),Z1125,Z1125⟩,⟨(R u107 Z2230 107),Z7276,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3635⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1379,Z6757,Z1379,Z1379⟩,⟨Z2651,Z7586,Z2651,Z2651⟩,Z3831⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5352 u90 90) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6868,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2943 57),(R Z4208 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5593 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z7074,Z1957,Z1957⟩,Z3388,(R Z4559 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4587 u106 106) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z897 114),(R Z5601 u112 112),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1968,Z7081,Z1968,Z1968⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5032 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5818 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2316 u46 46),Z7295,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3647⟩,⟨⟨(R u71 Z370 71),(R Z5197 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1391 u123 123),Z6764,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2661 u123 123),(R Z7592 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3861⟩,⟨⟨Z684,(R (R (R Z5359 u90 90) u100 100) u117 117),Z684,Z684⟩,⟨(R u65 Z1698 65),Z6881,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2948 57),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4707 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5643 u117 117),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z7132 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3458⟩,⟨⟨Z291,(R (R Z5075 u84 84) u90 90),Z291,Z291⟩,⟨(R u71 Z1171 71),(R Z6131 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2423 u43 43),Z7412,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3691⟩,⟨⟨(R u12 Z452 12),(R Z5247 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6794,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2772,Z7672,Z2772,Z2772⟩,Z3886⟩,⟨⟨(R u7 Z710 7),(R (R Z5396 u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u43 43),Z6899,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4939 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u29 29),(R (R Z5686 u100 100) u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u56 Z2044 56),Z7179,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3528⟩,⟨⟨(R u71 Z321 71),(R Z5119 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z6716,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2547 121),Z7469,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3752⟩,⟨⟨(R u12 Z547 12),(R (R Z5276 u106 106) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1614,Z6818,Z1614,Z1614⟩,⟨Z2836,(R Z7752 u28 28),Z2836,Z2836⟩,(R Z4095 u112 112)⟩,⟨⟨(R u71 Z748 71),(R (R Z5450 u100 100) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z6964,Z1871,Z1871⟩,(R Z3235 u64 64),Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4987 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5733 u112 112),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z7250 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3611⟩,⟨⟨(R u7 Z338 7),(R (R Z5149 u84 84) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6743,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2620,(R Z7526 u28 28),Z2620,Z2620⟩,Z3803⟩,⟨⟨Z647,(R Z5322 u90 90),Z647,Z647⟩,⟨Z1651,Z6854,Z1651,Z1651⟩,⟨(R (R u56 Z2899 56) u64 64),Z7825,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z811,(R Z5487 u127 127),Z811,Z811⟩,⟨Z1937,Z7048,Z1937,Z1937⟩,Z3359,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4635 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,(R Z5609 u106 106),Z926,Z926⟩,⟨Z1975,Z7093,Z1975,Z1975⟩,Z3437⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5831 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2332,Z7337,Z2332,Z2332⟩,Z3658⟩,⟨⟨(R u1 Z398 1),(R (R Z5204 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6772,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2666,Z7612,Z2666,Z2666⟩,Z3874⟩,⟨⟨Z690,(R (R Z5366 u90 90) u112 112),Z690,Z690⟩,⟨(R u65 Z1704 65),Z6886,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4268 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4908 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R Z5655 u100 100),Z976,Z976⟩,⟨(R u71 Z2013 71),Z7140,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3498⟩,⟨⟨Z295,(R (R Z5080 u84 84) u90 90),Z295,Z295⟩,⟨Z1182,Z6307,Z1182,Z1182⟩,⟨(R u107 Z2440 107),(R Z7434 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3708⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5253 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),Z6801,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7695 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4055⟩,⟨⟨(R u7 Z719 7),(R (R Z5408 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z6906,Z1819,Z1819⟩,(R u126 Z3201 126),(R Z4323 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4945 u90 90) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R (R Z5698 u100 100) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7195,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3546⟩,⟨⟨(R u71 Z326 71),(R (R Z5126 u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6720,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u114 Z2596 114),Z7488,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3758⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5291 u127 127),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6834,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7761 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4106 u117 117)⟩,⟨⟨(R u12 Z771 12),(R Z5457 u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1897,(R Z6995 u28 28),Z1897,Z1897⟩,Z3321,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4997 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5746 u127 127),Z1112,Z1112⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7256 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3616⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5156 u84 84) u106 106) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,Z6749,Z1368,Z1368⟩,⟨Z2635,Z7566,Z2635,Z2635⟩,Z3809⟩,⟨⟨Z657,(R Z5341 u90 90),Z657,Z657⟩,⟨Z1655,Z6858,Z1655,Z1655⟩,⟨(R (R u56 Z2904 56) u64 64),Z7835,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5499 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1949 u46 46),Z7067,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3376,(R Z4515 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4655 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R (R Z5616 u106 106) u127 127),Z942,Z942⟩,⟨(R u7 Z1984 7),Z7104,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3446⟩,⟨⟨Z267,(R Z5062 u84 84),Z267,Z267⟩,⟨(R u7 Z1148 7),(R (R (R Z5849 u112 112) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2345 u125 125),Z7387,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3668⟩,⟨⟨(R u65 Z422 65),Z5214,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1485 93),Z6782,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u56 Z2685 56),Z7617,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3878⟩,⟨⟨Z699,(R (R Z5374 u90 90) u106 106),Z699,Z699⟩,⟨(R u114 Z1744 114),Z6890,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u57 Z3031 57),(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4914 u84 84) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,(R (R Z5664 u100 100) u106 106),Z983,Z983⟩,⟨(R u71 Z2021 71),Z7153,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3505⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1193,Z6525,Z1193,Z1193⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7448 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3715⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5260,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1574 u29 29),Z6807,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7726,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z4071⟩,⟨⟨(R u7 Z725 7),(R Z5433 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z6926,Z1825,Z1825⟩,(R u126 Z3208 126),Z4339⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4954 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5710 u106 106) u112 112),Z1082,Z1082⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7204,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3566⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6732,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7500,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3762⟩,⟨⟨Z621,(R Z5303 u117 117),Z621,Z621⟩,⟨Z1638,(R Z6841 u28 28),Z1638,Z1638⟩,⟨(R (R Z2877 u117 117) u127 127),Z7801,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4124 u84 84)⟩,⟨⟨Z787,(R Z5465 u106 106),Z787,Z787⟩,⟨(R Z1920 u117 117),Z7024,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3333,Z4452⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5008 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R (R Z5764 u106 106) u117 117),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7270,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3620⟩,⟨⟨(R u71 Z362 71),(R (R Z5171 u84 84) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1373,Z6753,Z1373,Z1373⟩,⟨Z2645,(R Z7578 u28 28),Z2645,Z2645⟩,Z3828⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5347 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,Z6864,Z1659,Z1659⟩,⟨(R u57 Z2939 57),Z7852,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4188 u84 84) u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R Z5588 u100 100) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1953,Z7071,Z1953,Z1953⟩,Z3384,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4670 u112 112) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z5631 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),(R Z7128 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3452⟩,⟨⟨Z271,(R Z5068 u84 84),Z271,Z271⟩,⟨(R u71 Z1163 71),Z6037,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2384 126),Z7398,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3675⟩,⟨⟨(R u65 Z430 65),(R Z5237 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6788,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2741,Z7626,Z2741,Z2741⟩,Z3882⟩,⟨⟨Z703,(R (R (R Z5381 u90 90) u106 106) u127 127),Z703,Z703⟩,⟨(R Z1787 u43 43),Z6894,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u124 (R u108 Z3116 108) 124),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4925 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),(R (R (R Z5671 u100 100) u106 106) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u56 Z2033 56),Z7165,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3519⟩,⟨⟨(R u7 Z317 7),(R (R Z5095 u84 84) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1202 56),Z6611,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2518 57),Z7459,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩,⟨⟨(R Z519 u43 43),(R Z5267 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1590 93),Z6813,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2827 56),(R Z7743 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u71 Z740 71),(R (R Z5444 u100 100) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1834,Z6941,Z1834,Z1834⟩,Z3231,Z4352⟩⟩,⟨⟨⟨Z88,(R Z4979 u100 100),Z88,Z88⟩,⟨(R Z1098 u30 30),(R Z5725 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7224,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3574⟩,⟨⟨Z334,(R (R Z5138 u84 84) u106 106),Z334,Z334⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6737,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7515,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3786⟩,⟨⟨Z632,(R Z5316 u90 90),Z632,Z632⟩,⟨Z1644,(R Z6846 u28 28),Z1644,Z1644⟩,⟨(R u56 Z2890 56),Z7810,(R u56 Z2890 56),(R u56 Z2890 56)⟩,(R Z4130 u84 84)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5472 u106 106) u127 127),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1924,Z7038,Z1924,Z1924⟩,Z3341,(R (R Z4476 u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z5017 u106 106) u117 117),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1126,(R (R (R Z5773 u106 106) u112 112) u127 127),Z1126,Z1126⟩,⟨(R u107 Z2233 107),Z7284,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3641⟩,⟨⟨(R u71 Z366 71),(R (R Z5186 u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,Z6758,Z1381,Z1381⟩,⟨Z2652,(R Z7588 u28 28),Z2652,Z2652⟩,Z3833⟩,⟨⟨Z679,(R (R (R Z5353 u90 90) u100 100) u106 106),Z679,Z679⟩,⟨(R u65 Z1689 65),Z6869,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2944 57),(R Z4226 u112 112)⟩,⟨⟨Z859,(R (R Z5594 u100 100) u117 117),Z859,Z859⟩,⟨Z1961,Z7075,Z1961,Z1961⟩,Z3390,(R (R Z4562 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4622 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z909 114),Z5603,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1969,Z7083,Z1969,Z1969⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5037 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5819 u112 112) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2318 u46 46),Z7302,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3649⟩,⟨⟨Z387,(R (R Z5198 u90 90) u106 106),Z387,Z387⟩,⟨(R Z1392 u123 123),Z6768,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2663 u123 123),(R Z7594 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3866⟩,⟨⟨Z685,(R (R (R Z5362 u90 90) u100 100) u127 127),Z685,Z685⟩,⟨(R u65 Z1700 65),Z6883,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2961 121),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4708 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R Z5646 u127 127),Z971,Z971⟩,⟨(R u71 Z2007 71),(R Z7134 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3469⟩,⟨⟨Z292,(R (R (R Z5076 u84 84) u90 90) u100 100),Z292,Z292⟩,⟨(R u71 Z1172 71),Z6151,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2425,(R Z7413 u28 28),Z2425,Z2425⟩,Z3692⟩,⟨⟨(R u12 Z453 12),(R (R Z5248 u100 100) u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6795,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7679,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R Z5398 u90 90) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),Z6900,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4940 u90 90) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u29 29),(R (R Z5688 u100 100) u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u56 Z2046 56),Z7185,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3531⟩,⟨⟨(R u71 Z322 71),(R (R Z5120 u84 84) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6717,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2548 121),Z7472,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3753⟩,⟨⟨(R u12 Z548 12),(R Z5285 u112 112),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6822,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2838,(R Z7753 u28 28),Z2838,Z2838⟩,(R Z4096 u112 112)⟩,⟨⟨(R u71 Z751 71),(R (R Z5453 u100 100) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,Z6965,Z1879,Z1879⟩,(R u126 (R u124 Z3303 124) 126),(R Z4429 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4992 u100 100) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R (R Z5734 u112 112) u117 117),Z1106,Z1106⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7252 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3613⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z6745,Z1341,Z1341⟩,⟨Z2623,(R Z7528 u28 28),Z2623,Z2623⟩,Z3805⟩,⟨⟨Z652,(R (R Z5323 u90 90) u117 117),Z652,Z652⟩,⟨Z1652,Z6855,Z1652,Z1652⟩,⟨(R (R u56 Z2900 56) u64 64),Z7830,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4152 u84 84) u106 106)⟩,⟨⟨(R u1 Z814 1),(R Z5489 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1945 u46 46),Z7051,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3372,(R (R Z4498 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4646 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5610 u106 106) u112 112),Z938,Z938⟩,⟨Z1976,Z7096,Z1976,Z1976⟩,Z3441⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5053 u117 117) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2336,Z7367,Z2336,Z2336⟩,Z3661⟩,⟨⟨(R u65 Z415 65),(R (R Z5207 u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1475 93),Z6774,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u56 Z2672 56),Z7613,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3875⟩,⟨⟨Z691,(R Z5368 u90 90),Z691,Z691⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,(R u62 (R u57 Z2971 57) 62),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4909 u84 84) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,(R Z5658 u100 100),Z977,Z977⟩,⟨(R u71 Z2016 71),Z7142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3500⟩,⟨⟨Z296,(R (R (R Z5081 u84 84) u90 90) u112 112),Z296,Z296⟩,⟨Z1183,Z6329,Z1183,Z1183⟩,⟨(R (R Z2451 u112 112) u127 127),Z7442,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3710⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5254 u100 100) u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1546 126),Z6804,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7696 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4056⟩,⟨⟨(R u7 Z720 7),(R (R Z5411 u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,Z6911,Z1821,Z1821⟩,(R u126 Z3202 126),Z4327⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4947 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5701 u100 100) u127 127),Z1076,Z1076⟩,⟨(R (R Z2078 u100 100) u112 112),Z7197,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3547⟩,⟨⟨(R u71 Z327 71),(R (R Z5127 u84 84) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6721 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u114 Z2598 114),Z7490,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3759⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z5293 u112 112),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6837,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7762 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4107 u117 117)⟩,⟨⟨Z774,Z5459,Z774,Z774⟩,⟨Z1899,(R Z6996 u28 28),Z1899,Z1899⟩,Z3322,(R Z4442 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4998 u100 100) u117 117),Z141,Z141⟩,⟨Z1114,(R (R Z5749 u117 117) u127 127),Z1114,Z1114⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7262,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3617⟩,⟨⟨(R u7 Z343 7),(R (R Z5165 u84 84) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,Z6750,Z1369,Z1369⟩,⟨Z2640,(R Z7568 u28 28),Z2640,Z2640⟩,Z3823⟩,⟨⟨Z663,(R (R Z5342 u90 90) u106 106),Z663,Z663⟩,⟨Z1656,Z6860,Z1656,Z1656⟩,⟨(R u57 Z2933 57),Z7846,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5502 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1950 u46 46),Z7068,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3378,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4656 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z5625 u112 112),Z943,Z943⟩,⟨(R u7 Z1986 7),Z7105,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3447⟩,⟨⟨Z268,(R (R Z5063 u84 84) u106 106),Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5865 u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2346 u125 125),Z7389,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3670⟩,⟨⟨(R u65 Z424 65),(R Z5215 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1487 93),(R Z6783 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u114 Z2694 114) 124),Z7622,(R u124 (R u114 Z2694 114) 124),(R u124 (R u114 Z2694 114) 124)⟩,Z3879⟩,⟨⟨Z700,(R (R (R Z5375 u90 90) u106 106) u112 112),Z700,Z700⟩,⟨(R u114 Z1757 114),(R Z6891 u28 28),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u57 Z3033 57),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4916 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R (R (R Z5665 u100 100) u106 106) u112 112),Z986,Z986⟩,⟨(R u71 Z2022 71),Z7155,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3506⟩,⟨⟨(R u7 Z312 7),(R (R Z5090 u84 84) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u56 Z1195 56),Z6527,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7450 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5261 u112 112),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1579 u29 29),(R Z6808 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2818 126),Z7732,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4072⟩,⟨⟨(R u71 Z733 71),Z5435,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1828,Z6934,Z1828,Z1828⟩,(R u126 Z3209 126),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4956 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5712 u106 106),Z1088,Z1088⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7210,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3568⟩,⟨⟨(R u71 Z331 71),(R (R Z5133 u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z6733,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7501,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3763⟩,⟨⟨(R Z625 u29 29),(R Z5306 u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1640,(R Z6842 u28 28),Z1640,Z1640⟩,⟨(R u56 Z2884 56),Z7803,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z798,(R (R Z5466 u106 106) u112 112),Z798,Z798⟩,⟨(R Z1921 u117 117),Z7026,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3335,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5013 u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1123,(R (R Z5767 u106 106) u127 127),Z1123,Z1123⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7273,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3632⟩,⟨⟨(R u71 Z363 71),(R (R Z5173 u84 84) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R Z6754 u28 28),Z1375,Z1375⟩,⟨Z2646,Z7581,Z2646,Z2646⟩,Z3829⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5348 u90 90) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z6866,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2940 57),(R Z4191 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5590 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,(R Z7072 u28 28),Z1955,Z1955⟩,Z3385,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4671 u112 112) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z5633 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z7129 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3454⟩,⟨⟨Z288,(R (R Z5069 u84 84) u117 117),Z288,Z288⟩,⟨(R u71 Z1165 71),Z6083,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2394 126),Z7400,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨(R u65 Z431 65),Z5239,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6790,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2743,Z7630,Z2743,Z2743⟩,Z3883⟩,⟨⟨Z704,(R (R Z5390 u90 90) u112 112),Z704,Z704⟩,⟨Z1788,Z6895,Z1788,Z1788⟩,(R u124 (R u108 Z3117 108) 124),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4927 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5680 u100 100) u112 112),Z1023,Z1023⟩,⟨(R u56 Z2036 56),Z7166,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3522⟩,⟨⟨(R u71 Z318 71),(R Z5097 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,Z6713,Z1203,Z1203⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7461,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3739⟩,⟨⟨(R u107 Z535 107),(R Z5269 u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u93 Z1591 93),Z6815,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u56 Z2830 56),(R Z7746 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4084 u106 106)⟩,⟨⟨(R u71 Z742 71),(R Z5446 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,Z6945,Z1837,Z1837⟩,(R Z3232 u64 64),(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4981 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1100 u30 30),Z5727,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7227,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3575⟩,⟨⟨(R u7 Z335 7),(R Z5140 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6738 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2613,Z7516,Z2613,Z2613⟩,Z3787⟩,⟨⟨(R u93 Z635 93),(R (R Z5317 u90 90) u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1646,(R Z6847 u28 28),Z1646,Z1646⟩,⟨(R u56 Z2891 56),Z7815,(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R Z4140 u84 84)⟩,⟨⟨(R Z808 u112 112),(R Z5481 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1925,Z7040,Z1925,Z1925⟩,Z3351,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z5020 u106 106) u127 127),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1127,(R (R Z5779 u106 106) u117 117),Z1127,Z1127⟩,⟨(R (R u107 Z2241 107) u123 123),Z7285,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3642⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,Z6759,Z1384,Z1384⟩,⟨Z2655,(R Z7589 u28 28),Z2655,Z2655⟩,Z3835⟩,⟨⟨Z680,(R (R Z5355 u90 90) u100 100),Z680,Z680⟩,⟨(R u65 Z1692 65),Z6872,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2945 57),Z4235⟩,⟨⟨Z864,(R (R Z5597 u100 100) u127 127),Z864,Z864⟩,⟨Z1962,Z7077,Z1962,Z1962⟩,Z3424,(R (R Z4564 u106 106) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25999 ok25999)
