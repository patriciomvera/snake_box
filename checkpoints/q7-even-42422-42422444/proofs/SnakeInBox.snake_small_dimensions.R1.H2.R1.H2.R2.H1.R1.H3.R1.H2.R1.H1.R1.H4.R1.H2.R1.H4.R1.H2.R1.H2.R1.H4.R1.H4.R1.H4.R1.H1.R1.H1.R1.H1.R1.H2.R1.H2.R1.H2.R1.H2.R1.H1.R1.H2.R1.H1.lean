import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s26368 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125359358738443) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 15705145516) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 7453178237092054122508) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 112711552868493) (lf 116560447045686) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 981896881167351862) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066907) (lf 7453223280784909303834) (lf 122610245066907) (lf 122610245066907)) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 819749700650844188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366643761306) (lf 1053962172994633800) (lf 103366643761306) (lf 103366643761306)) (node (lf 128108474425509) (lf 8560199070791429079082) (lf 128108474425509) (lf 128108474425509)) (lf 3391859)) (node (node (lf 121506840682637) (lf 15301247016) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503777987) (lf 1103475378334548006) (lf 15503777987) (lf 15503777987)) (lf 7449944113) (lf 100067101294603))) (node (node (node (lf 1204359) (lf 13691486236) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 954863182198259764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 941365585509941392) (lf 6125012668180596998164) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227925)) (node (node (lf 647199) (lf 116561118134336) (lf 647199) (lf 647199)) (node (lf 864788446912544912) (lf 7379562422871689527354) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803997) (lf 7674737332057157451802) (lf 14832803997) (lf 14832803997)) (lf 3522881)) (node (node (lf 116558702747780) (lf 8264979100320919928860) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732417495893935505438) (lf 15705342156) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407277777063) (lf 1044943977549987910) (lf 131407277777063) (lf 131407277777063)) (lf 10470121500)) (node (node (lf 4228112407) (lf 112163608395816) (lf 4228112407) (lf 4228112407)) (node (lf 7047028805) (lf 134701986283568) (lf 7047028805) (lf 7047028805)) (lf 1859763) (lf 13690634251))) (node (node (node (lf 2483134469) (lf 14630469672) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 125357210992692) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 6493992585651732906004) (lf 48933972254741) (lf 48933972254741)) (lf 3490077)) (node (node (lf 7600842271574581133446) (lf 1867980) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 169328347856932) (lf 1026937275755954234) (lf 169328347856932) (lf 169328347856932)) (node (lf 1827023) (lf 828753601907441700) (lf 1827023) (lf 1827023)) (lf 3178833)) (node (node (lf 102815008792731) (lf 8043735265026314502172) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620096901296) (lf 9150593986731289870426) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 8121032777) (lf 14228217940)) (node (node (lf 10625756950164884652048) (lf 125359358738472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314800843) (lf 134703462678598) (lf 129207314800843) (lf 129207314800843)) (lf 2105589) (lf 125356808290315))) (node (node (node (lf 145140367032336) (lf 16644407416) (lf 145140367032336) (lf 145140367032336)) (node (lf 95119232770189) (lf 1117009263874179124) (lf 95119232770189) (lf 95119232770189)) (node (lf 14899789974) (lf 891794094777991188) (lf 14899789974) (lf 14899789974)) (lf 3162411)) (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (node (lf 100617260679318) (lf 1053958873922830400) (lf 100617260679318) (lf 100617260679318)) (node (lf 141302345375905) (lf 891813892429758502) (lf 141302345375905) (lf 141302345375905)) (lf 3162463)) (node (node (lf 18143888187405) (lf 1117021360918298652) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692867) (lf 134702523645972) (lf 46734143692867) (lf 46734143692867)) (lf 131407411765419) (lf 112160655245323)) (node (node (lf 11208532131) (lf 981884785868357686) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 828743704692031500) (lf 1695823) (lf 1695823)) (lf 17249018049) (lf 119860458373131)))) (node (node (node (node (lf 155659) (lf 15705341963) (lf 155659) (lf 155659)) (node (lf 30239321546787) (lf 1008926174841929818) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040845519) (lf 828750301761896460) (lf 16040845519) (lf 16040845519)) (lf 3195149)) (node (node (lf 112711552966797) (lf 15704965174) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 1026937275487518774) (lf 11879702699) (lf 11879702699)) (node (lf 999920078253867162) (lf 747682206444732442) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506491)) (node (node (lf 29139004465157) (lf 819740897712701468) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685107373) (lf 1035953272043389000) (lf 12685107373) (lf 12685107373)) (node (lf 134155989721252) (lf 1044931877553029168) (lf 134155989721252) (lf 134155989721252)) (lf 3424633)) (node (node (lf 8117414157133615939732) (lf 1008906378532012072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453701) (lf 1103490771497566246) (lf 44535120453701) (lf 44535120453701)) (lf 7047094321) (lf 13691617291))) (node (node (node (lf 1335435) (lf 15302098972) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 864793387331960884) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 693635712381304852) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 1187975) (lf 15705047104) (lf 1187975) (lf 1187975)) (node (lf 105564995944592) (lf 9150449853951027707962) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690034767) (lf 828753601639006240) (lf 53332690034767) (lf 53332690034767)) (lf 3227973)) (node (node (lf 152835740327954) (lf 7379562406379015110684) (lf 152835740327954) (lf 152835740327954)) (node (lf 35738356162593) (lf 1026943874570649684) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 108857557303364) (lf 131407143297191) (lf 131407143297191)) (lf 1105972)) (node (node (lf 10805829783) (lf 123158993305640) (lf 10805829783) (lf 10805829783)) (node (lf 128107132035271) (lf 134703463465030) (lf 128107132035271) (lf 128107132035271)) (lf 2007269) (lf 15301246987))) (node (node (node (lf 10000375941) (lf 1916968) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 954873077803057204) (lf 102816082649251) (lf 102816082649251)) (node (lf 1531272257522401300) (lf 828753600833699860) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244321)) (node (node (lf 3288473613) (lf 119860995244116) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 53332690018337) (lf 7305703376888051138596) (lf 53332690018337) (lf 53332690018337)) (lf 3342673)) (node (node (lf 120409073885339) (lf 1053958871506911260) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602263833815416992) (lf 1035953273654001760) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 136904835916005) (lf 15033491552)) (node (node (lf 1008894837821505680) (lf 136354743648296) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8634058124478226456714) (lf 1103509466014089296) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2007229) (lf 1116994970222805003))) (node (node (node (lf 352267) (lf 13422362676) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 1117015860944044084) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526426865737) (lf 8191291198819703324692) (lf 66526426865737) (lf 66526426865737)) (lf 3309867)) (node (node (lf 1543675923) (lf 16644866168) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 8486484164185122619456) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 999900283486847014) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 1279039888305586188) (lf 13691617320) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1459212463588810756) (lf 1103512760522489876) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 130857655943338) (lf 1116978478823964700)) (node (node (lf 11476983971) (lf 112162669690938) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 7453151215494289850380) (lf 7449747535) (lf 7449747535)) (lf 3195139) (lf 15705145483)))) (node (node (node (node (lf 548883) (lf 136355146457208) (lf 548883) (lf 548883)) (node (lf 10847144907794660253730) (lf 1117012565899018330) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12396644407632502259728) (lf 828753600296828940) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162383)) (node (node (lf 7527046286980976582794) (lf 116560715481146) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 1026940574022451254) (lf 16040452267) (lf 16040452267)) (node (lf 15101305051) (lf 7305676349792728727578) (lf 15101305051) (lf 15101305051)) (lf 3277119)) (node (node (lf 10182981046450943836164) (lf 7084369465202851627036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12684992669) (lf 125358554316884) (lf 12684992669) (lf 12684992669)) (node (lf 57731273252903) (lf 936845485422542896) (lf 57731273252903) (lf 57731273252903)) (lf 3539321)) (node (node (lf 1302559) (lf 954865381221548072) (lf 1302559) (lf 1302559)) (node (lf 5436416071) (lf 1103512761730449446) (lf 5436416071) (lf 5436416071)) (lf 811091) (lf 15302230027))) (node (node (node (lf 1597603) (lf 1409064) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 125356808290356) (lf 7046766629) (lf 7046766629)) (node (lf 14295916739) (lf 6493974571253223391252) (lf 14295916739) (lf 14295916739)) (lf 3162395)) (node (node (lf 1302667) (lf 123158724870216) (lf 1302667) (lf 1302667)) (node (lf 3557187619) (lf 9150485882748046737466) (lf 3557187619) (lf 3557187619)) (node (lf 1576312102422429726) (lf 101165807894560) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3227975)) (node (node (lf 12282224791) (lf 8486367050803601473564) (lf 12282224791) (lf 12282224791)) (node (lf 106115557171377) (lf 1035953272848695380) (lf 106115557171377) (lf 106115557171377)) (lf 1071983720075411622) (lf 12214951990)) (node (node (lf 14966579351) (lf 125358553333800) (lf 14966579351) (lf 14966579351)) (node (lf 15570960585) (lf 134704133701694) (lf 15570960585) (lf 15570960585)) (lf 7986798647) (lf 125356539822091))) (node (node (node (lf 1237127) (lf 12886310976) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 116561923440692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134155184283796) (lf 8560036929110215540756) (lf 134155184283796) (lf 134155184283796)) (lf 3309861)) (node (node (lf 663569) (lf 15705210964) (lf 663569) (lf 663569)) (node (lf 101717107957927) (lf 9150593969139103825978) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457315872) (lf 828755801064947750) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539285)) (node (node (lf 8043492070650799079562) (lf 1026943870812553244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644342851) (lf 136355147186296) (lf 6644342851) (lf 6644342851)) (lf 1117020816129425608) (lf 15435874315)) (node (node (lf 1008911880453062800) (lf 105564659515444) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912724082829) (lf 1103512766159634536) (lf 114912724082829) (lf 114912724082829)) (lf 17181819102) (lf 125357210992651))) (node (node (node (lf 1400971) (lf 15033172020) (lf 1400971) (lf 1400971)) (node (lf 846773498580074636) (lf 1026922981836144694) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794139) (lf 7453250300183650320406) (lf 1794139) (lf 1794139)) (lf 3391797)) (node (node (lf 10403094675) (lf 819740897712603164) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1117021363334217792) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 891803990382641190) (lf 15369789635) (lf 15369789635)) (lf 3359079)) (node (node (lf 121506840682651) (lf 136350985551912) (lf 121506840682651) (lf 121506840682651)) (node (lf 12027736546106405347394) (lf 1103509462792863776) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1648378493358686254) (lf 105557411561483)) (node (node (lf 15235113123) (lf 112163072344128) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 8559955859918876213260) (lf 6375989319) (lf 6375989319)) (lf 3350935) (lf 128657088217099)))) (node (node (node (node (lf 1138821) (lf 100066027552796) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 136355146727544) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724066449) (lf 5682272796012252938260) (lf 114912724066449) (lf 114912724066449)) (lf 3293455)) (node (node (lf 647185) (lf 126456320278586) (lf 647185) (lf 647185)) (node (lf 4362477609) (lf 1026943872557383734) (lf 4362477609) (lf 4362477609)) (node (lf 15101305045) (lf 101165405241370) (lf 15101305045) (lf 15101305045)) (lf 3408193)) (node (node (lf 954848892909928580) (lf 7084387479601361141788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244511) (lf 128657491853402) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407277777123) (lf 108863999754308) (lf 131407277777123) (lf 131407277777123)) (lf 3383707)) (node (node (lf 6375612447) (lf 1116994970222805032) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 134701986070576) (lf 48933703852101) (lf 48933703852101)) (lf 2007267) (lf 102263641554996))) (node (node (node (lf 172037) (lf 12885426216) (lf 172037) (lf 172037)) (node (lf 10994520702000933650442) (lf 112163071459380) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728659) (lf 7305631310497920057364) (lf 1728659) (lf 1728659)) (lf 3293467)) (node (node (lf 1695879) (lf 136352864600136) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 125358017298490) (lf 12282388627) (lf 12282388627)) (node (lf 15101321375) (lf 936836689329520672) (lf 15101321375) (lf 15101321375)) (lf 3162443)) (node (node (lf 50031738740763) (lf 8043681221830785957916) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197695665) (lf 1117021364676395092) (lf 141300197695665) (lf 141300197695665)) (lf 7047274537) (lf 1671303)) (node (node (lf 53328528777233) (lf 1008926169741606952) (lf 53328528777233) (lf 53328528777233)) (node (lf 129206509478091) (lf 16442392644) (lf 129206509478091) (lf 129206509478091)) (lf 206716307161176) (lf 112162668757003))) (node (node (node (lf 145138219352068) (lf 14631141466) (lf 145138219352068) (lf 145138219352068)) (node (lf 97318390292645) (lf 126457528238132) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966907031) (lf 8560081965106489327636) (lf 14966907031) (lf 14966907031)) (lf 3260711)) (node (node (lf 10805715085) (lf 126458467762266) (lf 10805715085) (lf 10805715085)) (node (lf 101167352135846) (lf 125358017347648) (lf 101167352135846) (lf 101167352135846)) (node (lf 123710025212065) (lf 792724799788285990) (lf 123710025212065) (lf 123710025212065)) (lf 3391835)) (node (node (lf 1286173) (lf 1035953269090598940) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1103509461450686476) (lf 15235342531) (lf 15235342531)) (lf 136355080093896) (lf 16644137080)) (node (node (lf 2886000675) (lf 15302230068) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260748) (lf 6051198665889813790732) (lf 114362968260748) (lf 114362968260748)) (lf 2105593) (lf 954873077803057163))) (node (node (node (lf 9887580933094851559428) (lf 16643981364) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228259887) (lf 918844287360761910) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224209946) (lf 720660607338283034) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522869)) (node (node (lf 12013723795) (lf 1008892084880736284) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 1026937276695478344) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 936839987864404006) (lf 15504007331) (lf 15504007331)) (lf 3408241)) (node (node (lf 121506572230797) (lf 13690634280) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490512067) (lf 1103490771363348516) (lf 13490512067) (lf 13490512067)) (lf 16040911055) (lf 15301959720)) (node (node (lf 1315073083908046852) (lf 112163609215048) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14027448519) (lf 6272586616372495335436) (lf 14027448519) (lf 14027448519)) (lf 3383707) (lf 125358956036107))))) (node (node (node (node (node (lf 155653) (lf 128657893621771) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 136353133461624) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714443) (lf 693631314334793740) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 95118293049477) (lf 119858981978166) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1008918478931623990) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 6272640667264605274138) (lf 122610245001371) (lf 122610245001371)) (lf 3359035)) (node (node (lf 1220629) (lf 112161730035740) (lf 1220629) (lf 1220629)) (node (lf 846779546229620890) (lf 9150566955237920948296) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 134155989721314) (lf 101166881472560) (lf 134155989721314) (lf 134155989721314)) (lf 3252619)) (node (node (lf 121506572181645) (lf 126450682724392) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843527) (lf 1103478676869480486) (lf 15503843527) (lf 15503843527)) (lf 7449747505) (lf 102266124582923))) (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 981884780365135924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1008921229322190992) (lf 828747003763834900) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326229)) (node (node (lf 647215) (lf 119859653066816) (lf 647215) (lf 647215)) (node (lf 105564995961004) (lf 7822284280641524072506) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832738461) (lf 6125057710773940551712) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 1237015) (lf 1026922980091314204) (lf 1237015) (lf 1237015)) (node (lf 11732417495893667069982) (lf 136355146989688) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108608413863) (lf 114361558040656) (lf 128108608413863) (lf 128108608413863)) (lf 1105960)) (node (node (lf 6375596055) (lf 125357747929128) (lf 6375596055) (lf 6375596055)) (node (lf 5973352521) (lf 1103509463866605616) (lf 5973352521) (lf 5973352521)) (lf 1728691) (lf 116553870114827))) (node (node (node (lf 4630618117) (lf 15033172008) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 1035933474257109044) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522516036) (lf 738671706910261268) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522845)) (node (node (lf 1187857) (lf 15436709990) (lf 1187857) (lf 1187857)) (node (lf 169328347856916) (lf 8486457139288823463994) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826975) (lf 7305658340891777351716) (lf 1826975) (lf 1826975)) (lf 3211601)) (node (node (lf 120407194837147) (lf 8265096193911231774748) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620096901280) (lf 128658163056730) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 8121032745) (lf 14630838362)) (node (node (lf 10625756967207516225552) (lf 1035951066443415592) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 129207314768067) (lf 1103509465343000646) (lf 129207314768067) (lf 129207314768067)) (lf 2105565) (lf 125356808953914))) (node (node (node (lf 1138699) (lf 12214255668) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 125358956036148) (lf 103915728511141) (lf 103915728511141)) (node (lf 122059885166742) (lf 936830091722784788) (lf 122059885166742) (lf 122059885166742)) (lf 3195179)) (node (node (lf 14027202705) (lf 15705309280) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 9150539929242110165056) (lf 136902151184567) (lf 136902151184567)) (node (lf 1013431976714698912) (lf 909828290939273254) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277151)) (node (node (lf 1279039888305635348) (lf 11543150632) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11953868501719538221060) (lf 1103490770289606676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 129207851638955) (lf 128653329661963)) (node (node (lf 11476967587) (lf 125356540788790) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 666609714825691148) (lf 5436465227) (lf 5436465227)) (lf 17248821441) (lf 15302492171)))) (node (node (node (node (lf 286731) (lf 136354743648267) (lf 286731) (lf 286731)) (node (lf 30239724216359) (lf 125358956707930) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 720652910756888588) (lf 1712209) (lf 1712209)) (lf 3244301)) (node (node (lf 6346382602072256233604) (lf 105565599039546) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 8486457137089800208438) (lf 11879702695) (lf 11879702695)) (node (lf 999920078253801626) (lf 6494019610548032061466) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522875)) (node (node (lf 46731190509573) (lf 864776894657495068) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685107357) (lf 1117018065336205384) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 891809487940780080) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 125356539822120) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166964805) (lf 1103496269055787046) (lf 48933166964805) (lf 48933166964805)) (lf 1657385142991847472) (lf 116559775957003))) (node (node (node (lf 1597579) (lf 126454307012636) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 112162668757044) (lf 3288670247) (lf 3288670247)) (node (lf 6107603027) (lf 6051252713483388846100) (lf 6107603027) (lf 6107603027)) (lf 3277079)) (node (node (lf 1302673) (lf 13691846728) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 7822320309438543102010) (lf 1466419) (lf 1466419)) (node (lf 53332690034719) (lf 7674593220167616217120) (lf 53332690034719) (lf 53332690034719)) (lf 3342661)) (node (node (lf 152835740385303) (lf 7822284264148849655836) (lf 152835740385303) (lf 152835740385303)) (node (lf 175926223028272) (lf 8486511196778003169364) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071984270166999238) (lf 114355115524164) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 425995)) (node (node (lf 14966595743) (lf 15302492200) (lf 14966595743) (lf 14966595743)) (node (lf 13960290502) (lf 134704134553680) (lf 13960290502) (lf 13960290502)) (lf 2007253) (lf 136347495333899))) (node (node (node (lf 11074117765) (lf 16643981352) (lf 11074117765) (lf 11074117765)) (node (lf 129205167055019) (lf 981894675969933364) (lf 129205167055019) (lf 129205167055019)) (node (lf 134155184283858) (lf 747678906165018644) (lf 134155184283858) (lf 134155184283858)) (lf 3277089)) (node (node (lf 5435957261) (lf 123159530176596) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1026943872825819194) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 792723700276658212) (lf 53332689952801) (lf 53332689952801)) (lf 3391829)) (node (node (lf 120409073901723) (lf 1026940572277620764) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 128658163105888) (lf 1597507) (lf 1597507)) (lf 128108608659657) (lf 1867911)) (node (node (lf 1008911880453079196) (lf 128658296324136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8634058123378647646346) (lf 1103512764549021776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1810621) (lf 112163071459339))) (node (node (node (lf 614411) (lf 1671220) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 918836590779252790) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769417) (lf 999880487445659668) (lf 66526963769417) (lf 66526963769417)) (lf 3244337)) (node (node (lf 1812111379) (lf 136354877866086) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 1053962172457762880) (lf 16644513974) (lf 16644513974)) (node (lf 6913024035) (lf 1044936279760633894) (lf 6913024035) (lf 6913024035)) (lf 3490145)) (node (node (lf 88521223397525) (lf 119858310889512) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 1103478675795738646) (lf 1630279) (lf 1630279)) (lf 129207784521898) (lf 11543052299)) (node (node (lf 12013854883) (lf 954865387127341114) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 7674512144379207122956) (lf 5302214727) (lf 5302214727)) (lf 3227907) (lf 136353133035531)))) (node (node (node (node (lf 548899) (lf 10469310492) (lf 548899) (lf 548899)) (node (lf 10847144912193109426215) (lf 125359359361120) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 114912858317001) (lf 7453250294686092181516) (lf 114912858317001) (lf 114912858317001)) (lf 3211535)) (node (node (lf 139275) (lf 119859250413626) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 8486484158687564480566) (lf 16040452263) (lf 16040452263)) (node (lf 14832853205) (lf 7453250302382673575962) (lf 14832853205) (lf 14832853205)) (lf 3309887)) (node (node (lf 117108525670547) (lf 8043600157037493141532) (lf 117108525670547) (lf 117108525670547)) (node (lf 864795044787617948) (lf 1008926176989413466) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61029808136231) (lf 1044931877553242160) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 2214846491) (lf 981886979388424232) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745223) (lf 1103478677137915946) (lf 57730333745223) (lf 57730333745223)) (lf 811059) (lf 15704883211))) (node (node (node (lf 7158066364012550996100) (lf 426024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1035930175722176564) (lf 7046832169) (lf 7046832169)) (node (lf 14295916691) (lf 828750302298767380) (lf 14295916691) (lf 14295916691)) (lf 3195163)) (node (node (lf 1433739) (lf 15302459464) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 954875283671515194) (lf 3959873587) (lf 3959873587)) (node (lf 15101321435) (lf 1044936279357980704) (lf 15101321435) (lf 15101321435)) (lf 3260743)) (node (node (lf 819742003734659206) (lf 1053947876390469660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115557171361) (lf 128658163007572) (lf 106115557171361) (lf 106115557171361)) (lf 1908841) (lf 12483387450)) (node (node (lf 999887088878043286) (lf 1035944469373550632) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1663051) (lf 134705744511038) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 128655074705419))) (node (node (node (lf 1368199) (lf 13423181896) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 119860458373172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14967005383) (lf 828759098391920660) (lf 14967005383) (lf 14967005383)) (lf 3162407)) (node (node (lf 3288604689) (lf 136353669906516) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 1117018064396681274) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457250336) (lf 7453250308979743342630) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277145)) (node (node (lf 8043618172539944263818) (lf 8486511165991677591580) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033746499) (lf 1103463281961631756) (lf 5033746499) (lf 5033746499)) (lf 136355080093924) (lf 1917067)) (node (node (lf 1335331) (lf 13691617332) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 5534689831825006821388) (lf 121509793849485) (lf 121509793849485)) (lf 2097390) (lf 128655745875979))) (node (node (node (lf 1663115) (lf 1867828) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 7822284278442500816950) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 6051252716781923729434) (lf 52232909840411) (lf 52232909840411)) (lf 3424565)) (node (node (lf 12013707411) (lf 900805692213231644) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 981896882375311432) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 936839987327434790) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 86322065875085) (lf 100059182432296) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468229558448218178) (lf 1103473179177041956) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 16040943847) (lf 109960491499560)) (node (node (lf 8338730055520019054755) (lf 981890283426496576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 8781316788803793485836) (lf 7449731143) (lf 7449731143)) (lf 3449251) (lf 1117009264881107028)))) (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 837769590141796404) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085524113) (lf 828744804740546580) (lf 123709085524113) (lf 123709085524113)) (lf 3326223)) (node (node (lf 253963) (lf 15704997946) (lf 253963) (lf 253963)) (node (lf 11215908654132681310224) (lf 8486511180285328752694) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101305037) (lf 1044936278955327514) (lf 15101305037) (lf 15101305037)) (lf 3440961)) (node (node (lf 116558702747794) (lf 918836589034422300) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576148527) (lf 1117012568046501978) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608643271) (lf 114361557975108) (lf 128108608643271) (lf 128108608643271)) (lf 9060024331)) (node (node (lf 2080595991) (lf 954868679756480552) (lf 2080595991) (lf 2080595991)) (node (lf 5436416069) (lf 134701986119728) (lf 5436416069) (lf 5436416069)) (lf 2007251) (lf 102258474123275))) (node (node (node (lf 303109) (lf 13422362664) (lf 303109) (lf 303109)) (node (lf 1342097980609806346) (lf 954868679756480564) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698569923) (lf 720657310145576980) (lf 14698569923) (lf 14698569923)) (lf 3375389)) (node (node (lf 1433759) (lf 14228750420) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 128656552181818) (lf 12550824099) (lf 12550824099)) (node (lf 14967070927) (lf 1044923081460219936) (lf 14967070927) (lf 14967070927)) (lf 3195211)) (node (node (lf 85231410240267290920763402) (lf 8265042150715703230492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695649) (lf 1026943874973302874) (lf 141300197695649) (lf 141300197695649)) (lf 66527500755017) (lf 1671179)) (node (node (lf 53330676293661) (lf 125358956036136) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410282221763) (lf 134705744511044) (lf 120410282221763) (lf 120410282221763)) (lf 206716307046488) (lf 954865381221548043))) (node (node (node (lf 145140366835716) (lf 15033794656) (lf 145140366835716) (lf 145140366835716)) (node (lf 103915728511147) (lf 1008922871206674484) (lf 103915728511147) (lf 103915728511147)) (node (lf 14899888326) (lf 101165002375188) (lf 14899888326) (lf 14899888326)) (lf 3309863)) (node (node (lf 11879456909) (lf 15705260122) (lf 11879456909) (lf 11879456909)) (node (lf 101167352135830) (lf 8043735284817523802176) (lf 101167352135830) (lf 101167352135830)) (node (lf 141302345490641) (lf 8560081975002093977638) (lf 141302345490641) (lf 141302345490641)) (lf 3440987)) (node (node (lf 18143888236565) (lf 128658162548764) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1103512759985618956) (lf 14161633475) (lf 14161633475)) (lf 136355080077512) (lf 94568469200907)) (node (node (lf 3422871587) (lf 126455380754484) (lf 3422871587) (lf 3422871587)) (node (lf 990906280989769868) (lf 6124985642184786214924) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105569) (lf 981894679258415176))) (node (node (node (lf 1206973497100812292) (lf 102266795671606) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449485359) (lf 7822320307239519846454) (lf 7449485359) (lf 7449485359)) (node (lf 1558295504352788506) (lf 7305631313796454940698) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359031)) (node (node (lf 14161207443) (lf 125354794876956) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 1053958874459701320) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442819) (lf 1044926379995103270) (lf 15772442819) (lf 15772442819)) (lf 3457393)) (node (node (lf 88521223348365) (lf 116553870114856) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893181639) (lf 1103496268921569316) (lf 13893181639) (lf 13893181639)) (lf 16040911023) (lf 126453166161960)) (node (node (lf 125905692565667) (lf 981894681473007688) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 828747003226963980) (lf 14966989007) (lf 14966989007)) (lf 3178761) (lf 128657490919435))))) (node (node (node (node (node (lf 286725) (lf 1117015861950873696) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 981901278542774356) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972615) (lf 6051252709085342334988) (lf 14966972615) (lf 14966972615)) (lf 3326217)) (node (node (lf 112710479093893) (lf 123157516910646) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 125358017265718) (lf 7449468967) (lf 7449468967)) (node (lf 120410684874907) (lf 828753601236353050) (lf 120410684874907) (lf 120410684874907)) (lf 3391803)) (node (node (lf 46731190509587) (lf 981879287236476956) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816283967642) (lf 1026943873765343304) (lf 102816283967642) (lf 102816283967642)) (node (lf 1099005867797004452) (lf 101166881636400) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3375481)) (node (node (lf 6936696433977169445004) (lf 864791188308672552) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486430125394151096454) (lf 134702523793446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 860209) (lf 105564659515403))) (node (node (node (lf 1597575) (lf 119857237147676) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1008906378532012084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1008921229322158224) (lf 693635711039127572) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162391)) (node (node (lf 9961593105864873607178) (lf 123158187999296) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 97318457409680) (lf 8265006138411358617658) (lf 97318457409680) (lf 97318457409680)) (node (lf 8265136760400524181660) (lf 6493992592248802672672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178821)) (node (node (lf 1252030385236402194) (lf 1053944577855537180) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11732412989545260630046) (lf 1026940576035717204) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407143526567) (lf 1044949475108126800) (lf 131407143526567) (lf 131407143526567)) (lf 1409035)) (node (node (lf 6375858207) (lf 128656282812456) (lf 6375858207) (lf 6375858207)) (node (lf 7047094345) (lf 1103512762401538096) (lf 7047094345) (lf 7047094345)) (lf 134155586912434) (lf 119852807651339))) (node (node (node (lf 2483200005) (lf 1867816) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498147) (lf 1116998268757737524) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531272257522515988) (lf 6272640663966070390804) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178785)) (node (node (lf 139277) (lf 1917132) (lf 139277) (lf 139277)) (node (lf 1387137825643986964) (lf 9150539925943575281722) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843297) (lf 747687704002871332) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 102814874558611) (lf 1026937273742688284) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620096835744) (lf 1117018066544164954) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 7047028777) (lf 14630469643)) (node (node (lf 106113677893777) (lf 126459138850856) (lf 106113677893777) (lf 106113677893777)) (node (lf 8043708269824413548682) (lf 1103512763877933126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2105533) (lf 128655343173643))) (node (node (node (lf 106507) (lf 12482723892) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 1117012562409111604) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332425) (lf 7674737328758622568468) (lf 53332287332425) (lf 53332287332425)) (lf 3244331)) (node (node (lf 936845490254913676) (lf 136354475212896) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12886417590) (lf 8265123235300205346880) (lf 12886417590) (lf 12886417590)) (node (lf 1153045214564941984) (lf 936849888703545382) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3318163)) (node (node (lf 1279039888305635340) (lf 100067101294632) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1459205866317692932) (lf 1103496267847827476) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 130857656139978) (lf 1116978478555529244)) (node (node (lf 12013838499) (lf 1035927981396901942) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 666609715228344332) (lf 5436465223) (lf 5436465223)) (lf 3162371) (lf 15302492299)))) (node (node (node (node (lf 548875) (lf 136354743804024) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 1035947772606201946) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223439) (lf 7305631306099873546252) (lf 6510223439) (lf 6510223439)) (lf 3293453)) (node (node (lf 7526974222789667537028) (lf 109963645616186) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 9150539923744552026166) (lf 16040468655) (lf 16040468655)) (node (lf 990912328639266970) (lf 828755800259641370) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162431)) (node (node (lf 46732801187861) (lf 981870486713958428) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 981901280690258004) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616135) (lf 96762929381424) (lf 61029942616135) (lf 61029942616135)) (lf 3473785)) (node (node (lf 8117414155484147122316) (lf 1035927976698888232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4899528773) (lf 134701315194918) (lf 4899528773) (lf 4899528773)) (lf 974931) (lf 119858310889483))) (node (node (node (lf 1335443) (lf 15704752156) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 954865381221548084) (lf 7046766631) (lf 7046766631)) (node (lf 1745107) (lf 6125039689778361270292) (lf 1745107) (lf 1745107)) (lf 3293463)) (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 8265042167208377647162) (lf 3691421747) (lf 3691421747)) (node (lf 1576312652513886238) (lf 8560036935707285307424) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3162439)) (node (node (lf 1252030385236402194) (lf 8265006121918684200988) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 175926223028256) (lf 1053965472334872660) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071984270166999206) (lf 936857580050448454) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 1138740)) (node (node (lf 10671579287) (lf 981901273039798312) (lf 10671579287) (lf 10671579287)) (node (lf 127557309112518) (lf 134705745166440) (lf 127557309112518) (lf 127557309112518)) (lf 8121147495) (lf 837769590141796363))) (node (node (node (lf 11074183301) (lf 1409076) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 1008916274136809524) (lf 129205167022243) (lf 129205167022243)) (node (lf 134154714497172) (lf 747678906567671828) (lf 134154714497172) (lf 134154714497172)) (lf 3195173)) (node (node (lf 270353) (lf 15302557780) (lf 270353) (lf 270353)) (node (lf 11437512784544503578662) (lf 8486511182484352008250) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287299617) (lf 8560081973902582349860) (lf 53332287299617) (lf 53332287299617)) (lf 3424597)) (node (node (lf 120409073868947) (lf 1053962170041843740) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 1117018066946818144) (lf 4765294659) (lf 4765294659)) (lf 136904835915977) (lf 1867787)) (node (node (lf 8265006124671624773776) (lf 100067101294644) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8634058124478159274122) (lf 134705744511064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140753864720572) (lf 954868679756480523))) (node (node (node (lf 1155211) (lf 14227767348) (lf 1155211) (lf 1155211)) (node (lf 846773498580123788) (lf 7822257256844736544822) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1549291054346960968) (lf 7453178242589612261398) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3309873)) (node (node (lf 1812127763) (lf 16644915320) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 9150566950839874437184) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 1071957877524906022) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 88521223397517) (lf 15302230056) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630151028807) (lf 1103496267982045206) (lf 56630151028807) (lf 56630151028807)) (lf 1071985919098699946) (lf 100059182333963)) (node (node (lf 15235080355) (lf 981886984891613242) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 666609716570521612) (lf 6375989323) (lf 6375989323)) (lf 3252619) (lf 1008922873824018516)))) (node (node (node (node (lf 9518817198302440800260) (lf 11544002588) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 10847144912193109418018) (lf 15705342124) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 123709085573321) (lf 101164465717260) (lf 123709085573321) (lf 123709085573321)) (lf 3244303)) (node (node (lf 253969) (lf 123157785346106) (lf 253969) (lf 253969)) (node (lf 1071953480082866342) (lf 1053962171786674230) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832853197) (lf 7674611231267590848538) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 117108525670533) (lf 1026920781068025884) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244535) (lf 125358956970074) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 12348751934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847)) (node (node (lf 2214846487) (lf 1008908577555300392) (lf 2214846487) (lf 2214846487)) (node (lf 5973286983) (lf 1103492970789290026) (lf 5973286983) (lf 5973286983)) (lf 679987) (lf 136350985551883))) (node (node (node (lf 1089541) (lf 12214255656) (lf 1089541) (lf 1089541)) (node (lf 10920940892388331929636) (lf 128655343173684) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1794259) (lf 720657308400746516) (lf 1794259) (lf 1794259)) (lf 3244315)) (node (node (lf 1695883) (lf 126457259802696) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 981896881435787322) (lf 12550856883) (lf 12550856883)) (node (lf 15101321435) (lf 7674737335355692335136) (lf 15101321435) (lf 15101321435)) (lf 3293511)) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 106115557105825) (lf 1117018066141511764) (lf 106115557105825) (lf 106115557105825)) (lf 8121032807) (lf 13422878792)) (node (node (lf 1318945) (lf 128657088217128) (lf 1318945) (lf 1318945)) (node (lf 1486230763019452426) (lf 134703462531140) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1693419988264484952) (lf 1116992771199516683))) (node (node (node (lf 1630343) (lf 1671340) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 123158993305652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14967005335) (lf 792714902841458708) (lf 14967005335) (lf 14967005335)) (lf 3211559)) (node (node (lf 5436088337) (lf 123159932829786) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 1117021362931564602) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401054597152) (lf 828759099599880230) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342681)) (node (node (lf 8043618171440365453450) (lf 1053965468576776220) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 1103473177566429196) (lf 13624729795) (lf 13624729795)) (lf 128108541542600) (lf 16644104312)) (node (node (lf 2617548835) (lf 116559775957044) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301325) (lf 5682263784414951669772) (lf 121510062301325) (lf 121510062301325)) (lf 2097374) (lf 1116998268757737483))) (node (node (node (lf 1155085) (lf 15435874356) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8043645207327418089526) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275530) (lf 6125039693076896153626) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473717)) (node (node (lf 14161191059) (lf 954848888546983964) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 1035940077903855688) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772475619) (lf 91265371242534) (lf 15772475619) (lf 15772475619)) (lf 3285391)) (node (node (lf 121506572230805) (lf 102258474123304) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468229558850879559) (lf 1103478676735262756) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 16040943823) (lf 13691346984)) (node (node (lf 1351717) (lf 125357211877440) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 6051225687487578062860) (lf 7449862223) (lf 7449862223)) (lf 3482023) (lf 1117009263874179083)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 864791188308672564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1008921229322191048) (lf 5903651739295679725588) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3178773)) (node (node (lf 385035) (lf 136351925076026) (lf 385035) (lf 385035)) (node (lf 106114751783085) (lf 9150593966940080570422) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101304989) (lf 909811792090742810) (lf 15101304989) (lf 15101304989)) (lf 3473729)) (node (node (lf 116558232961156) (lf 7822257242551085383708) (lf 116558232961156) (lf 116558232961156)) (node (lf 96111964126363120197550110) (lf 125359359623264) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608643239) (lf 127555697705028) (lf 128108608643239) (lf 128108608643239)) (lf 10470088732)) (node (node (lf 4228112411) (lf 981890277923356712) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745221) (lf 1103490772168654896) (lf 57730333745221) (lf 57730333745221)) (lf 2007219) (lf 102263909990452))) (node (node (node (lf 565253) (lf 1671208) (lf 565253) (lf 565253)) (node (lf 10994520702000933650442) (lf 981890277923356724) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 6125057704176870785044) (lf 14698569875) (lf 14698569875)) (lf 3391773)) (node (node (lf 1695903) (lf 14631403610) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 8043735281518988918842) (lf 12550824083) (lf 12550824083)) (node (lf 1827035) (lf 8560289137286418513952) (lf 1827035) (lf 1827035)) (lf 3244363)) (node (node (lf 85232590831888008332066826) (lf 1053952274437046300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197630113) (lf 8486511200076538052698) (lf 141300197630113) (lf 141300197630113)) (lf 66527500754985) (lf 14228185172)) (node (node (lf 53330676293649) (lf 1035947767908483112) (lf 53330676293649) (lf 53330676293649)) (node (lf 129206375243971) (lf 134706147213380) (lf 129206375243971) (lf 129206375243971)) (lf 140754200461544) (lf 954865384912748602))) (node (node (node (lf 1188989886728896516) (lf 1867948) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 97318390292621) (lf 125358553333812) (lf 97318390292621) (lf 97318390292621)) (node (lf 14899888278) (lf 101165002588180) (lf 14899888278) (lf 14899888278)) (lf 3326247)) (node (node (lf 14026940557) (lf 136354072559706) (lf 14026940557) (lf 14026940557)) (node (lf 828762948696850582) (lf 8265096213702441074752) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123710025113761) (lf 101166210334758) (lf 123710025113761) (lf 123710025113761)) (lf 3490139)) (node (node (lf 18143888236557) (lf 1117018062383415324) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1103473178103300116) (lf 15235375299) (lf 15235375299)) (lf 131407411962059) (lf 837755301658050588)) (node (node (lf 6644097059) (lf 112162401255478) (lf 6644097059) (lf 6644097059)) (node (lf 120960038027404) (lf 6272559594774731063308) (lf 120960038027404) (lf 120960038027404)) (lf 2105537) (lf 1008916274136809483))) (node (node (node (lf 95118293082253) (lf 109963377180726) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 8265042165009354391606) (lf 3154468903) (lf 3154468903)) (node (lf 12765570287405265141786) (lf 7453205266386399789082) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408183)) (node (node (lf 12013756563) (lf 1035913683047612444) (lf 12013756563) (lf 12013756563)) (node (lf 103366643826858) (lf 8265123239698251857992) (lf 103366643826858) (lf 103366643826858)) (node (lf 15772442787) (lf 101166478983210) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 121506840682645) (lf 119852807651368) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503794375) (lf 1103509463061299236) (lf 15503794375) (lf 15503794375)) (lf 1076488969238724782) (lf 15704612904)) (node (node (lf 125905692565637) (lf 119860459044954) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 693631312992616460) (lf 16040730831) (lf 16040730831)) (lf 3211529) (lf 1117012562409111563))))) (node (node (node (node (node (lf 548869) (lf 1117015860944044043) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 125358554054740) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 6125039685380314759180) (lf 16040714439) (lf 16040714439)) (lf 3178765)) (node (node (lf 112711552835717) (lf 15302311990) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253867210) (lf 7453232287984164061210) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440955)) (node (node (lf 46732801122323) (lf 125355869569052) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559227) (lf 1053965471529566280) (lf 12953559227) (lf 12953559227)) (node (lf 134155788370084) (lf 1044936280431722544) (lf 134155788370084) (lf 134155788370084)) (lf 3408249)) (node (node (lf 8117288054694580748428) (lf 981884780365135912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 134701315031078) (lf 1646665) (lf 1646665)) (lf 663601) (lf 109962706092043))) (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 125356539822132) (lf 26940786663461) (lf 26940786663461)) (node (lf 1008921229187940496) (lf 7305604288900155785236) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211543)) (node (node (lf 1187979) (lf 15302393920) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 1026926280639512634) (lf 105564995960976) (lf 105564995960976)) (node (lf 1826911) (lf 6494001599448057430048) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 152834129715218) (lf 9150422815860589019164) (lf 152834129715218) (lf 152834129715218)) (node (lf 1581121) (lf 9150566961834990714964) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 936857579513495620) (lf 127008828350631) (lf 127008828350631)) (lf 1409163)) (node (node (lf 10805829787) (lf 119860458373160) (lf 10805829787) (lf 10805829787)) (node (lf 7047159881) (lf 16443179076) (lf 7047159881) (lf 7047159881)) (lf 2040053) (lf 119856096297012))) (node (node (node (lf 4630683653) (lf 15435874344) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 112163608395828) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531270608053633044) (lf 6494001592850987663380) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211553)) (node (node (lf 2214731789) (lf 16644669560) (lf 2214731789) (lf 2214731789)) (node (lf 169328347742228) (lf 1026940574290886714) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690018385) (lf 8560036937906308562980) (lf 53332690018385) (lf 53332690018385)) (lf 3260753)) (node (node (lf 120407060603027) (lf 8486457122796149047324) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027619828400288) (lf 1117021365079048282) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 66527500509225) (lf 14630871130)) (node (node (lf 864779649745649808) (lf 15705341992) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8634004080183119200394) (lf 1103509465611436106) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007261) (lf 128655343837242))) (node (node (node (lf 221195) (lf 12885426228) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 1035951066443415604) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769429) (lf 936830092259754004) (lf 66526963769429) (lf 66526963769429)) (lf 3260715)) (node (node (lf 1204243) (lf 1917156) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 1026940574693539904) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564843680) (lf 101166210547750) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408225)) (node (node (lf 1279038238836817932) (lf 109962706092072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953868501719538221060) (lf 1103509461987557396) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 130857656139946) (lf 1116978477548142603)) (node (node (lf 15235063971) (lf 900822191598796858) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 7305577262904345001996) (lf 6376005711) (lf 6376005711)) (lf 3187075) (lf 15705145355)))) (node (node (node (node (lf 286739) (lf 136355146301451) (lf 286739) (lf 286739)) (node (lf 10846928735012546469922) (lf 128657491591258) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 6510223433) (lf 720652912099065868) (lf 6510223433) (lf 6510223433)) (lf 3326221)) (node (node (lf 7527046280383705464964) (lf 13691732026) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 8265123229802647207990) (lf 11745452199) (lf 11745452199)) (node (lf 999919527894007962) (lf 765696603612069914) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244351)) (node (node (lf 46732801122309) (lf 6863008536317934354460) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559197) (lf 1008922878454530132) (lf 12953559197) (lf 12953559197)) (node (lf 61029942616103) (lf 891809489148756016) (lf 61029942616103) (lf 61029942616103)) (lf 3506553)) (node (node (lf 8117414157133615890572) (lf 1116992771199516712) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933703852103) (lf 1103509463195516966) (lf 48933703852103) (lf 48933703852103)) (lf 974899) (lf 123156845821963))) (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 1008908577555300404) (lf 3288670245) (lf 3288670245)) (node (lf 14698586323) (lf 6272613642368306118676) (lf 14698586323) (lf 14698586323)) (lf 3326231)) (node (node (lf 1695889) (lf 119860189937736) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 1026930678686089274) (lf 3959857203) (lf 3959857203)) (node (lf 1576312652513787934) (lf 8560081971703559094304) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3211591)) (node (node (lf 12282159251) (lf 1026926278626246684) (lf 12282159251) (lf 12282159251)) (node (lf 175926222913568) (lf 9150593983432754987092) (lf 175926222913568) (lf 175926222913568)) (lf 1044962122311188646) (lf 12214919222)) (node (node (lf 14966579355) (lf 1008922871206674472) (lf 14966579355) (lf 14966579355)) (node (lf 15570903238) (lf 134706147819630) (lf 15570903238) (lf 15570903238)) (lf 8121147447) (lf 864791188308672523))) (node (node (node (lf 90169886736517) (lf 12483657786) (lf 90169886736517) (lf 90169886736517)) (node (lf 6862972516324592599178) (lf 1117002666804314164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098999269653364884) (lf 747678907909849108) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227941)) (node (node (lf 401425) (lf 126458065109076) (lf 401425) (lf 401425)) (node (lf 11437512784544503578646) (lf 1053965470590042170) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457315920) (lf 1044936279626416164) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490133)) (node (node (lf 6862900449933387776138) (lf 9150566931048665137180) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 1117019166726881382) (lf 5033730115) (lf 5033730115)) (lf 136904835899593) (lf 15436144742)) (node (node (lf 1008911880453079184) (lf 102266124582964) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 121510062301387) (lf 134706147213400) (lf 121510062301387) (lf 121510062301387)) (lf 17248936159) (lf 1008911876090232843))) (node (node (node (lf 1269899) (lf 14630469684) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 8043618185729653817398) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1549304248956297288) (lf 828753600967917590) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3375413)) (node (node (lf 10134659219) (lf 94568469299228) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 1026943873228472384) (lf 16644571321) (lf 16644571321)) (node (lf 15772459235) (lf 1044926379994890278) (lf 15772459235) (lf 15772459235)) (lf 3539297)) (node (node (lf 103914654638235) (lf 15704883240) (lf 103914654638235) (lf 103914654638235)) (node (lf 1468216364308684866) (lf 1103475377529241626) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1957999) (lf 102258474024971)) (node (node (lf 12013887651) (lf 125356809224250) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 8191020978444014092300) (lf 7449731147) (lf 7449731147)) (lf 3318163) (lf 125358553333771)))) (node (node (node (node (lf 1106053) (lf 10469408796) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 136354744074360) (lf 100617059360931) (lf 100617059360931)) (node (lf 123709085556937) (lf 1044936278015803404) (lf 123709085556937) (lf 123709085556937)) (lf 3260687)) (node (node (lf 385041) (lf 15302344762) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 9150566945342316298294) (lf 1450033) (lf 1450033)) (node (lf 14832853149) (lf 7453277323980437848090) (lf 14832853149) (lf 14832853149)) (lf 3375425)) (node (node (lf 85771907383428) (lf 9150404801462079504412) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244527) (lf 1035947774753685594) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214782563847118798886) (lf 127555697705022) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)) (node (node (lf 4228128799) (lf 125356808290344) (lf 4228128799) (lf 4228128799)) (node (lf 7047028807) (lf 134702523875376) (lf 7047028807) (lf 7047028807)) (lf 1666396739890462770) (lf 100059182432267))) (node (node (node (lf 106501) (lf 12482723880) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 900825483422728244) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 720657308803399700) (lf 1728707) (lf 1728707)) (lf 3277083)) (node (node (lf 1433735) (lf 15705112648) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 1008918479200059450) (lf 12282388643) (lf 12282388643)) (node (lf 1843423) (lf 891800693055733792) (lf 1843423) (lf 1843423)) (lf 3342663)) (node (node (lf 50031738724379) (lf 7822320292945868685340) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 1053968770869805140) (lf 106115288670369) (lf 106115288670369)) (lf 7047274569) (lf 13422911560)) (node (node (lf 35736342749213) (lf 1117009263874179112) (lf 35736342749213) (lf 35736342749213)) (node (lf 12175256455500754599946) (lf 134704133701700) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 206716307161192) (lf 864793387331960843))) (node (node (node (lf 4899282961) (lf 14228488276) (lf 4899282961) (lf 4899282961)) (node (lf 8633913991695749628042) (lf 15302492212) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14161600663) (lf 792714904183635988) (lf 14161600663) (lf 14161600663)) (lf 3227943)) (node (node (lf 5436219409) (lf 15302606938) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 1008918479602712640) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025212113) (lf 7305703377987562766374) (lf 123710025212113) (lf 123710025212113)) (lf 3359067)) (node (node (lf 8043618172539877081226) (lf 9150593952646429409308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 1103478675124649996) (lf 14161600707) (lf 14161600707)) (lf 1117020816129425608) (lf 16643981323)) (node (node (lf 2885984291) (lf 119858310889524) (lf 2885984291) (lf 2885984291)) (node (lf 120960239378634) (lf 5903624713299868942348) (lf 120960239378634) (lf 120960239378634)) (lf 1949918) (lf 112163608944712))) (node (node (node (lf 9887580933094851559428) (lf 1916980) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 8486367065097252634678) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275482) (lf 828750302701420570) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506485)) (node (node (lf 10403111059) (lf 981870486713860124) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 8043735289215570313288) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 891803991590617126) (lf 15504007363) (lf 15504007363)) (lf 3309935)) (node (node (lf 103914386186381) (lf 105557411659816) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468229558850871362) (lf 134701180813348) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 16040943791) (lf 15301148683)) (node (node (lf 29139809902627) (lf 1116998272247857216) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027448523) (lf 6125012663782550487052) (lf 14027448523) (lf 14027448523)) (lf 3547567) (lf 1008926172627337306)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 112162400288820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8265082710607389065360) (lf 6051225691885624573972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195157)) (node (node (lf 647179) (lf 109964048269376) (lf 647179) (lf 647179)) (node (lf 106114751766673) (lf 1035953270835429430) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804045) (lf 7453376403172240179226) (lf 14832804045) (lf 14832804045)) (lf 3506497)) (node (node (lf 954848892909928580) (lf 8043618171436002656284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893935570990) (lf 1035951073288568928) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 131407277777095) (lf 936857586492899398) (lf 131407277777095) (lf 131407277777095)) (lf 10469212171)) (node (node (lf 6375596059) (lf 1035933474257109032) (lf 6375596059) (lf 6375596059)) (node (lf 5973286981) (lf 1103496269726875696) (lf 5973286981) (lf 5973286981)) (lf 1859795) (lf 105557411659787))) (node (node (node (lf 1409392645) (lf 14227767336) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 1008911876090232884) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 6272631656766815633428) (lf 1744981) (lf 1744981)) (lf 3440925)) (node (node (lf 1695919) (lf 15034056800) (lf 1695919) (lf 1695919)) (node (lf 837769598262853778) (lf 8265096210403906191418) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967070879) (lf 6494001601647080685604) (lf 14967070879) (lf 14967070879)) (lf 3342667)) (node (node (lf 85232590957989897410068490) (lf 1117004868243882012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869298094524989600) (lf 1053965472737525850) (lf 869298094524989600) (lf 869298094524989600)) (lf 57731273269289) (lf 14227767307)) (node (node (lf 10625612834976808796176) (lf 1117012562409111592) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 129207314784459) (lf 1103496271203270726) (lf 129207314784459) (lf 129207314784459)) (lf 140754200461496) (lf 981886979388424203))) (node (node (node (lf 145140367032324) (lf 1917100) (lf 145140367032324) (lf 145140367032324)) (node (lf 103915460059301) (lf 1035944469373550644) (lf 103915460059301) (lf 103915460059301)) (node (lf 14094483606) (lf 1044936278552674324) (lf 14094483606) (lf 14094483606)) (lf 3457321)) (node (node (lf 11879587985) (lf 15302656096) (lf 11879587985) (lf 11879587985)) (node (lf 101167352037526) (lf 1026937276158607424) (lf 101167352037526) (lf 101167352037526)) (node (lf 123709890896033) (lf 101166210383910) (lf 123709890896033) (lf 123709890896033)) (lf 3539291)) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064261315) (lf 1103478675661520916) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 131407411962027) (lf 837755301926486044)) (node (node (lf 6644129827) (lf 954863188104085558) (lf 6644129827) (lf 6644129827)) (node (lf 120960239378572) (lf 6493920523659648335884) (lf 120960239378572) (lf 120960239378572)) (lf 17249018081) (lf 116561923440651))) (node (node (node (lf 112710479126669) (lf 13691699254) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 9150485880549023481910) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066955) (lf 720660608680460314) (lf 122610245066955) (lf 122610245066955)) (lf 3424567)) (node (node (lf 14161240211) (lf 1116978477548240924) (lf 14161240211) (lf 14161240211)) (node (lf 103366643826842) (lf 8486484168583169130568) (lf 103366643826842) (lf 103366643826842)) (node (lf 8634112179769926238370) (lf 1044936280029069354) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359091)) (node (node (lf 103914654638221) (lf 123151745187880) (lf 103914654638221) (lf 103914654638221)) (node (lf 13893165251) (lf 1103512761596231716) (lf 13893165251) (lf 13893165251)) (lf 7449944145) (lf 11543150603)) (node (node (lf 94569074278532) (lf 123158993928288) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 7305604284502109274124) (lf 13893198023) (lf 13893198023)) (lf 3227913) (lf 1117012563684425818))))))
set_option maxRecDepth 524288 in
private def p26368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36e60288db89cff019c075815b0275382e27d8032852b15dc14a45ff8bfe1c0c335829a946b382c51a418780a206a40994185830e172c0c2464f8c9e199270fc27901a60ca414d423d80d20674179823d027518de0ce82cb1c3d08f631b823c9cfb0c241804e138b8a175231bce130c6d36b66f286938dca1a4a32bc5c30b960d021a3c283033a0bcc6d683250cae1c0c347433f868e171419f46bf8d2a1afa318c7130c61193e381864f03f139ee1378e7981b60a9a73bc06f035e39b273ac05303520b540994e7383520302738c1e1040535061be845e8cc7198c11e461780e23502052c617014939be07183f9018139b60718e3b87f603022f8c5f100f518a614682a68c2b029430a87030c5238ec0924e6b865206fa734c0691bb11ac605286150e061ac47204e678d5a17ea732c06b0bde3912731c6a30d420cba70ace15038539861a983b69cbf09f46d64e5d8d5e1aee38a86ba9cb701c414480c0879301cc1e44611814a184438985fb00ba00141024e59814a184430a87130e0617ec358805b1caf001c1b743cd80e60f3272ac05305160302729c39b082139466fe81c29c9b06740338e4c9c9f02bc05f82a48cb70b2c32d4e4d81da392e1658dd89c9300dc03d4e47815e0a9a71cc0cf07d638e2722c3e306a6390e1c883709c7f38fc0524e4187220dd271fc6151bf6017230dc61b014938f605580bb054938ee164821c9c7308cc1cb85ec9c6f18440524205840a0842380c7170e02165a71ac22900760162719c0cd045609dc32d4e31807a0e8402d4db7832202ac05d8323064e0a9a32dcde50dca196c107800f000a36da6f2c6030c5a3792348c6f50d2138be05580bb054d38b66ef86349b8300540528dc10bd119a637286689b9301c46e44e2b817e1092354c7030d5138a60f1826c8d6f1a5435b4d7182f635c22f8c5f10149389e02582611c4b078c0ff46138c260292711ce0d065d0a8606d82a080ef031403b805b1c4337ec3054e1f81da049211cc2f304711bee02986fa9c3b01a411c4e1b846a197c3864e1981be0cdc70746858e2e1a1270bc0cd032a06fc0928e159bbe1922709c6f50ccd384606f82a68c1b19a4372860c9c1f0a2c1534df580da036c1328df49c1b1c2434d4e0b91a204344164e0985160872703c6750cbf1bf432f46fb85161bea6ddcdbb0cc91b6638b86d89c0b0a6419547098e161c2230cc61901491b2e38b86ca8d070abc16145f9865617e43414e03855e0b0230fc61f0e2a17f2700c3fd0181198e0528dc10cc5198638986609bff1c0c32b4dfd8c9237ee38185fe9bf31c643414df79b3616da304c7150c1137d6025808a9bab01a40ec8deb04761954329c7150cc517c630887130c0d17be35b80a50be2186a2f3c6530cb6179c2f785fb0d6a37526f9c615014917b605286110c2a179c2f685fb0d6237566ea805c9be302941b886151bdf1c0c3584ded8cb61b9435a4deb83b208426f4c5131bcf0d4c1bb4de580b2000c0924de380e637861fb80c09bbb37740524ddf8e0618a26eec6290e0618526edcd650249376605286151baf17b4314812c8cdb17bc3364dd5800e0dc2312c7130c49374e01d80cd1ba301646d5c0a51b5617ea6e7c6f50c6d36ce6d986529b9b066c0924dcb8e26194a319c7150c6537260f182568d5b1c4c3564dc7814a18546e2c5ed0d620dba6e1c0a50c66370638a861282a701bc0a94dbf81da36f605286151b7717b431481269b7303bc099462b8c561bd432c4db7824a01646dac6251b671c4c2fd4db18c8e1c5430f4d5b80e6356a6d7c5ef0cb5081632d80a50bde1862100c201003a08120abc06f02ad36b60ec820e82af03dc0ab4dab8e26184237dc1e1043917d62fa86fa9b53007c01881fe9b4f01bc0ab4da586d6117a6bec46b081e15046be46818b56127c22545f78bee1a026cacd950d05368e0f581ed0b4936862d3854d0b79367e03f83de9b3b04dc0b14d8d9b1a1a0a6cdc7070ce31c5c33845f38e1217cc34d832a8b7f169c2f082e30b7d1a5e6ae80328bf317e434b4d99865a0b3c34b867b8e3219ea6cbc20d19f1365638c866e8d9b1c2c36646d78dae1c6431d4d9381fa16926c8c7190dad363e36b8d8d8e321c126c5c2ff06020aec1284d898c7e19ce38586729b0f00b401784fe9b0b07c414882509b070c3c2e64d81851e09426bfc495077e0f5a6bec5b50dd3133c213c7090e161ba220ec41d015e109a281c5a90a0507960f281e3060535ee0f1825f049d35e622c8453020135de2e185cb09320d040e54d7581e6045a270c35509c135ce03983ff06aa0f326b8c0ef022d35be08b802d040535b618483028d1b1c4c3464d6b8bba35a618685cc9acf1acc6b2c6f50c55358e1c28d618a3616926afc0b5017200ca6aec1e503ce16926adc401079935662cf845c9aaf06a40e446e18e261b826aac0ef0231074624d83de8397074405581ca955327dc1848aa89aa7169c2df4d5189ba353e1fd84249a9b037c6a5c337054d138603983ff0789137e27084df0b99136e26d84d70b9913660d581c70392178c26c85cc9a93128c6a3c3110b9935162cd830f1a87128c2e64d418522094a69fc1e9049d34f624d85cc882b105420d80c09a7703fc0a84d398a8e11ac2dd4d378b5e16e269ac431086600ca699c2b3062a0bd2698c1e9051e0892697c20d0469) (q (ReplayFast.packedGroup 6 0x3e46086879c8693172c1a44f8f8bc2354a607c15f181d123e21a84bd091d305662e8c9902be30527c6c28f03d2087a7c5ce311f1336d409241f185163e1a0f7c1ef03e216927c3c1e1043d3e1607184229bd30fbc6f44f838a260dd27c0c3c7079a125478c4f7f80d60fb435c4f7d850606946f94f7b898e12ba7bcc33705453dde06f8f75835603027b9c28905493dc61fc84209edf0a2412c8f6d83c6093a7b5c42b08ed3d960288f649dcf3b9c1b74f6988de1a543024f6785ca354a7b2c05508c13d8e20385d09ec3038406c8bea9ebf0f941c88ef79dee0dd27aec04d02393a3e0238e8e9eb7076411d4f598ace35ca7abc44108d905fe0bf85cc8c3f0e7c220861f00b53d5607480ed17a9187e30f81109ea703f46d34f51853e0c34040826c9e9f09d40eb823a9e9b0fcc28683709e7b0ffc79e4ddd832a377409542a981b6023a151c2a9015a0a8a7a5c6730d353d2615a82fc9e8f128c044818e9303150c4c04f458bc21732090c4990895046e090801b02353d0e2a785bc9e673ccc2254f41885e112a6bdc2911af53cfe06e84229e7b0d541c24f3b81ba023a79cc493085e113a79bc14903193cd6216844c9e67167c2814edf877e3b7a798c6870ce61a0a797c2471ad93cb627785649e5712541df84869e53125c0a484889e4f1c1c2dc4f25877e0f72791c115089d3c8627984f100653c7e1de80329e3b119c2228103031e0f7c0da840b09a93c6e0a48f19886a122278bc56f0ba13c562d485cc9e2738341964f11821a059a787c2470acd3c3612382fc9e170abc17c4f0980ce01940b2c1bb02c93c1e215847a9e0b1ad46f78daf1be6002c1084f03857e3c0600d81fe9dff12542464efd809a080a77dc353072e3be61b88ef79cce017271dc1ab01c238ea389c7131ace04b277ac27906520c72779c5a904053bc601e80cf04660e8402e4eef89ea1592776c27906521864349831c9dd712740c74ee9807a0e341b88ee79cce016a772c28d07fa15f225dc4bb086a121a771c1ad01ee053a273c4811a75138e27385c309c53b860d681329dbf10d424884b3090d3b76065804300f53b6e07182a49db300ec02e4e0b89fa382a76bc4a10b993b562ef85cc9b670d641ab85a48cc71adc1b7463780d209fc179866289bf36cc108433d859618dc315820e866b060426f833d066a173226fc17f09be0a9c15480bf0112108a769c3f907093b4608e84a103153b3e21584749d7b037c75e4e3583aa38d46d9820e9d9b038c1534ecb851a174a764c4dd039d3b1e19885cc9d8b176c761c4b70ba918360ec827d0c193b0601b839b1c6d3af60d48ebc9d7f06c40994ebd866e071a75dc4ef0a053ae614682a49ce701447394eb78176071a71bce3700b53ad62ee85d29d67127c2e64eb185e609fc31886611d62003c70e4eb185e6067409d464f83ae193a757c4f50ad53ab621686809d570d341b74ea9838201e430486469d4f0b241094ea589de15aa751c6210c153a86318813c9d3f14042d2460d806e03143064e9d855e0bd274dc49f089d3a662fd8e978c4a39ba74ac4cd038136ee0768dba9d2735741014e9184ce17320c1c0dd03060f540464e578d72186c2fd86b71cae0172747c441022107960f281fe9c5b049c716813c9d1b008c0ff4e8b9b66397a174c5db0b9a169c1744e89869a0dc2743c4df03993a1626f81ce9cdf066c07681269ccb101c0604e6183fe079c2b5464f8c9e08ea729c0f50b49183603c860d047536ee6dd823a9c9b01646da8dcc9c9317646a94e438bb612dc2e84e39885a112a71bc5fd0c1201e26edcddb0cb138ce0778e849bdb37b41b84dd59bf61a3a30ac0530c2917c603285f09ac701546b14dd380d638e26bbc3eb1cc935be0ca8dd2847b09fc11e423980d208e238cc0d11ca51c5e0358e6089630fd4258471585063932389c3ed1bcd01de03280768e1712846bb4703809a35ba37fc0551cdd1bf60ca81268def065471946f587ca390a379c0651c911bc613e8dd48ddb01340ff413b80ce04ea03dc06500f508ee034823a827b019c09e413f80ce04fa1dac06b076901e60328078876f01ac1db467f8e1619fa31ec7170c79005638180148c431c0c31046b98e2638da2f2c7130bc91a8e38986b88d431a8c350468b8d461a2a33cc6a30cf1190e35186428dd71bb437546dd8dda1b72367c6ed0d9d190637686408dcb1bf437945978e32165a36ac7190de11a5634a86d48d931a5436446ab8d2a1aaa371c6e50ded194637286508da71bd437146a78dea1b4a325c6f50c9517a638a85e88c9b1c5435345eb8e2a19322cbc6ff0b2d00562f580148bd317a400a45e58bca00526e6c0ed1b993a1602681169cff064c73f4e0980a638226c2c0711b0936060388d809aeb01346ba4d7b80e235ea6a8c0e11aa10f1603983c4811f01b4047421d80a608721e3c073078d0f2e03983ca844b014c112422180a6088210fc053043d088e029822284af01c412b424f80e2093a128c07104a1094e03882529a7f01c469f425580e209522dec5a70b790e1602a838482670144099408d80da0232045c06d0115024603680908a1316a428445058b521412283c5a90a0d11462d58450889b16ac226444b8b56112a227c5ab089d34ee0378d3a82a301bc0a8414f80de053a0aac06f02a934c60298d309d07176c2e64e818352) (ReplayFast.packedGroup 6 0x12c60d284b0a14700dc03b508783d6421a1dbc3e3076d42860d79056a03b128c80e509f851a353278dc4971e353b8607b8ee0a13b0c1c17f4481835e1202833c51d20cd139e0d784e6830701240c14d858abe361284dc5d90ba534fe1478d3ea133144c2f35097829212242d18302a12b019c0348f0aa127102414880c0a12315242de508f83c20872846c2b505b1422e14582229dcf00b400d82029cb33964000800d1dcd4226016830505fa368c185843502a1421e1688220a10b0784110508389de1412840c0cf0bcd41fe2d182dca0fb0d341b9501988060a442b0857c8bcf40642f34fd983b23f6283dc435097a116a78cc4bd1e31176e2ed85d4981f013408f4c039806303c63f50798932113a29bc5370a822d3a83bd0751616150c4d150758a8a15044e44b09961614d4584448181fe1202839c62b025541c60ea8283041d41be27c8032876f0d3c1db506d8a3e3faa6c0c5611f0133260f48d809987330c1158cc8a0d713ec1de8564a0d3007c7f750678b32167c6d190658516087a831c06701da066c6e05061869a0f9476e8dc50c15417e3a484670e9e1d527f8c5131fe14176251818ea0b710ac221505986720bba82bc48302a1414e0ca9052a0ab07fc2834c0382c2056c601505381a636f2828c32f09aa1bac34f504f8b460b82826c195209703a409350498346049a823ce0d0b753a361318e8ca08b12d46d34cc984523322746c0171d1917a603481d90bd1410e2cf844ea0830ce4766503f85961bda81ec4ed0a053b1e802833986723b1a81dc7110b7540e60ea820ea06f0154028859f08c540d61858150a06716dc6cd82c29bd709f46f54e35845238d2818c3311d9940962168120a04737dc7d240b98172201625b8f648fe715cc2e947ed8292077615a82fe817340443f9874f100a1fb423480b9071a0e4481240b98fe61d3c4028387017202a402a90110fda11a4694839b2045076e0ee81db0b2d40be3598def1aca37cc00481268fe713143f9502d89da1412815c59f08bd40a62ad855909da141a813c2830cb51fce3f98395071a103c812c387017202a42128d2a8fe7103c1c3874f204a11ac23290110fe5409605c80a900aa408e2128d2c9d4719c41634c7b871a346a606c1611d452ffe5ff8c7b02be30325ffc16102b62ffa810c42d1d35407e1df8564a03b02241ef45ef8bde0dda6dfc19b1b7d406e383867105813ebe7d785ba9d4701e47518110a033004c0028ef8a0170c2c8055017807a016c80ac3650c9a17f2630c3910736318268cc39107363462809c5fb0d5a0dba807c2e51c911d3e3a79013200d1d3e3a7840f0e913ba633886991a270a641974cd7869a3ba2661ccc3045e335a67dc05500a2117a3a7c74f19f6176480a85bc99f71c8c05b80a919f608a4115822d1a26403c1538d10a01f02dc00b80231d9a403c1018cca9a2702dc05482a71a2533ee39180b70152014c67c874b201e33ec11982a719b11d3e02985e10b7a1d3c80a8cf90e96403e05c80a9201d405680887490e7a1194809c7350a9e1d2a808c05500a210b422f500f8a9e10923a7ce4905c617842de874f0a921d2a806c64d06c51d3e391874f0e5d376e6ed82149e8f0c447a3500b892e05240c450098ce20b0a3a7c20d0e9d401e2ec85bca00b02dc05482a6a0070c1c1a25001892e173262ccc59045a311a7ffc6d10d053ff600983769ff7014c02882de9f3b17247ce4ef5832e3bd27fccdb50255179e2f382109b33066c0ce8d989fef0ad47fac30905fd3fce1a6838b06dd3fc614282108d7b1af435483649fdf047408b84a108953fb61b880a30421113600f8025005600c469a844c9abf357c1c24feb880e0e127f4c4f50ad93f9e2918f86890312046d34fe59b4608727f1c30b1a853f86239813e9fbf069414383249fbb10dc1ae85a49fb7007408b4fd984fa08527ebc1a1025938b60cd80ed02b638b27eac04d0a0d3f4e0788da69fa30c1c7a44fcf90e620a408688cc9f9b1c7439e810d0e513f2e029821f005203027e4c3070b993f1e21685a49ad3178c6b44fc58aaa16f27d4c58d0b1e3ea27e1c435090e3cf42314d7b89de3a946bd85649f8313b47da4fbf862202241364eaf80e601c47574fbd8a8614d43bd4fbb8bc216f27dcc4ed0a5f0df429747c380e601c43e18ea50f8d137e26f805c9f6f129c2694fb58a96140a7d9c02904393ec6039806d07b930ce0368027003201bc08e818c87b7128c1ed4c239866308c0ae8be09f5f1c1c33886829f5b15bc2e94fab80da01c41364fa5855a0b0a60cc49908a11d1e615815d17b11d062a187788e671c44398c5430b6d123e247830f1da20cdc036807104da1c9a390c42b0889123e24780270032045c79a448f8e42123c39847218e421cb40868740891f1c8439980270032045c0598029043a3e9424782b300de1cb43a382c3026e19bc60c8c211bf20b2c17b4fa9888a0b0c368c6790da13b460368027003201bc76881849f4f01b4038826e9f4b02c401381329f4717742ea4fa1854e09aa28cc5190b493e7e186806d003201c40148d6b1f3b3bcc1374f9b84da02cc05382a69df70fac77d4f9989da16923f4c0190052080a3f2c07300e21fa475287e4891f01cc037848e9f2f16bc16785b90bef17dc3884f95884a0f6a710c0370de7016c71086f29f2716bc15983151b31))) (q (ReplayFast.packedGroup 6 0x2aae2358aaaa34b03ec2d251a385a6117a8cec2b7057200ca8cdc3fb083d4326149821e9f0b22b423388b0962f2c5c8ac4e539a0e08ac6754a8d88720ae42d243db81120f6a52dca5b1519345668a8d05065232c2703c49d1da9365e0798e529a5f02bc05e81ce963f08cc1168cd4962f06ac0c44b0d89460f7257ac497090d0d7e21b835e95072a6c29c898894f343242694a55826206ca523c5a501f2117a519c1d90c6d268621e848892eb04c423146f9946625d41068a1a804b0c44123802502920c02012d1ab0b5213bc12385670ad6100c8cd83c506b6140c8d385330a0e009401884e100e60c442bb8573233a169410e807d04da0a5c7c291ad0b8612848d2854f161a0aac0fa83b30ade0c4452a89a10b161be436c91a3060126862078a4714f2268458b8af494ab0aac52a8a8313522c7c58bcd2f1c0e0b02586c54f16262c5c586846515e52c5e5898af31502269c58b840f1b2d46b62e685d9234946ae2d483112351466e8cd84ef048e15ac03985670622022425190c51f7e0ef4137828d03f60a9c05480df006605140c551a9893a3a0a8d3c24706223d228d2c3ab0ab1468e09a919fa2be11e28cdc5a9233e468412384ef0ad6159c201919b062201cc1e28025233946862d484a31ad5467e24b8d6aa33b15dc06081410601466e188807d053e09b28ccc45f1d7e116a8cbc14909194656185814105fd454e8a982fca327128422751918b4a41be27b906e9e2f129c78b518f8b4214aa8c6cd911ed53c9e2d78f26a3171b442235177a2ee19ba8c4c1c50181461e148909aa30b176484d90ed88121752732c01d005a0472209c41321d9285602a8e64816f02dc50a51838a9e401a8c0c533200d45fe2b784a7228545f61488eb4a2f710041e45179886e16928bbcd9108ed45d614c896aa2e715bc8a15171886a16921e3c401078d45ae276916aa2df14ac8b6c293043945560f191548bcb17943528364a2d70df4295516988ee457e25385d4a0ab13b42a5852e8dd31ba42dc40b7816e28027ccc4550b493c6e2d48f98816f02dc530c4bd1e3502de251905514d2441403680b722be141c1858a60a2bf0c2c89c41e583ca141a857c46708d222c2597c4a3010a0f7a54ec5430a6a270a534c4a3003e02148824a619c4a07fc15d82fc94b72a742328a7e949f0ab42d782cc949b2d042158b2e949329245278a6908ca2982524ca4d215e11ac5244a4d949a11a452d4a87950e11a453e50c791ca22e423288d29f2b01b403980a7016a3e5239ac0b90e69367e8ae82fc849303846cf40b7a18e02dc124915ea0ab00c400f84f120a9291e2078a46a2cf0f248b2c4010806450a8b1c5dd0b994586037807106013b4605380b1039e3b428afc30b22ba00cc0a282fea2bb0aec15e8032a2b7073c0c54d8b860201c46c551598312063406c81cea20b44141ee515787ba03742125155851209426c5c5dd1b160c048a9c2910ba5454617e8d850b4904460888db10381453e2a085baa29b163423d50b1a16211da0e2c1c5068943be214859521dd452e15582c0a29313cc2768d5ea28f128471c50efa1de113a8a2cd5d03fd3d062498f40a28717642e851418092022a89fcea30b7544f6024913b81b6022a706c1bb1c1944e62d082fca26f0ad48555135892610bc899c04d089d44c62d382b50b49431e86382508be717cc2db512f856a0c12891c2972245367e2518d9ea18f13cc8634f27855a1c04793512d805a0942895c46715311b5636a8704a2530dac28a4a6788ce299a893c46908ce24ea892c4850b49406e80d8d3682d301d40b45123836a0cba890c1bb10e1447e15682c0a12f125c1859096a23b166c2e6511b860e077288cc467222f0434871511580960232889c46721c73ea487150238b5a14f4811511187ee0f1a887c35507fe0f1a80dc2ad2035443624f83f7089610c421783cca2170fdc21251098d060b0c1568a70a20f06ec46f5105879a0fdc1ef510391be11ac4595101837620b287fc02f07993c8e24f8f22a1fb0c347a250fb8376103c26a50f98bb2175287bd0290a1143d61448256a1d302ec05e90e8a1e704d478550f1805e007c08e4f1d88ce3c742dd50ef82060b0a876c41901813b562d38ed49c47388c2dc435d86ba0f3278ec4a30e0e1c3c36586eb1e3943ae201829121d3095c01883cca1cf06b4872c0f702a1438e2dc90b38e0e19c436590b2a1c307d428350df81c2109286ed01b0b7540f62a4903c9d473a8c38350db80660af486cc4390b49435e086881ca1ab04bc869c43902013d2e7a5832e9c1b0cbc70685b6a1a319cc36d50cf803e080a6c7cd8f0b6d43360d38344a0f70df483d4f458b4e3d12865c0bb039d109e26a84270b7536567858d951c0543262c3832ea18f078c2834f139e2634da862c1fd0a0d430e0d380c0a18304344134b0b88ca119c58550bf85120a9a85ec6d1058d42ee0dd8162a17307a41478256a16f04340dd8c3aa16b03c408f4c6b834e0732633cc3b18ce132c63550b3888a42c62ca82c2a15f11942338a4ea15b119c43c4637833a18da6c0c4031b013f8606681c09ef70f9c7bd4f5f81a23d7a389c1a30e250cf6141833c9aef03446bb4041808201ea0cfc19f1fc13c9624a8f24a15716ac7e34f8387e63e0a854c0cb00f13dc60718f709d83032c76050a784fe08e2852c3eb0e2d) (q (ReplayFast.packedGroup 6 0x3014639815f1855309e1168233046232fa603c07100de0ad46b6481182be301a406c80d250e46044084bff97fe309a94cc07100de44ba94bc15d03814a56038806f252539f6038806f1cf94a4e1838300901b4604406524b89ea492a948c031005e0afa947c4ed249d4a3624f91dea51700bc21d8eff244e121a8c4c31123114a26277802f048e0af47878ea51ada100c0a683c4a50f01c40398ea4a50b09bc06d808ca50713cc0fd8506a21b40748868b0ca5030bec2d24f9d9f3a2f2293fc39b177522064318881021a20627cec39117851c9e0148071003201b47ce8726a4fb03440678b9ea4f711641d55279a01a17f293bc5af1bee447a93ac5a90b4e154a939c3a90ab549c6915805a981b031c0748c0ca4df16a42d3855aa4db052488d526ba4d6169c2d488e8a313474c8c4526b8b5216ac934c8cd08ce3b1446f526787a203741fb8420a4cb091c7e85263850a09dc5d2526183aa497e13b82108d4b1ab43524b4d81be09c259ac0d123ad2c2e59a8b0b16992c16234925e95f32c145858af8a4bf11ac59448e188ce238267dc59b19f549762d485a713910d9e0238366a4b713d42b352599f463ddc75a50e5897a439292bc2fb09ce454292ac4f50ae6159a929c0f121413b5e2d583111dad493e9108530a49b07bc128524b8ae614aa814c56f0b15229646f84ed114a140a6a2c5731d692296299854b0a92210c472924b0b761c1c36588a5249a22fa452c8bf24a610a42a488e50a66152c92585bb0e0e1b2c45285dd1a8a21c421688cb21821112452c8a524a6152447285330a96492c2dd87110d421c1c338887105de10b4465924f1a0a0abc15682a3112a22141848f4904b240a2929c54911ca14cc276854b249616a42d282ab10e2494687090dca49f0cbc42d82c3036a040c7a390c0a49b16a414c885b114a17746b58d49093e125441388cb11aa10ac222810d10e1492e45890af2496232c34088bea38b47140194f7788123dda925c469085a232a924c5732285491e26185d4a48b15cc29651e5886a2a1a666c20d23c9331e663822b04523332663ccc7045e336a921c1e11df917fe916822f0bfd0446074819502214906248849d02a144962e5826c8d7b0d3c35e83b48607449418150ed8b5e1cc2604c24706020bf42d080fd214215aa5a7d0ed169e302291fc07105224732876c16118112fde0b0815b17ed084e1418212a1330fcc84c5015807a0d3c80a8f91818a017263cd0ed0af9302e14882568b6316c410691e08bf334cc18a85f897fb2ff40af815b18152ff65fe816118f1309e6138be698ef31dc5ed47bd9f221ef2614cbed1852057461d523d984a057461b4c27987205746134c77984205746164c099812056c5fd4b4f82be31da4e4c9c5169e27224e2c5430a6a27125a7c539169d3ece7d980c0a45b00ec916523b8466018291cc03b00b5475611591d4a46f00b408b52359b2e045a919c1ef049d48c62388150a45f14742d2522d845e0162915c6010d4e11b2914c03700b50bde15982f6a44f06bc0a7522580d2019c5fc4e15832a3854092522383aa0842307c6ab0c1d381e1888e069d2b035474a522183d20a3c10e5207a40e088c07d80bb026545668ac81a90311487e7828371243b00340098204a43710b422e5219877e3bfa90bc29304453c662498f18a42b10041e252138b461172908c85b08ce215a907c3c3090d483621c845ea41714a41d74f3f87a23cfa2efc5df0b79420613b9080847f092c11f80b69bc3069c03780e11bc105fe0c0817ea41305cc0a852079b46088225dc03901d6056c066813d0976016a825c1a3209548161f88ff2a4070f947f9520180e20a3c06051ff87d60d4c1b74e37873e38da7f0c4c903323f828fec0f72141187e01c861ea3f7068c0964367869a0e2c1b351f989de159a8f3d1e70d3147de067805ca3eb141c3a551f38c02016a8f8c4f51e1d47be141831ca3db035c19751eb87e607546f651e78d0a479a8f4c10d1f49479e15782f6a3cb0acc16651e380aa014421a84bd08c5165e1578596a3c30acc18a82cc9e1b0c2478651dfa086141a8eecf0f048e44e28edc2e10b46117a8cbc52921912c360448b0ca1d7125c8cb40c98ac243aa020c0c900813dc61d48f70828f125c0a3506986b641a2743c0dd1d0d36de1438db6a1130aec8444d9983263662776c1971dd90cd606e8334981b00fc60651d9869a0d9e22083669bdb144c6f68ff0a3af0e6c01e805aa3ab19643008059000a08427a5cf4b0d05474e14f829d018147462bd85d2a39f043434151cd81c238026c4cd890d05472e2e9829122a60c0407e81509eef0a347bb51c984b20c028e3c5671a7e14c2058c06f00da02c216ec12f05b947168ce90d8a387168c16d4a7b89e2140a246c497091912ee31985fc891b2bd424684bb035e030252dca7b14b5470627981fb0a09432e05690caa37f069c6d351bd831e062c0788f5ca3770ae46d351b980de01c4181515b8b8a063a058c0a70162456a4d0c2ef05b1051e0a389a0a36f0a241468566a36b0a2412750a9808642a28d9c1e304a93c062d08502955b00b47804aab95562ab42348abe9557119c55551b180121ae28d7c46711212a1e1ad83c494f72a1c2358a7aa35b34141158ce694ff10141c24a7d85e620da244c143091129ee53d8a7d08ce29fa8d3d19d0b49) (ReplayFast.packedGroup 6 0x148c10f4a7d97a600340c880bb0c2a03345f6812b1aca18040308059074e0e5401d8bf117ce3f9c5ec413182624c345f6461597ae2f8c0d58bef034e2f5405d8a7d043a04c41648bf31b9a0fd4143862d0c2a1a4c0678db694fb2f5c5f181a717aa00340f581e914fa2f726eec653214d03b613f8be280af0fcc5f9400d832202ec0068f87043e3e341118bd924722f74164822f25c62fcc034828117be2f4c02b8ecd1bba2fac5eb92f101a2069c7aa8dd8801b03b45f8850b0a42148c5f98be707e600345e981a917ae352e0668e4c8727087491081d3214e2f72006c0ed17e214845f9852317ce0fcc00680ab017608740f08bd9045e2f7c153805797c208bc5ef83371bba2f5a006cbe717e6142c0c882c9025618bc35b837506ee015c006801126163762076c0ab017608c41198bd917c22f7c84782d517a603b46a58bd68263465c5f380bb043e14845f88bed07260874164850b02622fbc0d881ab17a62f5c94d862f0d6e46c683e8be48263465c5f380bb043a0fc48d8813117a54c365f181e1247207a45ee81eb261a2f5c0d38bd514fb0c1453e530d83c248e45ec803b019a0164301866d1c3e2f7c987930d17de2fc40d880ed17a54c3e2648ec5108548e65ec8231045e2fc49868bdea363064405d821f043a465c285852105922f9c5f8812b072618bc35b8374a05f1b4c3594db79b6e2f7a6b7c2c924422f741408069017608740f08bd9044603b46b78bf107e6148c5f34ddd81da2fc40668be3032202ec6ee82c9211e48841118bd917ba148c2908be717e60fcc9728dfb256a48e26eec0ed17e203345f180bb16a646c45ec822f17be4c345f98287205e2f9c291821f1f1a2f74953806917de0fd46ee530d815602ec2908eb9054e3e3496d502f83220a1c1f9902f1bba01a40068bdd06ee142c7c651b181da2fc406680bb1fce3e1c5f3850b0a422fcc1f98e4d99ae2f92076c0cd17c6064405d80ed17e646c41188bd9211e4c3c1648be71c9a2fbc0d78f55261946c68d880ed17e603345f1819101764c5416486fb17b200ec90b821d2442016429481d317ba17ec6fd8be704fe4b9433083f117de06bc11c8bd4a62b03340c8931517b200ec7fc8058a62b03b45f980cd17c64c3c5f383971c9a01845f785fb035e1894989cdcd17a946c65f1819101762f7c13c8f8b059236b27c5cbe3065209e406685ffa11e17fc5ec40ed81da4be26f2d22d17b103b606680ed17aa06bc5f783f52616064405d8de504622f6484782c917ca38c47c591b10bf537965f783f51bca0b2437d8bd91ade4c46910806917b937965f180cd032237943498db69b5b033419482331b5a0c8a987c0bb0a523e1a726c0cd032202ac05d839707e2396413c827f17be2f740d9c259054903b6985819100ce03b45f3850d07e60e5c2f68615046207845ec40ed836a048c09a81b316a64a9c07680bb1c9a064405d908f05924c367c58be48c2b03b4033819101761852985c28717c539365ec803b04623934984c2c904394c1e3a08be3260b09e41438bdf17e6038c1fe8e54a607142c7205301851607c411192e317b14bfe1f286c51bde3fca97ec00902494bee2bf8beaa5f316045ef52f787422f92007c1a10596376c6f98dd91bfe003c10a4ddb8012002c6ed52f584e60a2c5ed8be303b20b2c10a862b1b99488e5f980ad07d20fcc1fa83ef17d62f9c5f78be924b60df46b984b31a9d259e114922284d709ac1178966a5e7075c13e822904214af60718beb07ca0f9c95e8be6a5e32d4c1f283e717ce4a9c5f745278a4e1692977c0110026049c3158210a55b4ab45f252ed8d661ad46b28daf024e4bae0078210a5d30bc4973c159029d4b96034827f1be54b8e1148be105aa2f6a970c1a117c20b545e952df8b122fc296ec58317bd4b6e186826ea5b30b2c5f152d78b062faa96ace1125a70cdc5f052d18b122f7a967c0d100b94b361c78beca5970b545f052c980be08b41188bdb258f423c5ec52c58b022fc2961c51307e637bc6ff837100263fc206bc0d7050a08ac960c391213118462418d7289bf143c26f8610a57f2f4c95ec45917dd137e000800b09bd196e32d8bd2a0bb0c2c82e52bb845e2f6295cc32917c54ade6f78374a56b0e545f652af81ee4aba959c58317e54ac677092af97aa06745f152ad8a260d341f98376a18f0c4403e818e9a570e341c88d2aa15f431c7c2cf85215e4aae23588caa553208c4138467105d308e577846715bd2d3e5a78c22a54f114c6d152a5819a06fa951c30905f94a862338a3f08ce04344964ae395c624d40868a44a4234844430529fa33a0b6a42bc857102a04344264489892e122294ec4a307ad39c62d48e70a53706540954e21818a3882361c049023d0ed636186bb07691846142822d0c212d862d382ef16c1466e419883f021a204a8c0d26b17993ef67c681f104dd394e1e8910e9b1b36f48178d6d80220dba667ccc7199e08a46754cc7845a08c46604b1f963e394a62cc0dd07aa466a41cc843107206ec4094c5198b235b41158c50984f309c663480d837636723a0c80d1b1a1d026c5c3071b1536367de8fc11b193ef64068fbd0a861dca7dec541101936367de880c985334dc6c68d329807300c61447798efa4a1c3bc4fe9893e3ec26b6c22d0466311a65fc307237131ce03980711fd11d1e3a38c1e980b)))) (q (q (ReplayFast.packedGroup 6 0x11cc6f4902f0961199e5f980f717aa06748228bdb00ce03b43338dcf014a37cc3698def1ef64ab45f34f7b81ee2f540ce802f0042009c006845917de2fb42588f7b08e211cc5f58be91da6104c270466797e603dc5ea819d208a2f6c07d80f901da00b45a985a509ea4b9c5ee81d905e6199c70e4dcf81f203dc1fa83f317de35e45f3466780ce03b407386670ca6373c309813f07e60fbc2388be71ae62fa2973c2571fea0942822d2cb20893e065a98f8117e60fcc28580670b4a14745f88397256217b2971cbeb01c62f7c1cb923aa43f00b410f40eda43e2f8c15c80ed16a60a1c13f8bf317ba157c86c521f9ba209cc822c02d043903b6076930b17e503b6139802d208a095c0768bdca08b009c13980211ba200bc00d802d16a6457421c821f1f0314942d24f599fea33241824ebd8abe16926f2c4030aba3e0211cc2390c09368e5f284c707ce03448eb86050d921c62360c4c707ce034435c86c10e310ed65a992a717de07b45f684c717e607a40188de5070a0e1c5f283b51eb210d46d143b587d22fa490f834f076937961ff837b0ada131c1d18e43160d36b61f483f307de2fac5f38be900e61bfa6a6c28d01820a9c2048fa286472f5c0ca82c90186029c5ef8293001a03945f19305065236b41918bf10d1e14846fd8f871bc91bd60d086f51ff20646068819100b51bd60d080d10002001c001803b024a2f643178ddf03e21adc28586f517ce14a45f985e987d20a1c6f9416f97c606940cb8bef17ae037c0b742d397ba01a45f185fb1bf61ae47be8bef17c205be5f181a117a606745ea80f7032e2f5c00692b1066e3af416981cf02de0bf482241bf8bf61ab42fe838707522f8c5f38be505060d340a58bdd03b217a407381bf051a2fcc1f9851306e106fe0a58bdd17c6180432585fb0cc200347668d4d064e2f5c70e90a7032e0bc45ea92e7037d052e144814aa5ab08ac8fb52b9a5aa2f5a8d2c2b9234948e695c81c2a43f03445f483e3082138061468e009c330d341f9838b0a160dc435b8605007a3de45eb8e1917b61bc48fdc22b17bd386601e834d07e60e2c28583710d6e181470c8bdf232f033c02d4e19871600f47bc8e1917ad3de6066805a8de3038c0068b5317b61bc41148be117b23de419b8e8584c63a12378cbdb0a162f846a682890de22f72358c6b11ceb06945f14d6d9cea2f82358c39101a20fcc1408069014a1ae430d8d650bf61adc8cb86b10a262f6c0f8908b17b20b2401d805d26022f4c6b691fa8d6301a414083f301a21ac28cbc0d10c361adc9814fbd850208ea31bc50b0c6e2f6c14582a7054a0c347de463787ca0344006851317e610241468be320e6396c0608bdd00de076431b8bd4a0e70a0c0288bd303420b2c802832706461a3c3488ddf25fa02927aacf8d17b5392e5ef8bf11c2b16045f94d6f859641cc10944cb9b5e3f620c8c3a317d904c68eb8be4801b2fb40068bdb02622fac0c883e717de2f8c0d88bd3059606ac5eb81af1eaa034426692391c2906465f1813117d603446b791971c962f5c0068bdb03220a0c052864b243e2f4c0d88bef0996070c91cc0ab01760c9c19482a717bd487e0068bdb02622fac0688283001d465e0988beb01a200345ed8067013a2f540d68bd31db7003c5f14e4b82622fac068800d17b606440d481a717a62f547aa8be300ce0a0c7254d6f9ade00346e8cee517b535be5f2813117d600345ed8191007a475c6e885fb041a189435c806700122f5409281ad17a5191e26584ae867b0e2475542398d921042098cbe302622fc40068bdb032202ec141833d17a606b40d881a917aa2fbc5eb8067019a08e45ef8d6f1db619143234edb83223dfc35c8be907ea0fc45f98be707520d548364d6f864e3b3211cc33d17a606a45eb80cd03622fbc0068bdb032208ac19482390c8f070c2648bec84730cf45e981a917ae03340d68bd500ce06c45f7800d17b60a0c0c886470c8a194c35c919707e22fcc11c8be6867b00345ed82cb032204ac0068bdb05960a0c0c880bb0c5a1a4c6d7833d04562f7c7668393864e0c8a19ec00d17b60b2c0c880bb204e41c472f80cf17b22f745ef814b84b23b6a098c00d17b608b40a580cd17ae06a40d38bd317aa2f8c1658131067a359400286010725052e6b7800d17b608b40c8814b17ce14441cb921f1dcb0a0c5f1414b82962fa40358d6f17da00345ed822d24722fbc1d380611bf639367be8be2829700345ed822d1ade06440a5838717ca00f49718bf31ba209f413b8bdd17be15841be8ee49ba300345ed81911ba2019c5ea81ad1c994b8e116828509bd052e1aa800d17b608b491c8533017a02ec5a98f3d0a162f9401e83a100ba17ec6e58deb17ba4b8c6b98f81086a052c978c1ef04ad4b8e27a85610a5935be0068bdb045a4bdc8cb8bf3013248e45f783f117ce35bc94dc5fb00c148e60068bdb032206c45e9902717c5465e04c80a3001a2f6c0c883f517de06c4726c65b17c5360696c8bd29adf198404c800d17b606445f1823917de06c48138bd284730264051800d17b6064425383ed17d20d5432d81ad17aa36045ee81d9047129f6067922c87274bdc02f41318352069c9898bd2801b185409881a917ae03340d68bd517c6003405d80590bf619841c992cb0261185601e8be4826300345e9813117e629f46b786149b6f) (q (ReplayFast.packedGroup 6 0x48741bb40a5814a0db45f980fb17a6019c0028be701da0084013800d051a37a409f80c101c62fac1f28dbe827f0db45f980fb17a6066c033800517ce03b41f0840307fa186c5f48beb0d6e0d4c966836e814b2f7c5f1813f019e02945ed80fb17a61c540028be701f62f4c0108027001a0f841f280c11ec240fc5eb413f819e0db45f980a517b603ec5e9819b000a2f9c073802f017e0a445f18bdd05960bcc0cf862b027e0fac2388be90aee0f321b6c0a517b603ec5e9836d17be033c239436d86da00145f380a517b6144c07d8bd305124bd45ee436d800a2f9c0528bdb0a2603ec5e9857125b20db22b8c0fb17a602945ed8473800a2f9c1f9819b01da019c30c86e30a2615c21b6c00517ce03ec5e980e70042009c00680c301a203045f583fb07ee2fbc3898be8814b00b4052836d019e41945ef436d826a02941b6802d08e618aa1b6c00517ce03ec01683f317e60a4c1b68224814b03ec01680a501a2033c5f58bdf1c120a2c76682b905b60cdc0668bd6814b142c5f180a517e214742908613000a2f9c5f983f30c5703ec5e980670336039c0768dd88c2700145f38bf307e603ec5e9819b00ce03b4073802f005a0b243788bdf019e087491086130c3602fc5ee86330d6e0bcc09f84710ace0f346f38be8814b04d40028be701f62f4c0108027001a14cc31582931bd202941f083e501822fac7b092e301c62f5c2fd8bdf0c4a37341648f8a814b03ec00281350a6618ac1498de917a6066c03380ed014a359435f8dcc8c57463c295859f0201049e1fc8bea800b001407d8bd3024e4b645ed4127824e0014164802d0a52148c7048e4a825303ec5e98027001a3772093c0fb17a6039c0178129070a36f45f5862b014202640938db51b8518ae6de8beb0252001407d8bd3004e00343158bdf1bbb038c5f18e5505962f6a315c0fb17a6033c6eb862a9b7b03ec5e98dbd1baf06845f14dbd81f603445e980e7024e35e66b28601026128ce21c80fb094e1172315c02f02520e141c380fb17a603b407381271b7a359400091f2825303ec5e980ed01ce0f8420283ff07f22fbc5f48beb034601ac0688dbc800b03ec5e980ed01ce00141f0840507fe0fe45f78be917d6068c03580d11bb100160028bdf019e00bc6bc83850a1603b45f681291aca18048ea8bdb0a462fc41d3923a800b00145f5802f1af20e140108027001a18ac07186ff1c02396c9114005805e35e41c2850b01da03445f68dd702520e8c5ef862d1aca28cc6d7860117b6016c00282149baf04a46b286011b9d35e60948d650c0235e45ed8a3317be033c6e18beb1b9f033c0984dc387522fc47188be4946700b4006862b051628ca6bcc1291aca18043168daf070e03b46bc8dc317be02643154dc3870e03b46b0822d17e20ea40988bea9ac3358402e4d7984564b546b0c005041d04a607d8bd301ce04a2315c0fb17a603b4073802f1ac20a34145828917e62f6c5f18bdd034201a46eb8df301a22fac6bc83a917e2143c3154d79870a142c315cfd70c563f626b0c0fb17a603b4073802f0042009c0068b5301821bfc06180df17d62f5c0ca81251bb2359403380010c022f5402d80fd01fe0e1c1d28d6317e128ce6d68bf30a52087a378c28b0d7f00b4984463981da039c0168dd908e70b24110436d8572434a0cfc6390cd2429a07dc0ed01ce00bc5a980f701f203ec5ea806708e64abc35f8bf3051a0a445ef8be317ba033c179836d17ce11645f78de517d2067c1f68dc286db11cc35f8bf305262f6c1468bdf04560a445ee86f103b203b410880cf255e03dc5ea8067146617f4309836d0c2a4b52519c4730d7e2fcc07b829117aa2f8c5ee829317b607646ee46f188e61afc5f9829317b603dc5ea8be305222f7417981d901da4ab235fd2af08e603dc5ea806701f603e40768b530d7e2f7c144828b17ba2f6c51986551af2142c6f5822d17e21bc46b08be68de30fcc30980d1019a2fac3788bd69af311cc35f8bdf05162f6c07b8bd517c60a245ee82f301f20c146bc8be70a2622626bcc0f701f215bc6bc85d6946703dc5ea84730d7e2f7c5f1828917ba0bcc1458bdb03b203b481746bf81f603e40168b530d7e2f6c5198be70a4e04bc1104a338d7e2f6c067802d01f203ec5198be101ee2f5407c80fb01da00b416a8f81044128ce5a9823317e22f8416a922f04411afe11580cf0d7e2fbc1fa92af01ee2f5403380ed1be637bc30c8daf14662f9c2898ffd1fe128ce95780f717aa019c0768473017e03ec07c802f16a61c5c1c38d6325ee2fc238bc6151c7d1afe6e780cf255e03dc5ea806701da37cc22c8be7256a4b0a333c6190dc615c2239cbe301ee2f5403380ed033a199c6f48a3307c2101c20484030c362f9c5f78be90d7e11cc38b4a338cce03dc5ea904517b603ec07c802d16a628cc285851917e208b475e80ed03b20bcc6f592ad8caa40be3298e1c946700bc3338de901ee2f5403380ed033a41145ed80f901f640bc30c8669005a28cc9738bdd214f07648534a3396a616942af8a329d7b2f7475e92e6946728cc5ee502f96a640bc5f783ed17d237966f285a4a05f2d4c22c8be7205e0fac5f4502f8afa3dee2ae85a49bd30084013800d0186034406083fd17d5199e07b8bd5208a2f6c0108027001a2fcc33380c301a203045f583f907f60fdc5f38bef17d2) (ReplayFast.packedGroup 6 0xe0c5f38d6117d60fdc1fd930717d22fbc0a686fb17b20ddc09984b0829b0d4c0a686b30d2201ac1cb828b059239d42f680cd17ae0e4c7084d61872e2f94319803d0d6e1814967419f8e8200340cf8bdb0dea0a2c0f88bd91abe0ddc5f386ff0e262faa6afc005019a12c46b68bd686ef0e5c01d83e11ded067e5198bf30e820034030c3771cb603045ee819f1bd6372c2fd92f700c10dde1428741001a02fc1f083771abe2f9c37f92fa9abf0e5c2f34377800a003425883770d6a36bc753813294671d0400680a9051a2fac06080d107c2101c201840917ce2fa45f78e4500d637bc2bc89671df600ec5ec81f11c9a2f6a4b3c22d04622f6c0f88bd88de32f7c5ec81b3851206ca0a7c6f1029d18ce1f283891d11068e5f38bdb04ee03441f0858317e6100c2048be917de01ac1a992cd1b8e001400681a317a647fc35a86b71b5e18143198d608e2b2fcc2018be908122fbc966835300d603441f081e917ba09d473a8dc68e271c4c2038bf3076a15fc5f843b5876a36da389c6bf001a3f2a095c00d080a04ac14586bf1f9504ae5a98bdf08b24a9c5e98dcf0bf6189411082c91bae04aa37ac00d0d7e3952378c2f11de91afe35f908a8dc73afc5f746bf81c62fac32dcbe105920b545e986f517c518e611580cf1bf60182319c2c90265186e5e981a10cb506fe1f98bed04f6033c1ca81bf17ba01a430d8bdb0456426230dcbed072a42145f182d517a606846c641bf84f6033c0df8f8d0c3517fe2778506844700ec13d80cf213201745ed85fb00a61984111457197ba065c9724223801a09ec7a7909917ba48045ed41bf872a42647aa40b98ae206fc5ef8bf117c202e41118bdb04562f5c0678633064717fc5f64223815a148411182d506462f4a2b8cbed17e206fc5ef857101722f5c06785ff0c670184315c6030cda387c5f1457187fa00342b8461b84562f6a05cc3fd001a038405c857184562f6c265c2930a423f2a05ccbed01c2033c1fe80b90c2a2f742fd86610ae22f6c14984ca8c2b17fc309c61500b917fe1cf8be48ae300146e58e5f0592061c6c040b9801a48fc02a80b917ce018473391ff17d2406428591b089970034029852124023e1c5ee8f4f17b106fe5f883fd16a6038c14684cb037e10848208be0837f14845ed850b070e2f9401e8be1213e2f5c5f180cd1ef20a0c2fd81bf1b96259c5ec44cb851a038c5f883fd001a2d4c7e58bdb17c2427c766903117ae2f8c1528197050635ac210838717ca033401e805b037e2f6413782291cb6014432d44218842126c212439387262f8a258cbd30e82033c5ef80d117d600340cf86ff17ce0e5c04c8095012e12c45f78e6d00a62f6c116851125de4bb41b844b197a61d040678bdf01a22fac006819f0dfe2f9c1cb8099012a12c41bb837500a614445ed44b1872e1acc35b8d650c0a04ac82482c900064b22239d2d317ad067e0678bdf051a0a2c1448bf317b62f74287822d1bd6197435b819f17ce0e5c7c1419f819e2f7c1458bdb045a0a345f9850f05122f746f586590da61a445f18473000a0034099845905922fbc7ef84b1068e0bc4238819e88e72f4c0678bdf05162f6c5f1822d051a2fcc28780951add0dde00680c301a22fac3a080cf17be38045f986ff01822f9c1fb814d06a62fa21b6c6ad23fd067e6d38bd4829b0e5c7a6412d83323dfa094c3a917e21d0400686ff25f103ee00683a917e21d0402a83f517e602a45ef809917ca00f41c3805d0c02192c0508bed239a2f5c264923881db02945f78bd717da132442140a981c63802052cbd7014a03b45ef8be300aa2f9c1f58be90132028c0298bdb17c202a41f08b53059638d45ec8e8d1d8e136c1e78422814b03ec00680a5051a39b207dc0050052006401580730e822fa45f883eb17ce147c1d48d5e81db014c07640a597ae2f7c07d83e1001a03040528bdb06462f8c19480fb0132028c2ff40fb852603b65ed80a5a07e2f8a002cb53005e00145f380a517aa03f407f80ed07c20fcc1f883eb17e62fbc5f484831ef60f32076c0a517aa03ec5e980ed01ce0084013800d14662fbc094812d17e6053420480c1033e2fac7b08e7717ae414c5ef419f800a2f9c966812d17e628cc5f7836d01f62f4c0768129033e05346eb8e5686db04b45f9836d17b628cc5f78021004e0ddc5eb8f7723f50dde094812d17e605345198bef033e03ec5e980ed0ae104b60948a3317de03ec5e9836d17b6067c0768005025a2f9a094c36d17b600145f380fb17a603b4094837717e604b62898eda825302fc1b68bdb000a2f9c07d8bd301ce025406880cf17d62f7c094828d051204b45f98bdd0c5a144c265437786da2f6c07d8bd301da039c1488be317ba06841658e6886db11cc28580fb17a60db41458bdf019e03b41478bdd00d22f8c0d08df31bde02945ea80ff01fa00145f38b5306ea0e5c1bb457197c606846f98ddf01ce1bf2239c36d05162f7c06780fb17a62f8c0d0828f17ba01a431c436d86da00145f380fb17a6039c0168391243e142c1ba86b31aca08741648fd717c50dde2d2851d17e10db65198bef033e03ec5e98021004e2fac71d8bd7032a00145f380ed256a39620cfc021004e003406180d101820fec5f5414d814a2f54017802d00d201ac5ee814d17d1066e289822b027d0536201856104ae05341e6413f9e0a))) (q (q (ReplayFast.packedGroup 6 0x49c1498bf325ae049c1478bdd05262fcc03080cf02960e1c0a68bd902de08cc5f88be107522f9c5f68be51c3206fa0b7c38705262fcc067858117e20ea45f38be507e60d3401e901300b9053601d822f00ba17ec3308f4e8297049c1498bf300c24b145a9814b17ce148c769835922f2421c5f0414b97ca0e340a58127051e018414b814d210a09ac5ec414d97ca0e3401e814b024e0a4c5f983f3051e2f740348be304e601840a6822f17b206fc5f0414d819e4b8471f414b824e0a4c5f983f300c2033c2858be5007a0d341c68ef917c22f9470c8bec824f014c03080cf001a049c5f58de317d201ac0a68be702960fac1a98233045e02e45ec8be117e63e1c84782d504f6142c5f18bd3034217ba0a6c12717d6014c00683f9018200ac3a08bf10a460ea4769414b824e2fac0298061001a052c5f783fb01821d0405c8bf3029a0e1c1118bd91f0e31cc3be414da56a1dca0a5d2b507d601ac0938beb00a60184067814b01722fcc13d8e750bda38fc285803b1f0e2f620a5c061001a1d0406083fd17e6143413d8e751ba5049e0308297024e4b445f8412780c2049c09cc5212565049e0938be700c20a5c00692dd043e1c547e541278a460ed4291800d080e3f2a030cbdf00c22fc409c814b17d6049c5ed828b0a461c4a093c14b17d62f7c09c8055001a067c09383e907c62fcc5f4828d00e60302093c16f033e05345ee827d00d22f840a58beb01a22f7c09c8055024e00346f98dff1fb20b240d98bf3051a18a40609295091d06ce5ef8127029a2f7413e814b17d603440b780690ccd05be0a68be102de2f7a0cfc14d17ba076413e814b17d603445ef813907c210142038bef17e639d403486190cd23ef20a6c14d04521bc20a6c14b17d603445ef813900aa049c006819f1cb605341f0840507fe101c5ec8bef17d22fcc0ea806b050a39d4102419f97c2052c5f580d117be04e402a812700c22fc40068bdd00d209f46f58dff1b5e06cc0cf80c107c2101430c8e7517dd067e039819f0ef506ce5ee806901a20a345f98be302de17a20cfc51b0a3e15b43be414d83662f7a0a5cbdf001a01845f8813907f205345ed814b00aa396c5ee81d90752109421080b917e6049c0cf86550ca63ef20cfc2a325e63f645ec82c904c60ba45f0414d8516148c7e5414b80c22fc409c83f90752053209cc12700c22f9c118813901722fcc0a5819f029b10840a6419f97ca0d345f2803d070e0fcc1b886b70c0a067a153c4211ad210920a5c38317ce2f941c68be700c204e45f2834d01722fcc1f9812706e2052c6f782d3054e2f8c5eb8289019a15c2169c139001a2d4c11482a31d0a2f620a5c3f31bda47ac0ec8bd902962f7209cc23117ce049c0068beb05a62fa409c8bdd00e2396c72a8bdb00a22f4c6eb8ee51aed04e65f3812717d60b4c5f48e450d6a36bc09c8bdb04fa3f641b68d7705030b249588bd282730ddc11b8be7024e2fac1698be91c8a1abc35d823100c22fc4006805320ce0a2c7d984cb1caa15b47e88bf300de0a048528bd51aee04e43e3437785a62fa45f38beb06ee0e0e7078bda86ef049c72286af0ca607643148fbd17e50b4e5f38beb07ca0e440688231024e0b4c1bb8bdd17c22f8c0b792b725c90dde00690051cb50b4e118800d00e639545ed8be707ca03441698bf3051a03048398be286db0f94068823717c22f8c0b782cb25ca37fc7ec42d387ca0e440688127050a0db41148bd917c20cdc5eb8be3032e06cc5ee82d325ca37bc1b8800700b508c61188be686db03449604231824e0f8405f8d4b257105365a9833917c1049e0938bdb0a1601845f8814d0c522fcc2898be704623cf41b68beb1ee20fe421083dc86db05343148bf3024e2f6c2898be70a1608c479e8be917ca0fbc01e839b0d7908c61c3812717b601845f8814d0c522fcc14283a917d62f94118800d00aa396c01e8beb01a2049c5ed83e905a6016a118c40507fe2fbc5f4806b06ed05360938bdb0a1601845f8814d1d720a945f982730512144c5f38be5007a08c484d8558846301845f8838707522fac06883e905a6067e7bc8472829b049c5ed8061001a0a740cf8beb01a205341188be700aa2f9401e836d17ba01a413e81d906ee2fbc20280c100de01cc5ea8be908b20f8c1a7906317a50dde5f28bed1cea1b021b6c055001a0dec72d4231829a01840938bdb053a067c5f5863717de2fac1f2838701a208c45ec825917ca2f741a6806917c637147be414d80c2049c5ed829d033e2fac2858bf10ab205345f3863721f108c611481d500764b3c0fc86510c0505360308bf10a161564006814d080a45cc2038bf2829b01540a680c0833f142c5f8800d01722fcc2898be707f21bfc1d4814d80560e12093c50b051607c47c6812717d63b3496d82a4824f142c7c68bdd001a05345f9828b1f96049c5f386b10c6e2fba0a6c28b1f9602d40298d4c80c31d04030850b12ce05345ed86f503e2357c5ec803b024e2f9c286839717e6017420185fb06da2fa2093c28b0e26049a0a6c0610e820034287851117e62f9c1468a1480c301840298bdb045a01442588be30506186a030c741001a28cc030822d04622f6c5ec8be11caa1bec16a83e109622f940a68cd717cd053620285d680c328cc5f98741001a05340308bda829b067c5198bf30e8200140068e5507c2) (ReplayFast.packedGroup 6 0x17ec3128dcb0256106c09480ed17e504ae79e850b25d61bf2030c00717a60fbc1f68060801f003c00180ad258e049c5ef8003018618ac9164057824e2f7c00280572575049e0078005000e2f4c00180e301be2fac5eb812517b62f8c1658bed1d8a1334442400f800a02840038bd30006030c164800f17b6049c5f28ff923ad049e0038bd300062fac7b080e317ae1bdc5ef400f859202840038bd30006030c0078bd9024a2fac0718bdf1ff248b2092c0a517ce0f9c1f48bef17e614a4095400f800602b40528be71fce2fc40f0821f001e2f7c2948e14814b001c5e9800307ca0fcc1f88beb1ec201865f980a517dd015e0f08003015a087c0078bdf04662fc47f3852100ae2f9a007c003015a00340718dad17d62fcc1f2852917cd00160038bd30006030c5f181a100c22f7c0718beb000a2f6c165800e800b01845ef800517c603ee37d8bd90076000c0038bd301c62fac0d080c324422f749728dfb032101860028061045e08ac07d8bd903c22f6a030c00717a62f8c0d08003018601840cf405997ca00f402c4061800a2f8c0038bd3000602b4034800100162f740308bd903c603ec02c85fb1b9604948478bda824b0b2c10740fb800602b4115821d17b5016600180c300b10186002800717a62f8c117806117b60b2c3b64061a62200165f1806117b600145f240d7824a36d4916400581ae002400082c9000e2f4c0d08003018600145ef80e317d60e6c7c4805a800b035c0338bd500d22f7400482c9000e2f4c0d08003000a003407d8f6117ae0ca40928e170c5a0564349814e81f7049c35692df03d2000c0568f8d1b6e03ea093c5fb1de22fc409c8f8c81af0b240038bd30342000c06180ad0d7237cc2fd86451bde377c06b865b17be2f9405c8ef1045e2fc45ec8fe71f0e03ee5f3850b0c65035e0038bd30342000c0618005001a2fac7b080e317ae2f7c6e683291dda2f5497492a480c30b240038bd317c6068400180c3204e08ac5ef80e317d6003e00786b90bf604c2007c00301c62fac0038bd3018600246bc8124800f003c5ed814b00c2000c00380df17ae030c06b822917b22f8c0cb82830d7201a45ee8f6f024e0c9c07d414b80064af40034127801e2f6c06b822917b2001c12c82a281af003c5ed80d7059201843468003000e037c5eb812705e22f8c0cb82830649049e0078bdb00c2372c06b82c91cbe2f740038f6f17b241c45f140fb801e2f6c06b82c900c21a34001800701be2f5c1788be3032e47ba06bc0fb01ae2f6a07dc003000e038c5f580fb17ce2fb422c8da317dd03ee03086ad0006001c06f8bd701c62fac061800507220f947c191ff06ea2fcc5f4850b20322f7413e8e5903321b8a06bc0610d5a000c00380e317d602b45a986bf0a163f9422b8be7257a3902030c5fb0006001c0718beb018604c2003cbdf001e2f6c1158bed000e17ec00180c30c29001e5f68007074601845f54007800e2f9c22c8bef17da2f7c0078bdb0006030c31c86c500c22fac1f384c708210186370800717ce11645f78bed17be003c5ed82770456000c06180ad01c22f5c0cc84c9025a2fa425784ad07ea03ec2388bf31e7a15cc6b9400797be003c5ed8277045601842fd86ad1b964ad406b80070422004c1b940d780c217ec35692b517be003c5ed8277000608ac6e5800517d603941f2836f0026083c164818680c32f7c0078bdb0456000c0618bed072a184a007c005001a4b2c099400397c6003c001816f17cd003e06b8bdd00e2003c5f5800317ce0154030800d024e030414892b2824f01840018be7001e2fac20392b281af003c5f5814b00c2049c5ed82770456033c0348df31bf62f9405cc03d07364b3a007c14b00062f9c02a8061024e2f6c13b80cf001a0fe400780b90e8203041488bdd00d2066c6f98dfb01ad066e001819b17cd003e0018be7033601840938bdb04ee033c0078be900d6052c115819f86461c5a0cdcbe302df06840d292be801f2fcc0a5800317ce01840938bdb04ee08ac0678be3001e3cf41c383a917e2186c26f8459034a2fba007c50b024e000c5f3806117c6052c5ed8277019e003c5e984590bad052e030812717b609dc11580cf0296053630d8be28297000c5f3805500c2049c5ed822b000a003409982c908b22fbc1f383f507da2fac5f98be90172378c1488bdd1cbe372c2fd80d79de22f92001c0d70142000a06bc12717b6035c5f5800700c209dc11580cf256a179a003c5130295000e0018051029a0fac0038be8829b035c5f58061024e2f6c13b822b019e04fc0cd814b8a2202e45f9400781ae2fac0068de3256a035c5f58061024e2f6c13b822b019e42645f980b9052214445ee8deb0cba372c35b85fb06e6001c96a400381ae2fac030812717b62f4c0a5850b029a2fcc05c839717c608ac16582130cb2372c6b285fb1fae000c96a414d80c2049c5ed8277019e05320a5c061024e2f6c13b80cf02962fcc0a6c3f30335052e06b8beb00c2049c5ed82770456033c05c8511072e374c5f4901917ba37ac6e5929a81af0dac030812717b609dc11580cf001a035c0d1839107ca2fcc0a58bdd00e20a44060805117a6375c38d8e5682972f8c0938bdb03b201a41f2839100c209dc11580cf1cae0f941c88061024e2f6c13b822b0296083c32e8dcb0bf64b54003866282970684140412780c2)) (q (ReplayFast.packedGroup 6 0x1c1c38786cb0db21bac82d8475099e0f8c35e46278b8a457a2f8c3110cd217143f945478a820c442a188f288f316ec38786eb0b8a457c268416583761a6434f863d0db21bac0b2847909a6032c2f8432da3ce0cb2274c1030b6623842e584e908a242ba29dc58709a913a618884e903720abc081881f1052189c29d836f09da204c2a392508a7714ec86e81f50bfe20b2313d021104113a627481bb061a238418881cb0b660bbc65844e98206238418885cb2182114446544278b9611420dcc1030b9611440dc43b58a82109a0dcc309037228c418481b90622042c38b83090f3a1e6418885c9146a0ed451541b986120c44085871711c216cc2e481b9021a1d743af8667124a246c1dac4ef151a141c86281fb1e3e35ea0dcc3090622172c18681b9076a0c24188891d11c22afc0dd89910a86411c68943b586120c4408185cb08a223841da86bb14590ed62338921021a28ba17bc4e90a0d042e2e583090622042c08184510dfd077e253858709a506e60818919145204342288aa2821716bc470851306220c343138653254206e41c385b90e0e1b2c4858105021a042c51e879f148210ac82d8fc1076a0d442758a4283730c3418888e10c4e194c9508513056616bc2dc87070e1e1a1436586eb12160414086810b147e28f43cf8a37026e10ac82d8d7d081e0bdc17c83b506a212a425584d50636077c0dc8dc092170c44186890b125e24cc80d895b89de4382329c6270566040c2e5830d08a228ec329870721da266a329c671058207d457085ff15bd189e15985af062a256c69b8f131f2e1c1c382904d0d0a19ec31386531a65256e18a82b30b5e040c47083110b9611444ad86851a660bdc4b3832d1f261a6c737867f0c4e194e166865304fa3d6a4b3c31512b61a1417b85b302b64aa24adc3150b5e1a64383832b0b0a16da494c315056634dc7898f970e0e1c440cc80e9209a1a143508ddf1a660bdc195864900d209d40ad8e2d01a6414c25481c091c3171476148cf826e1c0245dc1e70405047e017801f023d221653f902a8f8f152456f46bf826e043435f477d826e45dc34147138e2619223bdc4e1150e117a3b9d1c308bd1c6e059929e8e2f286c487810d14d91c561d4906c8e27377c73747019192043443746ff8d7621922f8c3e30be1058e0b1863f0c7619cc6c890b08dfb3ffc39046fb8ce62b8c3418a448def031c03d46f5862a0bda378c92908ca24b2371c5a105b51b1645d88ab08ca22fa360c40f0ad9149e2e4852705c1144e2e285128d7f362425f46bb90360434448427f850609fc66846b18622172486292348bcf179c47146979a62089414991f88d2709d43274691925e043456f466992b621dc5a58b5122322cca333ca3115822b2c491911915a5198e2ce85a325e1196e2608f628cb303f40aa45ef832617ba0e8c2b903a112ee0c984ba8ca303bc1ac42e9807a0ba21ddc3bb251519161848c08838b0c3c0e2463983563b2219ec3e50679053e262814e89af135c62c463789ea4912316c0c5245118ae01b8f908c3f0fdc79f426382f6098a135c16b04d5186e032922482af06b40ab46198712418230ac1e92111184e27891488c1f013434b45ef818e4a5a20ac05100de06b420a45ed8906356a26fc4df072a34aa26fc4df073e0e8c69344df89be34a22f4cd191a3d0f5e24d841707ad179e88088a88ae3133c23a840b07664a722b6c1bb20a114de25e90f889d713ac2f24513897a1752288c4a3061e3d12287c6b70c651436273845e83e708640f944f789363a0a26fc39b1a59132e0f385011df912fe0868162891b12541dd83dc891312341e080c1097e1222258c5731ddd12b627a84f904ad11ce06f81ce88374a446d9440788be03bc8cc4405849a07ca1ffc57321350b1615782c487eb33441798cdc87df0a64731434386863e8a1f0c4bd1f450ed61598700872712f421a8f2a80f3010c1b1860f00f10e0e0a584ff1b0e3f6a030c4ef014617fc79281e30096098403043778a42485a1bac5790ba10d0e2ee834306823ddc2e94373815a3ada1b7c82b119e043443a436d8bc63f2204cc6af0bfa0dbc04c805a8647138419183aa86b3491c099432387ee0f12174c39f1fc237f47bc42d39d2a36c4747428f81d6187a142c04d00960632140c5031d7613c4882427981e20542135c0f1034e0542131c0d904ab012404642318a6e2c22111c031049e0954148906a8427084c1178229194d084e652822b19450816123830904dd074688d8fd101ee3e3417041bf8a861cc414c8e1a836723540a7c14f1c8506261888188834713dc1c0852a833f345c67f82f31935053e0a78ec5167d066e24d8b1883233324170416fa06a0bf20a7c5ad0ae63b1459e414d898625d20a5c02f003e045a09cc3f707a20f22098c8e1119d04ae03984011ee904a620b81d0824f06bc6d34125856a46ea07dc4f509de1542076c4fb22f103960718d4e814b091c2b540a3877e15aa030c08b015a03746bf825080b3037404540578b420b62007c0f1241100362e1915a800f0f4479d801f2221001606d825d1ee5000e0028dd1000a028c00180a7001a2f8c13c930517be2fac32d80fa800b001c00180c3000a015c0078f61024a05345ed4057824e2f7c115805717b5003e0028127000603940308be917ae02945f3800717a602b40078bdb00b2) (ReplayFast.packedGroup 6 0x190436e8721097e13247b541b9861a042c17a81b90b8a174c2b98af083730bd408581b90b8a174c7568573164506e621388e10216144c17a8281061206e45688ac9158a06ec23c8699065e0a644cc44798d961c842328ab11f822b4a0dcc5c50d0619bc33b8d910c8211e409b8b4103761a0c33b86eb0b8a06e223cd0bb168229348b4442782160bd414085c5021a109c2e9857316710bd62e5830d11c20a0417a858f0ca6171423c86930cb2040c228810d0b7a15241ff8b328cb304dc32c46938b7a152409b86930d0619bc33b8d910c82367457784c91ed638e456f4693820604342288ade88f3194c2c7828105ea0c342e585c508f21a4c081810d08a21f1c2de46938dfa1a4671c88a088f30bd41408653026e163c47084790cb322946c490ba88f30a042c788e10b961714081810d08a211e42de8549165111e62e5810308a2163c140810d0b8a36840dd88ad08f220fa329c28111c20c2418685c50ca6196434885bd0a922b2a348c5bd1b4215240dd8aaf08f2265a32cd091154d194e2e285bd0a9223841848acb0b8a16f42a48da10612172c55784651c722b022c7c5c50b7a152443942f58b8a144c84888d68503144c18882810216253c4a585c521210a0608588e10622171414085c50622042c17a8da11f82257217ac311021620bc188858f05ea208a2c7c43f0c86163c37386cb0e4240f47e7458f8b1e190e232881e8b1f163c25392491059163e267840f103d11e614c840f20a10a064ab85bd0a92254212dc5f52051077e2d7903282170a040ef825b055e042c28985c50d0619bc6c8858f08f2190c819858d036604dc8b446438a820a0223cc6830cf21c4423c458f91c20c4441381df0216096c34186790e220a0423cc46b229d0a062e58e3905010bd62e58e388503077c085825b05ea1a0c33b86410502144c188858f101a11e22c7c10b03be0a04188911304b61a0c33c8711126e25147e089470cd223d223cc5c522261a0c33b86eb128206ec0dcc1b91e950bd614081df02160c3417a911315be3ab41868ad885eb144c18683110502077c12d810b0b96171471c91130d0619bc6fc8d91055e2b6c495813705e90a0623c88e103be096c08585130d0619e438882810b1e04dc57e8fc1167a19a44dc458f83be042c12d86830cf21c4423c88e1062224ec7e089530cd223e2140c1df0216096c341866f1b22238418885cb0b8a163c1408e390baa250c2538f6a8b1f077c085825b055e11e4470851315fa06cc8198fc115390a060ef810b04b61a0c33b864108f2059c03a81df0216096c341866f055e364447085130b96171471c8281161e14ee21591688503172c14083dd0a660ecc8a6903288f3077c12d810b11c2144c18885c512a22cec09b86830cde36442ea84a708ee10ac5948ead1639096e23c842d0612238412d8681156d11e60ef830911c2096c0858abf21c62aac23c8acb0612152c56689950cd21c1c567867109de43841634479959e3aec565425b8a760c44184825b0216077c23c8467123a163c56185ad132214f42f8c2991c19163e184825b0216077c18888e10a7611e455585b31f82199a23cc3110612438c48e81bb08f114ee12d830903be042c1869113154513a67568b2088f311e41978e230d32163c80444798b0a06ec2dd870f0dd614ea12dc3091d5a223a0efc54711c2144c186810b06121714432886f10e2219c09b81bb2176190c32086ef0d3e0cbc0dcc1df0ba9042e085842711c2144c188825b037216cc184830d08f2292427481cb10e2151c4678c7f0376219a2a3c311102d13a60aa80ff005e13a223cc47904b6109c43644798622238412d88710b660c348568867102e06ec23c8833130214f47e088748a4f163c398410b84b6042c1888909084e288418688e1143a28940dd846708f2150c4b944e98cb2054c87380bd035e25d4293838484b7040c2e5845104b50bd617c84e9233d096e186825b05ea2282274c3b3046e3a9457042f5861a0c4412d810d05ea13a40fa85ff126513a6186831104b6043447092a1037216cc70186790e2216ec2dc85470b5a17c449842f584b60c4418682f5087e1a4217ac2f5084f040c21342f5861a2b7c12dc25b0206172c228810d05ea26c428988e1020606e42e5845104b6043417a8b2902122c940dd85c5026e0cb418b83190baa129c0b2c1651a250bd612d810d0b96040c27484510372171417a81f51c0619dc33c86710dd61c4434c869322be194a349c8e1135e3f0459586698b5a14f42db4653837629e2313c1bb1a250bd627482f509d7152c81642f584b6043408185cb08a20bd42999083136a14f459b42f58b96114447082f50bfe26d217ac2f50d361c242db85ad0bfe2cda17acd13037617fc596425b8622172c08184e908a206e412d88f505ea251c2d6853d0b6e1c1c3388e0303ea25142ff894885eb0c447e0894484b7238418884e90372096c47c854305ea1c1c2db85ad12a63f044a842f591c20c443388e0303ea25442ff895484b70c2428983110b8a0bd4923815308ce06e42d988e106220c340e582ef1a2a326412d82f319f90f8e1a884ea85eb043c23384e903720c441f182f511fa3f0447d42f5855e16b42dc87070e2219c434286a11c060bd4349832a87c7144c18883e3104917c67e085f087c7043c27483870c4e150c21584670b76))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac8b1437589820dd206bc0d7031924c69238da69243406c2d781f51242388a496d11f1f4a24ae0fa8927820624967a3912305bd248614b82de8e930c443a4491d9cf609a248dcee122b12036406881e9233139c0a882bd22a11a4e85e8720802f005c34944bf802e12fa37dc0170df51b4600b86d0887b005c21e443b802e10ea3b4c0170ed11a4600b86908c1f005c307471b802e1c6a244c01709110d0e00b83428257005c0954917802e41ba485c0172321242600b8de28153005c05448ff802e462247cc017234d23d600b8f2091e7005c86d48ef802e4962472c0171b3d238600b91d2919f005c8ce4413802e104a464c01722b9222e00b8e5a910b005c73640c1802e0302019c0170065208600b8d34901b0434434480586363c3a3aac01701123d1c80e8b0d1bc20632195c32b046e0a5c7df474f9816174a3a5c4f5238d1d26044826e8e7b15cc2eb44b1a4961384258473986121e6239ac24722720292150d1b705411ca62ac85028e47005c21d920f00651c761858f368bb70c6c2d244b5837622c218dc0171c150b3625a85da859712f418c42638ae647c208cc5770ba5037e00b90971e52090c21d40d7a37e063a02ac555200d014e131817b022e046c07a868080a3033c06b402381be42fa00bc8050e9e005a010c1032065005e3918805002e1d2480887290e7a1d5423391170e3a128c39c4017a0220b3402a805300a2008400b82cb02323f347fd85dd00460b8439a859d06710b2e1668021002e0464029805105d63f3460d8c490596316a166c0550bba0c3c67d85cc8047005c011874b03fd082e159820b06360b3239ac0530e6a08a41178c468e970154186801700463bcc2e6473580a630f41158c408e5f311c1148c408bbf126474140558e96177c02a874f05dd177e39a872f0a9e177a3f6c30b0fd91f1e035806718d91d0e2598fc28e5f0bbc02a41df855a077a16fc311011209c202ac05520221cf202ac7291c921f1c4028749087e014c028875520be3f3402a84a70e5e16bc16f472f8b721c1c38786d90dd6478c3a1842b0ae21ce202ac055206e1cbc80d81f523e90b2e029805105960b7e16f872e8f8f39243aa8f65222612dc3a4405580aa014c028907f08c51e762b985308f33091c1804769860e45841a147658aca15ac14892328ebb3e3484647478a9e16f42e18f328a0b13cc0f085048bef0c5466685f70cd11bde37b87468df701bc86146f7980a05840ad8bf48de3042413846a58d4a0d92370c06500d6300236dc47f08022a1a368c45f2056168c34846cd80d201940358c128d770a6447746939a6a113a333c34d0ccd1a468bc91c48cff0d3480686ae8ccf0fcc6f84659808e476221ec5a5087710f421d80328ca73b3405f825a8c7f303c2834607814a100c787453f8096080a29dc4fd048a159a289c309048e09b20b7c16f060912fe0389092895f0e448404477815602f421244478b563aca213c30705f90cb64428d58863310d422e425f9ace39ba12dc0e3084906e68528e5d23fd06de12391f882c71a042cf8506821704d4196410982120c440858163036e04240b1810b062224fc4ae896109de43140dc895f0eca1da418489270ca617240fd8d7b11fe0ef40198477151a245a0dbc95d0bfe25820b2cfad0b15058e470810b0212239408585130212194c21383090376058c0db81651dd226fa0dbc1b7026e194c0dd810b02120c244cc8ee9084e0c240db8137021604240b1810d087e238418882c703ea199c2ff8ad4836f109c0b186530376042c28981090612171425f863f0c7619cc6c8853b02cb473c56441638b9638e432981bb0216144c0848427061217145938ac5136e04dc1968319062e058a084c653084e23841888309061a172c2e28e39036e111c12d825f1122171418683090622144c47084270ca6172c71c81b7088e096c12f81bb026e0cb418c83170396046c41f92470baa054c25381091839058e2ea84a702c60426084816484bf06ec35f81cb0236225c7a1888d08ca42da12dc3090622109c32985c5037206dc40984af105614fc40d8829081e0a6441684ef0bfe07d412f8e030ace096c33a44af903e3d0c41444478a260c44223882488ef0c542d8867f0d363812223c5cb1c72144c46481b70ca6144c4708311084e0c3408681bb0b9638e40e5811b088e22bc2328c3a888f17147a188d6836f144c47083110612194c21388d50b9638e444a8827119604dc215810d0d7e473c0db866f0cee364432086cf1e0e11dc788844707da010c37b84af0dc2181a329c42711c2144c1888309061a172c3298aa515ca24b409b8e3915ba473c33786771b2219047838f11076601d41ee8ad68ca7194c289830d1145194e2e5830d0d2223841868311084e0c242e2865308ca196435d86930de23d0c49746bb95423d0c5534693826e1afc8e784c9231a19ba32cc30d02162aa41888935026e10fc2e2915f1ed61bec36d4653861a0c4421383091116435c37e45478da21c82213c30d10ce0c2447085130a8e109c41945d190d221c4232886c884f172c2e28299084d163e2c5917f09a5109e432887110de06ec09b832f0d3218f436c880d0206114429d886c82ab05540a990e701fe00bc05e838508c50bd625382f50ba106e60dc842688f306bc0a944278b8a174c17ac57310ed0a0634386890d9a) (q (ReplayFast.packedGroup 6 0x1d0a578caf11b4d2fb67cc82da9283250488d4b0b8b5235aa159c2b305f112762d4849c948f04347d490b30b6927e6086918b23d123162ff88c4913f366c334443b961627e2051c3bf01460914019843b1b263bfa327c439148d09f613e864e8f3b13bc44f879c97d713bc2d48fc6923b17fc06f42179f1a085c48e489f8a3e13847964257913e095405682569287250c7fa4be99f1a0bf25f3c5332106257a5f2cc4b0452310a5e9c00d17a62b548a843db9d9a12141ed49f793ee25c25f1c41307bd2f865098467140d2f7e28d902a95ab2b541704bdd8a42482a5edc07100da029c0598fa097b302ec49f4bd78ae647e25ead2870ae92f4e00685d293ef0a644fb429584960a522bac5770aea0302132c04b04c907be0f7874e96a717748e84b4b8ae6488492d4b3d8376103c23584d4907320e46594b39846e0ecc7524b37877e125490c848b0b3e173c80f450584420ddc2824b338a663aec4af4b2da2fa3db252ac0c10bd62952595c56b0aca15dc7b6426784ce15aa454cbfd247a000a112c8a90449185e30b85d2965312042eb45698ace15a427d83c495ab11542ea495782a606bc2ea43b187620dec21148bf917e22aa18dcad500e20c6c4ab80328d7b103c35e4a8b8b5a16bc5454b0b88d627fa296c4f50ace34fc2964b05a2160f72111c4fb04462c3a57ccaf9160a2c2a44fd28504d112d625a889e963329fc9094b0f877a15aa210c06d08423e52485ceaf1215108603980a7016a10841ec481190221172584c9170a612b5e43f820d11852b4656b8ad095e306bc230490b89ea242a415c20d10552b865ff838d17fa000c570815d1849242e86c890b00652bbe79e8feb1e592b8e6308c63071a3192570cc37071a30e256ec4f52155293e1cd8a4e902302f46dc46f78dee08a440848bf881e22fa1bbd22106ee47e256dc6811fd2208256cc49f07b92b5e1d1839f19e5093e148824e95ab159c2b4807306352b4e56982290456332a569ccd9045e3312568ccf5073633e2567ccf5071a33da566c0ad01760722558c25922a9070e06681c291c7238c1d2839b1a3917a62f48d1918f52a26146857c949f0e3465048e39a4a0e8468d48d1892e3c5236ac6d50b6d22a614985d285ef0bdc8ef488982063cd237ad12b1511179e038806d1f35177e946928305ef07f400b42cf83ea49da154c54b0551082e18a8e0481bf037c10588d108ce3b14471420b9d5a2312104c86d08ce21c206fc88910be22a4424895f0b5e16d4382867b0e0e19c406f889b062a293c43b40df9152212406f882d12be16bc2da87070ce2082446891e910ed082618485ab0bbe257c2d785b50e0e19c42d982ed1152212406f8877223e07d438886a10bce072c55840df92be16bc2da87050cf61c1c34280df11360acc18a86f523c230a410582cf1b3208246dd40df92be16bc2da87070ce22b3443b88d106221d4c4af85af0b6a1c3c37587070ce2447c7d288e703ea040c2d491a911c6037c46d842b05ee3c9a566c4a110ee447c7d281f50206477c4734acb82123c52562c4ed2155293e2d7911f0be6089c5274ac383ea43da55fc2df00461d2254fc54b153d2ade13790f504e12ac61978297044e09a49108ca89487045408988f4926b083452145eb898624d20fcc5eb03f1044606a8110955f448440b4aab9052441c45349a5818a2692196c4ed065917de2d685f692ff02744bf464787ce191a554c54b22d51cd61848734877712541dd463981c218e2370c0670dc12a9e0179068939702ec8e549a5808638da244c435091125fe04d8dda8c8f066432348e5874a49fa452d16111c9066e248819a8e3b11ac45244d186fa10b42038f3481bf125c805871d036a020c26884a701bd0aa67dc916d22d5099613282a891fb14d42a188fc92bf257c2a185351395257e4af8fc1134925ee4bf846712f52a962e1893e953f0df48e084ed22de3ee254dc5af0b5a2a7a408cc7717ee204463a4a67a21e0eba52fca6714bd2a2e54d846715152a8e017843723312a8605681c8953b007c0454a87860e239253cc5ab093235a2526c2eb0ed1292609a8166923306bc48c49a58a82150c4d24a458b5213da092c12505c128fe8fc8ea504cf15d41e2421f9f1a087a094c5a909ee099c0944a37809601340c74a3383620b824c1c03311ea45e24b3c9670a86260a517c93f0ba60a4c170484792ce150c423499f8a86267a514c53306fa0eba249c4bd09263f0a50ac8ff0949259e4b384ed138714cc281449d893a178c6c149838a6a260a4d9c5430a6a26cc4e148478a6a211a4cfc535133d0a2e017801f1429087e10f828b04d1289605680bf0845286e2d484ef151928563a08533138f23d4281432d89e20cb24dbc8df08ce23324d9c467136526be098853d1089064615a80b722363f44873819088c7168c16b846293330424137499784d214fc136499588d221a24c8cfa308123ad2368c12f0da1260620488fe8af315ec2bc80c092cf257c2d9896720ed25ce467869092cf14cc4e2896186fa492a4afc543138d257618491dc921710dc485475589461d524abc3c30ac9255618889538112128c0c5494784da357429f4943a1ce0b824a0c3071f463ad492b8fd0927f31e42e9493b8b8a174a30ccd21182e349430c8d1c838f02bc05e81c6926f0504470493589820302499c30f0942) (ReplayFast.packedGroup 6 0x1aac302862c957f3ab4534c07b07ee108a4a9c34f06c5249e7378c84901b0d4c1f590130c591bce08d811701ea112a1dbc0491ae1070e3f48c4682bb05840ae40c384d611c424183b719c502862668e511ef101ee66f8ce70de6304406c8ca900f6339426680db19aa203465586010c0a192c36480c30142070c1948cdc82bb057462440c3901a01ec67280c308211bce01b880d01861bca406c07b19ca339c3aac39919bd13e61cf8cde82bb05640ae8c8501e2415a03dcce701ba30440708ca919be00dc1cf8f790bfa182406e8c11006e030c03d448d96ce17321edc5a70bb23f8a1dec5a91a850dce83d90ae831b063411b90f2862b0abc2dd8faf21ba249c388410b862a042a1adc08507b90bee0fa8be6838f20344564101838e0dcc37d8e730201073e46782d882932f542be4147828e3d1c188895301e201bc8d0808902921d247df8cf31c5e12346d384f91eb905260a38f470622254c078835b00de02242d4814919e612345868fdd05f643a47a94149828e3d1c188895301e20d6c037814914d2345a0a4c2df05120c440a389531e8e03c41ad91a10b5205241ed92f0828f051c0e7835b0b5213bc6cb435b877a13bc862928719e6310401941cfa356073c18884a3011206340a392870b5213bc5a680ff1b25051e8d591a11a5e2c340e783cd203a46842518fb10c72051c55f41cfa3422c34017801f06b609240e780bb1fde1d525a6d1a1157f33cc55f4b39a39e19bc6c88df91e0e2ce4785473982921ce2493c1f50d42249a195c5c3062201f45a690c68217042c08186830cde19c46fc869906563a72085c4a301120c447a3818d036a042a53ec5dd0c89292e22d84610872061a347ccf9045634421c4c52105263e1a1b6caf71496043449c433b8906485219cc01d246d0c7e18f8391072a32e218fccb5074632da18ec0b702eb0c1c7e8824d1a8a05d418e85a909de17342d48307056a2fa465f911b03a2423417085a5067606b44c191711a7628dc68c88c4863b2f4c42383071a8a05d493285bf0aa6080418e8b7d22c50c766a28307056a2fa4170817517a6499410085bf1a8a154c18f836d060e173442382b517d20bc419382c9211a0ce419d831d19de336c6568ef50d1e37ec53e431d908e0b2418e8d090712372c2fd8a7c863b211c164828317ea0c740d28197197a32bc22a82270896333465d4bf584020b243478dff184e40e218fcbd3108e0c1c15a8d4517d20b245d98b8f05060c7c3478dff17ea40e218fc84717660bc419382c9063d2f4e93285bf17a616a450b4bd3860e458c0bac5c724ca05d4936894082eb30049328d45223605d4183817102f2171c15a8be917a53006183911b24ca170c69085c7056a32fc0a88d3b003600bc60081d09a4338f48664d1f861e16a42ee8d429a370c2c0ee87ed028a346468b49838b52260a68cc5ff14d1345e47a85069a2b0c1c67b85d31f4633ec54480ad05220d141368cfd82fe136267dc93f19ef00943224cf5837604347a5493b92763d22679c1fd03f600ca464c8c906090e2613b822720710be61c482f8926f1694354c5011dcd0be630586a9069a0d92162c5dd126e1912140c2af026e0b1414083b305f208dc75242c5821a04dc16290d11e0d33662778247218a2c3c46492a28bc7178c2d48d3c999b20fc23388429997114c6ae4cab807a016c59a80cd195533261e785cc998b0a644284cb3817e391a415c82b103131de0c78c77031911ce23980bb1c2132c67ee83c48e17485c84d43498e16170c1a443f199c20fc46744ca7a50631fc0904243848607ca011c26f004609c2652c5ff156d31966328506994713c43ae4ca1819e405a64dd1c1006607f4284475d919e1d740194c9983fa43da63fc59f218a2082226c14b089931ee24a90fc98ef069c2394c758b4e17646a44c598572435219fc5dd18b20cfa217c42f0b5644d48a24c65809e23d2582c30d06852a86582841c867f3ad44c88bd9127e2a24550833e85bb0ae416e43cb9fba0f2a631c11523250ef61de8b0c98c30ad462d830922a624fa62dc2b51e191dce2ce8d488e371c6c1bc8772988309143a44b3789460c2c59b911d18812cde0a48b368e47125c0a3872298b30c3c1a143fd87720ff494e474ba1fe369a296c74b075214b2625c8210bb526062ee830f232a454c7d189810ba5311e61d860e926f24dc2894c43a0d6159c126803298830efc8754c3b8062433a61cd1af112930de2ba895c840b49549108636810f0c241238205010e309658788a4983713d4604c57324aa0df49274735877e1cd2602c02f02a1101615d840486270424189425784ae2ada600c4f511f126564ca886c880b13f4202475586221d52257c22b095d13e6012910c83e713e40f94b0f89f62c3a029c04900a51c8e4688722895f0f942574281821a0a0237fc1590dfd2ffe46288c097fb11a452346458c8a17525fbc5731c8524de123873525262574201893686830c3c175834097eb2df41148b8e97e74a447ee48d180de01cc24547d7862223422f4c5e90fad118e291846297e30c2c7a4470185de1c023aec12f05b5085e10b821e84af012412b470186121d747a444498892416c38088248db7159436d85d69487167c521919297df13c4283412582ae04923a1ce4f15123ad21a3c227068d18fe6cb863e83e70adc0f944918922))) (q (ReplayFast.packedGroup 6 0xfc67380c7033205842648ea88197031403b407999ce003c62483d11ca6138479c92670752337c6758ebb0882033c66a8265198e26c203bcce319ce01dc67284c707460f9c0078c49007208e402d407799ce01ec1fb807908460fdc0078c49007201ec1e88c1119be0e7c02d80770bf605640b0815f0d1a18946548c8520961bec6358c6f04e60c9c7718cdd05e206941904079898a339c0078c490072337c1cf844124e100466728cdf00220e64673401199ca337c0078c4919ce42a4305862101961104747801100f1047e873905d02ad03d68268c6e81a7003c624815b01d6339c7478cde814301ec1fb800f189218d473f80a119aa222c1fa40a1832601ec48480a119da034c0e08ce719be003c62480eb01863a3c264861d19d21ab422c818319c102861468cd501423372079c28f19bd030e0078c6f189203ac66f8e8f1d2e1872050c0d31cd5003e05080c301e631bc077800f19ca40940d3815c801f0284007902501e631bc0778cdf19ce0e7c0dc400f801e33841fc80f318de03bc66f8ce7014213145c286010d4e03d408f8457073e11bc0918ceb0e82257c3078ebb199e268a091ccdf19ce030c0798c6f0142003c6709025073e0e14077851b181e141c459411f801e338406180a106ae048408f40f58bfa193466f8387007a03d41a5836481eb003c67083a919d61d04050841701e631bc0778b8501ea168c3078bfe81eb003c670807b0186028420b825518220314300864b0bf603cc63784c501ea32a42f78c8521ce1054139845919d2048c096848519c5048e0798c6f0142105407781ad2482030c77190e7001e33841d480f5082e139424385c514ce092c17e40f585b23a02079c00f19c2337c0618b85024600bc07980f501e232140bd803d032a33940e48e9902d507261fc83a91ac5065609180f1190a065466f417b81ea03cc017800f19c2337c6738b85070e0e641ce817a8247337c673839f0246321467380a1098a39bc3178d650d2a1804236843f0373030c316815d8d863042091c0c3024609ac7a0811a8247339c66f80c30142131465480430c021a9c236843f0235010e01e8f78801f028481280c30086304400781b918dd003e091807b0186010c608914106d6337c0508b8508c212cc25c8109001e136c642825f19c9010e1b580c3014213140e48ce5008631bc23084b30972137413c8ca905d23212021c043014201d424d815d07b9010e0e68ce307d601ec06182551822337c021834d19ce0e2c3528eaa839b01ec061825518220724672836b014213140ae8c6f039a0fc426e8ca905d2494c64242e98e2617ba0aec1c919ca339c66f838b014218b42fd86ad240a33a426e81b1195205744d241cd8186339c66f838b1d561acc6b28e6f190a2ffc0788c0e8393339c66f838b014213141f280cb25fe10420d3cce7074638820bdcce519d60fe46b140c399be030c608817b195205cc642819301420564262803d019a07043248dfb00b603561cf8ce68187337c6738159134902860e683870142337c06180d502b2069c1e88c11008601da0d3c0a114d2030a06ac0c3014201ec06a83d104a9060e1f98ff281ab07341c38e211821030e67381a71822060c06a81b9018603540e683af034e304466f815902f632a4174845919d106e607786c2834f07341c38e208187338c05081cd070e0ea467080c319c6073405083a919c20fac66f807b01aa00f4035838700da069c0ac817b02e632a464280cd1ef20ba40c985fb19d21ae41fd81b104e603020d3c0490306355406acce319be02840e6838718de03541d48ce1007a20348ff8c110d661adc6b286051cde3de40dc8c85195211c40d3800e81ab338c66f81cd070e339c06a8049009a3044667901481ab31bc66f81cd070e060c01e80d502d617ec3128e6f076d05ae02f862d163e333c6fa8c1081ab337c01e81cd070e05644d28c1102f605cc6548c851d323de2061c80d1821028666f8ce719ca07341c380a119d2030c65483e7098e191c06a86d30d8e1042061c07b018632140b581a70391030e67280c318de06567378d650c022cd2061c07b035219fc0e440a1839a0284654927b18de339459a85fb0c4a1a8c061892681430734050927b18dd02860ca8ce519ce133406a81cd070e01ec01e8b350142181419386c90e32210c1f4829919da18a466a425f84be0cf233fc15902f619fa25ac4b5103d19fe7608c10839b060c0e690af19cd073633f85b319ce337c03d8d530bc2353c6728399166a17ec30086ad0c4a1a9c19e846f19c2133422c8ca918de06ac73781cd02d6321233fc5b31aa6170c2e285e119d2339c66f807b170a00f41cf867f19521d542638ce5154211dc0bd8e868eab339c66f839f116119fe2648f691ef10ede85a8c848307060c6728ce7076e31bc3aa843f19be3d0459a85fb0c4a19fc2668b4c8cff48ac59a43b799ce060c672875519ce060c67283b719c2254c22c8ce9098e22c21dbcce70306339421f838f16ce2c342668ca9076e19fa5b3c42d1b492d366548e6f04d63212586cce7030633941c788b112a7451c0c1895319c23ab41c38ce5087e01ec12a867f9822337c19e80430cfd254e756838719ca10fc66f8f41007a2cd427085fd19c619344a94abf966a0d3c93c41839d5a107455f8ce3070e337c1a7843f1c72060c608804306c6) (q (ReplayFast.packedGroup 6 0x17fa09ec3870e5104c66628830825b29ec64d412b8bb24002082c49f0bbd03de16785fe81eb15d440240999faa1bca009c0f310d621cc2d48013093e03d2009c0990026460c43c409981323b142e8409981ee026443580f71f8221a407985a90bba21e48a7870f0dd621346b5849b10e2103c17a84ce81ef03cc07b886b020a31ec426410581e621ac68f881701ee0414432886f026e17744ab872d109a2c14419887501e60b8c431870b041a3222082c0f30b5217748c28d15109903de43c801310d221d42d680f30b5203dc4388d7d094e3e8a07bc0f310d6126c07acd6b109903ce082887910d621cc009886901ee453c38886a110ce03d40798832820b21cc8c185d910ce21ac396886910e621dc42684ef18ea20cc40b82990246041452288710ba21b02091c447093e1ac42ef407b85ca1c2c106807a823f176489882b515a904462ee9002820b04244264101a36e39e207bcead1329004e435801301eb051c426401390d603d47e0887510ee17fc0fa84ef10660e1c0308ead10de259c2d685b5102e213438686e50cbe1c1c36c86cb0e0a1cac436844908561c84023810507c6004c2f2834d069e1454783856f026e3c3c37f40138026076c650823481eb3ab4762820881e7344c7628aae81d71ef43af40e9856a250a06ac1371671034e2e6859d05f9032e0de91ed09a9031e2d48d68818b13bc05281fb03fa4a241e18032818701240788173022d0286106800e813340f4439409790e6230442e88e7012e225c9348c5b010e07d480d8886812f49a404c8103012e3f3a04cc8471f5d025e460885d055e49a404b81f5058219e438888470b75025e7a381b509460c44619809505be1a1414b8699065e23bc453409589460c44044818d0e9102462d686d50a2d023e24d8ed480f307f44c140778bba3b2c152405f95120d0201bc08f00be0b742848077006e0a2c6798847200e25c201bc09100be003c1648387011e00dc60b807919fd024602f850900ee0b7402589c6806f023c02f8509001e0b241c38e27182e3aec68e80370c562ac42fd85fd1a0e372c3268277041e004c1b2408f80be01dc047801d0062073a047c0770a12023c0fe8ca30a05023e02f90551d762c7c3a182a280f33a2c3154077a50e1d4a02fcfc10a1207848038387210a3e1c059807700f20b5c0978983009601340fe8f3500be211c4b840798a124214371850280ef140c28490851f0e02cc0f09007070e328c025804d03fa3cd402f88470a7223aa02fcc1718be215c0ac90a2804f23ac1b7813118b90046013802d0da1003e66f8ce700f60e1c0078c49007201e403b8ca90022338c5c28441157e33941d4808f0bfa18b402f816b18220cd458f408f801e312467384410022338c1a7807b00720e1c806407b99be03540078f351892337c6738441115901e60088ce319c20d4c0078c490072339c1ca80990c9a024203bc07b0022338c66f807907da0664035807719cd01ee04b807b19be01e40078c4919ce1324220839f11623064456407b801e312466f804700f20e1c02d86010d4e339c2648f5680f30044671800f189233a403c83eb19c201ec01c8f790bf6189422c80f480f713e4673407999ce13e403c8ced19ba065c6738ce90022338c035800f189201ec01c80cd011e09fc25f81af190a056c079409186ce337a03cc07919bd023e6d58f7880f33374143819719ce0044671806b00ef0e7c0668dab008500fe23883cc802300fc674801118220ecc03b80c5019e339466a83d104ca2ffa01fc011182200fc66f83d119ca003c6248ce70882011c1cc8b350bfa19341b4403f8802003c624803f190a03ac0088c1119ce01ec66f80790122023c0ac801f1d1e0a3c1e2861d012a11c47504079801e312466f8047080200fc64280eb00ce00446088ce700f6028400f804b078a0f1c6608471073e12ec654812b04e6090466881d7047619946fd8015166a016c1a68ce500f23382050ccdf0802003c624803f190a03ac0088c1119ce01ec04681591d1e187431880a11952060406583c908e2031c09e40a1801e3124673803f190a03ac747862103260b4c67280a10362030a065c159190a003c03d8189025609046688eb119b9031e0ce8cdc807f0044608807b018e33a424181af007e05648508153003600bc07e808b1e1a17b201fc03f19ca339c0088c11018e33a4200848319be0e640078c490882011c0d7807b00e603040658c6f01d23a3c30e86230cc21ab4355920319c218441b1801301a611e40b68ca9099a0442069c27305e2092c70e8cd08197031c674848301ee055c8468ebe818f00fc67283b3018b034403b403f80f6004460883d1007e44545ff403f80f60044608803f19d20ecc0b68ca9019a01da01fc3d100e6120c0d7833b027200bc00f84fb1b4e023c2ba8f0e8023339c0078c4900f601d40628ca902c200fc0088ce9018e32140d7890919be11040658c0d18dd032e24191fd023e055c1858eeb1449031e0628ca9007e33a40078c4902c2004467380c30362028431080d28143192405040c599ce031467083950c5a17f4326800f1892196466f40c58766032c67481ab00f604ac6738073001e0d540628c8509061844063801102b234ec0a88153003603f41258a870201031e30881ab00e615d475a8638818b03140078c4902be03ca01fc00f1892) (ReplayFast.packedGroup 6 0x23402c85bf1f1e023c18385e11e86169c7d18075252a14dc84d8201034a0c04002909c809f3b842868460800b168c2d082bd057646641bc823b11e60014027408f9a62421c213408d8bc201647a181c50117040c79a8fce80eb04242f086450a6e272c49f4059838a17842df85a700b2040c13980751e6a0dbc0e38881041a2b4413583f91da6106c6d48d15187501de06e804b222a022c1ea90fc80eb17842de807700ea0a742aa85ff127d01d606d807500ee178408485bf068a042406c81871aae006c047808c81b7040c79a80f91f9d01d608180751f1e036c19885e10b7a16fc2aa813702d209fc2f085bf005a0d6213fcf8f0bc216f42aa8331194905a677082ff0b42141a09bc5e10b7a155407cc32d0a0d036e3788077820601d679a885680b316fc38585e10b7a07142df85a7050201d403b80db00b2466422f80f902d101660258df50b7e083c21c827f061a016409b427f8b7e17847a2827f030e0d1213fc5bf041e118426b813795c601ea06dc0770b7e083c11d80db2332167c2f085bd0a0e155206dc0db00da006c21c808b08b60a742f540778bc216f42aa85bf1f1e083c09b827f066e0cc42f085a700ee0a74137828f248e0a2a147c02d241a03e43278ee109de4b9a03bc5bf1f1e083c09b827f066e17842d38e3d0516193c27780768517466421a8d3b0dee20aa13fc5bf1f1e0cc413f8337041e2a8c2f085bd0b4e1554280864f233233cc21a8e3d1a760a3a09bc5bf041e17842de85a7047604dc15282a708c2116c2d1828a854f16fc10782a7059e2ab48cc84e7051d0b3e2f085bd0a0216fc55185a702123eac3278cf2854f17847e242a59f1e16fc2d3828d14950a3e03d82a510550a3619984d88517169c2f085bd0b7e05a421c835882d324dc8cc4137841e08ec0558137026610e407c8936826f02ac22f84351a7601ec4158ae301c22b8203ac1c50b7e01d4088c14b02360e1453f842d102101d603a845921f101d60e28f3d05023e3c2df85a7002620ac03a8337047607d416386770c8204441468ed307f203841538da8822306d40b44075802616fc0e2828110563cf42d38137051e00bc21b837f1b66117415582c30cee1904167807514920444183828a859f16fc415807b0bc20a3415281af20060544071849108490a96454839f18050a3e2d385bf105604dc183838514fe2c6405e845d063234ec17f41379e7a04dc03a841b1da60a361ec8ad68517036c17f92931632097454e41378026018434186770c82106c53f831902ce04dc46c820d11050a060e2828104d601ea107c20f02350a0603d8ad11da6052c626839f189d07160e285110bc216f41ff8549164109e607c90d8838b071428888c2838b071413c850b0bc216f42aa85bf028e4a0c1108e07083a0a04106887e85032b4403d42798a1617842de8555061e0ef442a41c59f76153c42e8fbb0a9e09e42df8f8f061e09fc0e28b2084ff458424741c58bc2491c75a9185038909e62f085a71a9101de03b80ad127d09ce2df870a84d72b3c1cf839519e1058e219843119e6058a132cea30e61097e341889484ab0a64453424b8abe15f211dc72f045e08ac61e4239851a426a107c42d080d076e40a88510376216a04cce03112901860308ec51129018644d8021200e008444788970a9e01ec27781db0bfe01844498099112211941074099893e0264810420f83ea076c40d889100261bfc34942098212111a0edc84f004217642d38d49111d0086010889683af211c2db41cf8b5e073a010c89d0026075c0ed8ec5112a21ec15685af0042224461c91192036206c0fa8d1f12390086010902083b7075c43d8013113a23140fa927712be13bc4af85410a6a01ec604889883af223c44e801303ae206c42781091136291450d84ef112a431488c8117204222420ebc147109d073e3398709223e0bec2db407b802601ec45c88b70e6e22cc455885319b222340a3881f116e13bc0eb88ad223203540e788b083af43140a38105093e1bca0e7cedf115d073633987090a4e0b0203dc07b0026169c45b88b310a643f418681ad111a07340fa88ab09ee347c63d849f1162207c45782811159073645b85ff1165048e2f590f880f7048c459903d116a0b2403d81b88247214c43e80130b4e22dc2ec8c5b111a048c45588b31e2a13dc0a38495088e12d440f88af0d7e22b2091c8b718b6223445984ef0bb2004c39b8311103e22ac0918061115a035445741c9861a111a0dcc1b9108907162bb88fe8373008c2d4883d1062042427b4023838a20fc0118843230620ec23290070a9207244098849106214dc4208013233606e406a883502da20da0e4c83d028e20c2011c023038b3ab441e41c183ea040c0ded28d1189058e0b188c4804720f44258ccd107e210c00991191026347c0a382ef054604c4682400d804600320dcc5471f4906b62ee8cf682b74a1c0ad4011803600420d3c4a306b5010e1cf8042820b3fa408241a5923211e20cecfb117c506662d18ad482ab11e40aa41958f3a18da0c9d28305ed06460ba8190831b0434215915f0ef9062625b90f880432ccc0104183960e2bec88c893c83032ff4465417b855616920b9d28318fe1a020b6c5d918c105ae18785dd038a0d140d5857881470eec0514161a52203b20afc5d31f4615cc25e819082bb139c940415b818a)))) (q (q (ReplayFast.packedGroup 6 0x107417388e2803304dc08480190296029c06d40198032031a006c137001a17744998644801b04dc1238109085a003424f8087161e44cc452400d826e091c0848301026e05a453080b5204a10740a58263004a08c42a880a705da042425080b1028200342d080a5186e138403e8618801b05a40a281370212409425080b11dae10b42d580ed0bb603e40419133001905a609b842d0c8a170c2254155928e09a20a5ce490006029c1724137814e04dc001900e826f23b405380df0212177422387e5014e042447680db01bd04be4528c05060104867148270816b451c0978f350e0602d40538e390b863d9c09b8f35228e04bc6ba8bea816b000c05a8e39014e0bac1a440b59e6a04bc8a38d75014e134421690251d5a16ac05a8003053e048474f8552816b451c79a8f41025e09640268e390b86029c7568f6702960c8c09b8ea5016904de06f88ec825f3ab45ff412187620eba088c0310165031e0149287026d02ce27e80b2816b080c0f380b3848a04ca053c037022213a201bc0a7006e05c487b403782d242ac053803709e210b478d81710222042417780c7016a113c79c85c3024233cc059893e824307440aa8c58818f16ac2508a4320b23eaa05ac0a702d242ac719832c814f10b40908056806f05a485580a71d5a00dc2808bfe814f05a485584f109e605c416d812f018e126424f80a719321d72053c019014e02d4309841f0bd1031e216844f021205a485584f309e205c464c817d0eba031c2f3417d82d20b6c09790ab09e613c40b8810919321d747cf811682e305a40888109085a38e48a386811e6a3d042e185bd21560ce4265825702e20e0c28e80e882e3042478d821f01d105a62d082b902e243140b4416fa2f60f24201816e82e3451c15c82b7056a0444084842d0b563ab479a81c304ad05be15b82b900660e040d18463161104de1018fa6822304dc08882b902d33cd40a6c42d1fdd04de7568f35009a2ffa099c2670acd048e15c82b5024e25d46d3411182223cd2073c4fb09de13f40848117009a012408a89990396155c073411780663b4408b4111a1560444277842d0b56070c3408bfe822342ac27784fd15ba042409782e12486087a07cc109085a16ac8dc8f2f048e03c4061860f1331039e1778f8d0462333c41c4057804e4a1c05980571f822a947d840578fca009e02b80270bfe13ac2ee893f015a3ad44c88a891f4616a419f80e70b960d14146817d02e205fc62c8c6481cf015c2ee80270bfe13ac49f917d17b203648c18e390bfe177449f8eb505262644544921115a625ba02bc0270bfe13ac8c182ef10be0424283821700ad02a651f8a00804f009c28084ef09da16848c180a90bba3e8c5178459075d02a6277885f09e607f41778ca2804f009c00e81fd009a3cd405485dd1d6a460c0fa85a91f8243240cc85a510c20aac42392110b761c1c33882c1002502a60268f3503fa00742d481f523063f04073884705de03e490880a881f326845f690c90bad039e151804d13ee039a079c5c30b8a0a12073c2ef1a0a340c629844111a502a62dd87070ce20aac16080f2804f16a48c180e722f2009c7e08f8705ae0b4438d4027a306039c1bc835f086e0534018905501f2116c82a85a9151a0de41af8da9021210dc0a69179056a460c25384bd024e2a9c1778f350152170c58b81cb004e0eac205861f169e20bc95485ad0dd2209a054c5d31e2a40641d5861f0152449207cceb5203207fc06cc9911f4617742d4830d11c209b41a280d919f9039e2d48a8d119e00cc2d281e113420b8422a8fa2809f130c857907b06fa0ad402791db05b63504906821b04323d640b782ef04a2260469d404f856a130426190af01ce268415a90af20f617745a9909d009e23fc87340e7856a0b541be8bdd0ba617045f6851d075d013e857837d009e0f840c8404f816e013c6c540e596a22c8c0a38a1881b70bac1a1408f9f463ad42bb85ea811b0be476e408b83c214fa03bc0ad1c55000e00181b880b33cd4002c111041d000e0098003038a17842de8549000a1784460820910b9001600285e10b7a01642a4854d0b7e233444388291f4a19dc367807708560b2c46b4077916627e41cf844480b33b142df8f8f0bc216f40028059023615242a685a700ee0cdc0c38acd08723b9c7f2823a80ef046c459807701163afc773827915c61474072823a8117046c459845b11be10e40998477063e319c26484cd18d101de08d88b30a36116413c813308ee237c6338465119901662f085bf0ca23cd2002c5e10b7a1524045400380b217847a180031d5a2302001c5bf00063b8406d8005038a046c04680590bc23d0c2d39207011e080411d8e3d17ca04cc016801b01ce46d403b80f903b2048c11e913b0ded048e1148c1e811f3e3c2df80db000a123c2f08109068a0a7c14e812280ef308462282f300c1000e06d85bf1f1e001424781c5023602342f080591e860e1c42e80030212046c2f085bd0b7e04dc1d4845f08c210d403b808f053a221425c90fd07aa129209bc11b026e0eac2d385e11e86012c1018d5d086a079c7488e271996138c25283d30ad6239a09bc1090bc216fc04783ab06f6491c47040f9845230fa06dc1c500b2023408d838701b6000e710800281b73e3c2d380d9051a43e2047c23b1a6209a203ad2171a62159a002c1c50236) (q (ReplayFast.packedGroup 6 0xa242bd85d70216320464b8c8712fe089c636813f08b2327a027c00700420c9c06f81d70b5a1d4402780ed03c642e48d98dc91816098405d80bf024a1b84085cd7306ba14c2076c00700420c9c06f81d70b5a1d444af806300d601a407685c10216055c00883811ae634043668bdf0a3e012c59488f88023055c0088af08217001c01083270b66019c03480fb85de3232076c00703ae16b43a8806700d601940348375017a2dbc5fc8c931d2236a41e640bd800e257c0eb85ad0ea20dd4035806902ae24c407e920d005e10e46b9837d172a358c680404f9d8a001c010832701be075c2d6875112be16ec2d985c30b8e47446e4804f02ae24c44ab920d151a12841be84ed15f1013e2e3800700420c9c06f81d70b5a1d44031806700d601940348bf91926012c1e9816f079500860038021009e1cc43bb80070042013c39885b70a8214d43a88fc11075013e00380bd0b5a1d440278d4510ed013e00385ad0ea216bc05e804f1d6a15cc3d9404f81da001c2d68751004202f442385bb01f6042c00385b300c617747d18ec502be029c027410b817a1f1407dc0070b5a35143a840ed80ce01a484a86890dba36540fa80fb0b1a03b405e806700d61fe47d184a708f903ee00385ad0ea216cc7e090f681db0f8405e40e5a12a1e8a06dc7a9212a1f02069c6d90d0a019c03580d301ca425406d40e58db21a143dd909501a5036e78387be81a7019c03580da80431c1c34280bd004203940698b0b01f206b4277868500ce01a4076879705661e6a07cc6d901f21fec24a87e681f3019c0358f0700b21fc2069c5dd061a018c40487a9212a1f0416282470c8a4a4c0bc80d281db1a1484a86710f5a438488f40e78f7204143dd40e58f261e443c084ef0a0e1c1c33881f5223e1dfa06dc7a31e0e1e92010c0210179031e43b90950f8900860098707018e1a1484a80070b6600842d48063060e0ad47e8911b02ea177475a8fa322a631e4276879313020572063c6850f5242543e08175101102f63c280c70e0e1a1405e80fb18b61f4a063c007017a211c2dd8ec5014e1f3c23387cc817b1e7c3c287af000e037c03187d1039e1a1c07d8cd90f95001e39280bd0296004c06380070e7e1d14033806b00ca03b2003c0070e3d031e29b80bc81871ee40ad87e2817b1e5440780bd018618ec6fc80c70f921cd43f540c3817a036c3ea80070ece3c241668806817b001c3b380db0faa019c03287fd017a3c2440381670206030c60c87f48187001c3b3806700ca039c05ec06700d618ec6c88f0701f21e52003c0070f2a1eac06187fd02161b7c34580bd212a1f2205ec007017a1ed43ca8c5b01c9042e033806b1e0e03e602c87f48187001c05e87b501861fb43e440c381b6001c3ea87ab0f2a019c034909501863654342810303ea1a6449287ea817b001c3d580070f2a001c4078007017a1f24012880a817b001c06d87d502161faa003c0db022e045405e80f9024e01a4033861b0a6e323c84d80070aba0a840988c8a800f01a4033861b0126027c04d809d000e35cc6488a4f1cb1049e2ec86170ac2426a08ac0f922ca02f42d390f9090606bc2408f530e961694277879081f302f407c85d90b4e019c0358069213604546498c9d1a7e185c1278d85190e078c0bf82a1190231f464b822706521dc208ac0bd01f217642d3817702f2173207cc5d90b4e01ac032806918261b8430b90f9213612046c28764817b43e408a80f9024e02f40d781ab03621b844aa877a824f045408b80f900ce01940348c7502564854017812717f2032484d412b8b4e01ac032806918261b846d38f53090200b42d285d90e9e13bc3a6411787b61cea08ac3110b4e04aa07cc3110b4e176480081150bb2019c03580f90f821fe43d490950d123b5c36e8f070fdd03e608a85d901f201f404485a7250605fc08b813304c217fa099d283022e13bc2d380631d4a04cc2b38fdd22ca15dc52a9290822f1764033806b00d2459c3a78c92822b03e404483110f321f9a07dc7b7212a1e7a07cc5d902f20c442d385cc81db3c1c36b8f1081cf3c443d540db80061d5a063d0950f55030e79890948167148486440b196ca2d7c2c18b68810f097c0094059816a029c08485ab204a04dc006816100b21284499808701663b840588c77011209748219255092604ca058c0b30212016481284a1026e24cc05885ab014e00340b0842d022a044c06181170c1e09144cc40b38212016481284a1026e24cc05885ab014e00340b0842d18c63c640638113022e183c62080b2818f128481280da810f042402c9025094204dc49980b10b56029c0068161085a021c0638c631e320444019811301b7246c58b921a818f04dc02c89330b56029c0068161204a04242169193022a044c0618121022d021e02c85ab085a0b7c0a38f231d25016609b805915ba021c05380b5029616ac00681610212031c7d585730a7600cc07e8f1901b63bbc75684e081b749542b9924b251e156a02cc0a7016a0162063c0a7016a016414b8087003216ac0538137001a05840a590250ae649546398add09ea14ec11b825d006603f46cb82ed03962d3c030881d0bf22062043c019001a052c09b9025016a029c21685ab003a006c15f85a515ba021c0738e9a810f02d40a58137014e003400e801b057e16ac00c842d0b4a13bc45980fb204a) (ReplayFast.packedGroup 6 0xc342ff84eb0a0e167c0f78269053a24fa034c0130bba017c1868afd107601a40fa8bff088e347c57b836d222501a60098e030cf23ad43888b010ae619a457f405f8016004c46b805f14f2053c186849d0bc617fc0fa80691326247c55e854300c901a670186790e66269a02fcb4303362c2a005cec51cfa002c0348b0100be39f4005830d0bba272c49f88d700ae2a7a04dcfa3053e17aa02fce7d061a17747d185d3130210243b9805f16a605ac47f81af23922ffa02fcfa30bba174c2048e7d013a002c02f409580b601a4581809b0129027615a898081372d1c04d8b448017002c53e409b835a1ffc58d8eb5011e3d4420c808101920f6204ac0691606016c009809501362d140fd81fd013a2b6c58d409d95da26fc5a2809b05322c9c58d87ff19b2051c0948ac9129e33d45a0409b8bfe2d1204ac069168d016e034805b142101ae2d6814f00ae2a4a02dc06b012a0bc400989fb13e6282c599806712d63f0450685ad0cd217cc3838711141e19c435085ff1a2607d40cb9277037e0b1c1418039019a0c946ea805a812b01a400989fb10ba02542ff8a0e812b28440fa89ed1f82380c4b5889f141901ae009806900d627ea049cb330b6d01ae0358a0a8123380c93b8a6e80d72844049806b0122347c4fe409392be150c29a8d45137902464f0890524ee077c08681f5020606f4502406b8b5201ac50889ed1322015c0a781d70e0e19c470181f5118a17fc283835d07ad01ae18e894080d322bc8c188d680cf45d44f94065821a446416381b31bed018e5f983c480a3165478e404f85221584926404993ba49dc4e94021931e14d44c6401782a6054400d812e80170c3c2ee82c5048e17544ae807d060206bc2ba400991da231c00488dd0026002c0308017105e218447485a909de03548629235020a234a00bc861028e23a2005c8e90eb233644304009886a12f44638f2b11d9001e08180948003005c392800700121c1c00581d70b5a1d4400080a717ee001c0048707108e013c2dd4017802e000400380090e0e075c2d6875109ea3ed400380090e0e002c0eb85ad0ea2008442385bb000200dc5fb87d908ce1f72010c001000e002438381d70b5a1d442b98e43000e002438388470b76075c2d6871d0ea1005e00380090e0e075c2d68751000215cc5fb8aa90f1e1e1c69c876a801700243838001000e005c2d785b70a6614d43a884f50a06001c00b80090e0e16bc2db85350ea2002c00082630f21005e3b6800700121c1c33487510016000413190ed0f01002e0048707000e002c3d685af0e621dba005c0090e0e19f400080070042002c2d791e10b6e081c29986370a6a1d42005c00100ce01a43cb8d9503ea17fc3d84009813a1dfc342909500121e0c004800b0d0a000400b81f50bfe036a00bc685212a10fc33882c70206039c06d400980161b64338809d001207d416382c10206165479c806700d6005a004cbff001619c400481f5058e040c1608595013a3ce43c686d900ce01ac23d402f87720ff42b240098016127c0008671001217fc877802f077e1b64049402f893e19c487786d915b2012479c8092802f11ec3c6400980c619c4005809f000216ac0048031005e312a004c671001602740518009251a1e42004c0630002027c00b824d00660ab4004809b00ce01ac081811301e203bc1638065227a02443e38051192d02462d580010ac6365a032c0630002093401980f100420c9c00385b300ce01943708bfb0ac644dc1764017855a164c00b800100c617fc3d88091006603c41824017855a164c24f8063251a005c3d88091800e211c0008063005a101427e81f31886081c3a8856f0121028e04e800b0ce20b0c081928d10b9027e2d182ab0586040c74d409d80b2002a049c06700d611ec3fc40118bfe07d416082ab1e19002e342800100c6002c00887df01ca1eec66c87ee8023002c36c806700d63c1c00880930ff2000439a868501b5024e03580670db23c1c342863d000201943f087a1212a3c443dc87390ec1004603580670db23c1c00586850002018c2d484ef0126051c8628010812700043d087e1212a030a008ccd90146034a005c78b0f121dfc03580670db23c1c3c686850c7a000403290951e221e0c59b875a800300043838685018e20242d480010e0e18f40108793061203e474188031e121d8c0a387e68003001c010832701be257c0eb85bb0b5a1d44762800b00020ad4008404f9002119c3f74011800e004402b874c80233e145629102801716cc7a083728003001c010832701be075c2d687510b66019c034804f000207cc049800b013a03ec0038021064e037c05e85c100210276003895f00d601a46b98db71a01002e0038021064e037c0eb85ad059201ac034800b02ae02f42e080111ae631c44bf8cd28017001c010832701be0b24005809d00ce01ac032806917f2324c6418d73027208546478c91192a143c32e4093800e008419380df03ae16b43a8806700d601a405d80bf0af6086c092810b192500060038021064e037c85c8001012602ec092409382ae42e433182e0800342e4027800700420c9c06f81d70b5a1d44164809304a612b40008d73019214c2000c00b00020274033806b0dc23204643825d042a325c32a822703f1024e0038021064e037c0eb85ad0ea20b24049809f01360274033806b017e))) (q (q (ReplayFast.packedGroup 6 0x161c691401b9c26456200ac007006602fc2bb8015003600bc2d491f91e5a018c5978e250bfd00be00380330aee005442e801b817e090480e8568802b001c0198577017e02ec0568ec5002e289421284a3002a171400d80892196035200dc4a30816001c0198ec50a5a006c27791f91e5a141c0f1861f0dda2ab406b401b9d8a284c76280071536005c5f086e913b227bc4fa8a07222624a44f14015800e0464019400780be001c62d885d00be2fc411f82b5002e16cc00a88c500d63e1c4d0401589de0c2c15a91952532128c68d802f018201fc12491bc800f017c00384ef0a0e023c02f8007028e088c94384ef00ca1c1c33881f516560efc00a82ab119e0b0400d4015811e001c03287071d8a16cc0fa805f09de051c59583bf010e19c404c846707664a1c2d4870f0dd61b6436585a508523aec00a8e030036015c348855903c6495200ac443088a011c0a38159139e27b41608107003211ec02b82b1095604ec4f3863506c20052043c4ef00ca1c1c33889eb13aa43847014007811e005c03287110d421c1c00388a1140e2b04028c67114ba380c4958682800f004c04780650e0e1a143388ec500a207d40548a13112a001c04340a9802e3b14047805103ea128c889810310ba0c440448c7705bd014603287070ce2026403287070ce2380c42389ef05820c440448050811f3b1402f80650e0e19c45ff81f5019207d403287070ce2025494384ef0b52005c03281f50b661c3432f884703fa07ec047897914720a6411a820701521f5c21e87230b9e0ae418d40a9832a3aec04fc0570ab1023e03287070ce20b0415586908033133c00c8ece80f311a4955405f90be005c2d9805f012e027c380405f812e01943838671028e017c462407380ca1c1c33888c503ea0252037c1f50582380c16382ab020603ac62c80791571017e0fa88771c062aea027d2871c060b1c160871705560272025c0a3133e49dc4888a77130a04342d68264806f29045138c29146100ce00b80de80572754013d27713bd006620686bc802f3b140138019002e2c2c2d9802b05d6195a015c017053e0a742ee85d30baa033400c8033004e491c2f58149097e01bc015806d00e61d043e1848f153e067c12d906d07b217a2019c0270b662932013c017061a00642ee8027056a454c04f8cfa804f177400c8017004e23140fd80330e9e491c3f280d88067009c75a89910032005c58583e10bba4a1c2bb8037248e2852013c5dd07c2006468f8957002e07242d980570236009c62c92871a8a156409640278bba491c00c8057002e16a4013842101b1009e0f790b90331005e00b885e804744645364017802e00646a285b3250e13bc76280270e51005e00c8d45250e005c68f85a907c216cc2ee8023060e3e8c2e981a5213a0c042d1804f011e3c042ff8e270ab210641ec4023803217fc6a280230b5e16b44f240238bba175400c802307c216a42778d45138635742148b2b076616cc2538033027a002a019cd8f08e9008e00b8019250e02a40118821009a4082011c01909de005c68f805f015235142ee822504460f844ab92871d8a10e4019804b0b660bac00792110046305441540a9803213bc2d48f030b49005e1f08019118a005c5968da9015103560c58fd3031d034e47080cd8baa10242e940c994ae380c55c4019812e006442e40c786fa0eaa00bc5b30ed2005c0ba82ea8187380c80d8a70817b295c80d8a84812b02544e940b7a23e380c53540998132004a052ca330ba9024e0498976813f027c27682b5180e16a48628690813b13bc04e40a395be037c2ff81f514e6266c2a192771475024e49a8a1c8037274c00d8d19010a2cbc2518d1f1666013420580d70b8a258c4e8809305321c342fa81648127019404980a3166616dc2d789cc812701944ee85af0125028e03285b3003a34642518b3303ea01342dd85b724ee11447628a5b05522a2a04fc1fb0485027618485a9048e181c0528cd9060632c204ace0313d101ae2b984ed056a1b6c78d406580ca409442385bb00ca01ac02b8ead014e10ea035c06500d3029c42e40659d8a211c2dd8f8500ae26da00bc5dd060e3e8c6c583e1016e272c2618151225a005a02fc5a90c7d0006000866680b700046e0401580020052005c01300b6025402f8ec500162bcc46281f5166649dc02b8a8080170194184800b028e01a47e085e719b2037c7a48f8d01d101a600981471d8a1f6c57e8939223205cc57b40659d8a002c0098069028e019457e89392232016457b40698026002c7628af3118a07d403481d70e0e19c47018ab480d316bc035854b0962028a032c0650b86028c2ff81f51666027493b809e80cb01942d7809e80cb01a42d485b70e0e19c456585cb0bce028c27785ff03ea07ec03282c118fe05ea051c05701bd02762db87070ce217fc94381f500ca0b1c081819280d314cc4af85430a6a25844de40658b6e1c1c3388e03123e019455e405f80b60254762800b00262b9c58a805f16760164592911308ce4464081894b1e8e06d44908a9118b62d0a02fc059158e2cec59284672232252c58a88470629002e46b805f0016004c0348895013a446402c8abc813b247c0a38ab480d3004c02f800b061a01a404e81f50bba380c33c87110146269c4dc84471a3e26b488c88f681471cc4876809f9f8201aa04ec5dd0b52) (ReplayFast.packedGroup 6 0xdc5148048806f012401b83a9230100de0248037075d012e4cb8200806f169c2d480370aa61fa402480230b3217242e082eb05de012c16a83450a6203840d485788097166c6a04049a4de01ec019802e808b16a42d39076806f2e9c01185a90b4e2e5c01e8037175a156c2a983a9070e142c5d48045001e4b54023c5fb0d5a41f2022c023172e033c1c48baf07e6335a01bc0230b0a2e5a019c3a7073e2eea017cbb907422f32015c03d00762dda012c5a90b32169c299852f20ed008e0118727004e0a7404d4023804e17242f38e2f004617042ea91d1110a031c01240278b4e16a42d58007142d00962d385a90ab641dc01240238b52169c2a985c1248e009c011802b0e4e1704069402b8b52169c50b40278b52169c4e4802585de2eb2011c5ab000d00862e18e38803749dc0e081de802b0164003c097002a3b1400d80070b6600cc03287070ce2004c08682c700ae2b0a00ac01b0066019438886a11d8a005c45080071196189c4da4007800e006c43b8949003600cc00a80170b66008415a89a11f1a3d2449d85c5052631e2010c0071d8a006c0198057224e16cc03287070ce2438c51a8ac31c05006e00a80071d8a005c00d8021119622844d88945166214f42d685f08043006c00b8ec5002616cc003801500420b9c011891512b224bc47d85f70142248c483822103d63c32011d119021a2a644e0902316910086009801b000e3b140108023112a4464491402380ca1c44350870f0dd61c1c36c86cb0ce21c1400d80171d8a004c00380151c061a0c8e781f5021e041c4ac8951125e23ec5ff85ad08ce07dc0658e051a260e4c0cb8317129610ac82d80190b2e12a41a8805a8043316c42e401b80363b142d984ef002a027c281401b8b663b1400b8015000e006c17385ff0a0a003c0fa8025004600842d982e7001e012c0494023912a1be480d8023121d008600b8ec5000e005400d80250bfe07d42d980131c06406c157867121ba1a6447e80210c4e2a0a012c5ff03ea2a2c4d985b70e0e19c404c8467014600ac0128a5f12f628842fb8a2c804b49dc027401b8036001c00b92870576027476280150b6613bc03a8024803713bc2818533006e005434b85b31d8a005c27780070a0e07d4173800f008a0a8c017804b0036009c52386bb1a090116277850723f24a1c2d480071d8a336404e80c5061212942e685cf0602439c9094037800e005c12380150d2e16cc76284ef004b141c0fa85030a66009415182e70b76003c3838671005e49dc1638027021a46b4478402f93b627341068962804b13bc28381f50a66004c00dca8b0b6e1c1c3389277058e009c0868900802b001c76285b3012e13b400a801b00260094283850303ea14cc93b8a5b110244fa012c025012e005400b800700262f5c27685a9005e34fc03287070ce216cc2ff81f522962682017c5730fe6175c2e2815d03b9009604b8015000e15cc00984ed1e5a31cc2d481b7218a14ec012806512e61a442ff8707078641ac1c08437024619c40374025802a15cc29d809709da431400d80131d8a16a4102890b0a660aac87085b3058249dc33c8a5b2075006e2b98aa8802b21dc7628007012e00cc02b81831d8a01e400b803300ca1c3c375895f000e20b40c0911921f62282003c0071d8a005400d830b0066005c42e82a30b524a1c75d8377052a009459b8fe3005e05140a08037184a389468b40378946069c68c8085165e28dc1dc819d21bd00be0198b3710ba0c2c01780f31a3100be42e803309de0792012c007002a006c42e88c503ea00cc75d85330091006e185803302b2005c2d98025048e098c00d851304de07c42a989c505ce33fc60b860d001d006e185806d00fa020c3cc8145028203d200ac0470622001c00d805f006e00bc00a403780661cf454d4015800e00cc00a805f092e2344022801b0b721c1c338803700a2175c2bb80bd03ea09bc03e848880a315842eb40378066125c468801709162bd40a1859f0baa15942b58575046e00dc06180512211017e25e801480a307d4081832a808f006c42e4045800e00541c9803280370054003803309de006c02283bf165617fa022c015000e00cc277801b118a2cac1e085a9008a47946ae4045955a07fc15f85a508fe121407985d4803700cc2778147218a23140fd84bd0e4500562d98ec5002e001c01980150036025c0a388c502220b9c10e81f5001e06540228047166616ea023c7050cf6011c5158093143e29642d88978808f1c1c33880b6808b26cc54585b70e0e19c404c84671566380c528402f9d8a001c00b85b300661bd457c8c230b5e306c4d785b70e0e1c4433886a1005e119c5608051162100be009892d1639006e42e8ec5000e00cc277801b005e14cc02385b721c20112023c0331d8a16cc2d78a8b14b62d2c82a40458e0e19c404c8467005500be0038ebb0065006e5998007006616ec017801b1d7500be3838671000e00cc2778ec521c2026200dc5bb0e221a84382867b002e001c00d80a3005627ac4ef89d50b5e077c61491e10416011413e401b8b761c1c3388007006613bc00d850703ea02444eb401b8e1e1bac38386d90d9619c4003803309de10ac39085ff03ea2cac04a83b30ae23c1c2538135000e00cc00a85ff1eda47e425185a909de2cac5f981031d8a005c2d982e70546006c23087151a0a)) (q (ReplayFast.packedGroup 6 0x495340418002146201ec00111f100ee0009232807300046a440378002365a01ac0011fc500be0008614805700046ae402780021732011c0010b49007e00e801f09fd004600091a30b49002e46b88590016051c45e400d8062093451f400b9d8a009445188d5001a24340dd800b006e103c53290f9094e134c4be83ef0ddd003600688d5104a06ec005840f006e0044011856d09aa0a643738671132626ec4b58683239e040c4d68105134d008e2078465200e14cc01181bb0c4e0a6434e869f0bea1bac2c74023935a052c4b54011968a2b245088b1b004606ec7a58299137d00360068b3b0fee28245898cd9167d0036008802f0056009400585d9081e009c51e899d15ce151400688a123d204342328fa90cea19dc37286cf0dd6133c22284a70b7a10a42c891430a92116c2b7912915d100360128027001a27ca013c02f00160e1c01a850b00aa236c0158011005e00e40dd80270ce2256c88f40398f4e298c43b8a5319b2275a01ac8d9207a2d0c1318a0a804f1b9c00590f9081e3eda008c02b004e00945118a75151e261c31386990ce22a540088a90805f00ac0138025007200d40178a2314ea2a3c3138699152219c4008c01113c100be01c803500760094007802f002500ee01c8035004a00ac5768a651682189c34c8a110ce200445a24039804a009c06f8b46806b00ac0138025006a28f45768a7515ca446400788a100372ccc00d4035801600d45478a97037600de207846b076900d60128013006a003c5a24035801626fc0038541003500ce00d80068057009c012890d122600ac4a780df001e23dc017c54301ed00ae4a685d9129633dc48240278002009c15a802b1682426c87c8033141100ae013802b005e06ec01a8b4718b6284201ac0010016103c15a8025213643e425384d30dde1a84197806700673fdc95180e902da14940ae402f929a316c482402b804a2bac62d89f2804f001c053800b00ca1c3c375802513e6282459e8904804b000c00b80088047040c0868105164d003e00785330592037c10289c4801f003c93b81f517fe077c0819021000d003e003805913b10006000802b004616a42d380270a160094017800f17262e0c93e8deb1b9617ec019838720ea156c5d14033804616a42d58ed900ba2dd401a80391dce04745af400f8b4e00bc01280270a16000401580230b52172401982011dce265c00e81d324fa003c5c5827724be37fc6e5866b0bf60a6c1938037070e41d42ad8bc8801f008c93e85c90b5208044cb81d3003a3b9c28585c70b8216ac2c4803b001e0c9c01e805d007204745ae848d016212bc28f8b62807b17ec3018dcb0cda497c14d82751701003e01d85a7004617242d48201132e074c00e8ee70a1600dc2fd8dcb24be0bbc007403b8b52169c1c3855b11c900de2d5805d007204745b0402f804e0004015802f0b52169c119822b17162e3c2ad850b170e2cd42fd86ad0c660df45c4402f804a008c2d48001004e00ac2d38b9f17262e0c5cb822d1746156c5cd850b0046169c1be8b9d0c661ad46d782eb05923f62012c02b00460094713802f173e2d5c01b8b9a805f00bc0128e27000200ac1158b8b16aa2e1c01bc39b1c4100be0128e270056171c1ef85a9135500960138001004600cc0178025174500be011803316ea00045c181d5007600ac93e8b9f0b4e00bc013850b0b52156c1c38ed90bf6372c10892630a3e3d7c5ce4033804e169c000802f0066142c01580230b5249f401b8b8b0b12160c5c78b910ab6147c1c38b891db217ec3568633170d00de01385a7000200bc019803b0a1600ac2d492611b9617ec96a838720ea156c5e480b9177500ce285800100562dcc5bd84af0b12160c5bc8b7d0a3e2dfa017c02f045e08ac5b9402f80462dd41148b82804f00ac01185a90b4e154c4e48ba30b0e2f22000c0230b5217242d380010aa627247c68ba3004e2df4134822f12d9009e01185a90b92078402540018002009c01b802b0a4614a45e4858317a100060138037005600045df8bc30a42160c5e24001806e00ac00085211f3a00ca000c0270a1600ac2d485990b4e14ac2ad8387000201045de803d0c661abc35b86090c0a3b740178b5b01162dfa020c583004d0006011927d0b4e2f2c5db827b00022eac17582d5176206845b64027806e142c01580230b922e8c5cf85230a4203445ce8ba507220104013826924422e5c16a8b9916d60a1c0d080011735010601185a91ce2022c5cd8035011a2d5a01bc023006e00ac5cf83a500f614cc2bf8ba50a520eb201bc533005616042c48bcb0a522efc1cb8033875a01ea015c037005614cc1d7837d006500de022802a80674974015402f845e47da015c02f0a1600dc0198041070e010c5bc802b16ee011c011919716e9010e0178033008249ac1c3850b00462f345d08bc1007608bc0678bb900ba0d342fd86ad1b960dc41f98bcf0a422e340ea8fec808300cc2d485a70082156c5e6404180f60e7c1ca8bb4806700bc01985a90b4e49ca019cbcd06fa00cc03d402f8b82175401b8023005649d45dd8ba316fa033c117802f1aa213741c3805d0bfa1824326804116b2187c5e3834f06c6171c2e485c1179a1104029848c805f008c93a8ba3006e2df411780cf17662eec0158b71005e180c3368e1e805f0174021802e806f00dc2d485a71392) (ReplayFast.packedGroup 6 0x17c7628001000e020c045805900f2474400480a1011e000c04880630009000e000800300b201e40174009800206e4041808b00b201e401280b100d5001e000802500b1000e000805900f22172000c001006200240158059010601cc04b80b5013e0064024809b062200cc02d802d00161aa455b84ef1181000602c8007000208046d48065005201ba000cec5000606e4004800100b2026c4608065083a22fc362868e800f0024006809b000e0134460400780120034188809b000206e47628083083a0074378803504d201f432d8006801b06e402c809910ba0194041808700d62fbc0144009806e0234042800d002e006c00180310112489c0418291203201c42538ec500fe000402c80090126008c52a80270076004402e808107b2004c0108061075202540c68271104e07d4321800e801b00dc0448031000201640418015001a019400180130012008c0088f3d1d4a0084030818d10590036001801f010a003400a80310112006c91380390002024c025802388aa413a00fc0310112005400d9227094e3b1404180030012024c009803900a6015c2b5805d079e07d41d9807500460aac00f40399d8a01fc0158001059201cc1008857014e30c460e8c2d185e30d41a38c2a803f0b0433780211b223b3a00dc0010572011417040158002168417080891d8a020c22c8015010e13bc49f807700a100560008ec5010a013400a801f001a22ec00d4015809a00c404980010b420b8404484590012000c04180a5010a3b142bb802700ba005402a8413075500c6000805901060ad42ea80a3014a023404282e10b3e010400b912f17e24392015c0310056013442e4031800600ac026811b005f026c460402b800643c408d8ec5010600a40288095083a01ac01c80a8805301ec02c400180b202142908083052624fc05981ed03d200b4014838901123b14001801d001200bc2f58e6500b60004026802b00fe024c02b80a710ae30746178c3505e627ba015c059010a02cc0148089052617ac004801d005a00bc02d80031cca010c02880e101ba061200ec083248d006676280a1016a027c0c24015823601cc0dc80a9002a080442b8c5118aa01940338c56802b046c42b823a801b0274544400b81fe0032000c05900da15540168029003a23d42838ec5005601b40578031070a01440418015005a00740f180290156107401e80190002002c91888c8800302bc018806d070a0144015803d00324a0c00e803f0112013c000403d8b9601a2015c059015e00c4036838500a202ac0168031003a00a4036805f0aaa23d401e802b00b6000c08e80831d8a02dc05680e301ba10740c28093008e048428381e31cc224fa037c073015201ae035806700de343a036c05f043200740188029119e00b448b82e100461154044406b9a1601ac686406380c601b465b40b781c20164028803100f741b4042403580f600d4569407b8d1e01ac66140258a3e0212002c0051971006e012807a800f006c00340b58472001a02bc02500ad015601280548163009412a40a9804a04c2053c02503b5028e08f800681430094239409f804a39e204ec0251965026e63a8006813300946624097804a38ba04ac0250ca5024e012831281230094555408f804a3b32046d185000d022e6d08006811343e400340879f8a001a042d09b000d020e2ec800680ff00940e540798a92001a039c025054501962a7800680bf0094172803680b3401c003404da306001a010c021104500de724800680430084466403580e6330a010c1b9000e460c012800700be228414c85d90312232c0dd862700ca1a7434f85f50dd6162c78b84d28033455c20e40159d8a00d420e400f8dfa380c087866f0cee364436786eb0032416a006c0fd004500160358cb48007000c0068003000a408403c40059c72003c01084a1002a141c2768004802b005402680ef029900560078003065a141c281805900fe1564010842d158a00dc00a407f801e0cb42e585070dda01a615d81e305f9003e05a8ead001e000e001900f004301a403f8747004215240538ead204a451c226841d00a22bbc500402180fe00842de407f814e3ab4007407b83962aac109884480f30164007407588a60142039c38f00f501be1c6807a80db0e4403d406b872a01ea033c39f00f50196207807a80c70e8c03d405f8a8a01ea02ec4710949016e2388da680170efc005404f88fe002a019c497001500ae21a800a803701c402740178522092a00ac02b057d002625e800a800f001c004400f800e280a006c8e9000f016c00a801b001e150c00b800710ba17fc75681f500ba00cc0e6869b13e2277448180730c4e10bc00689ff0dda306202ec0071d5a274a00dc00700b2001c7568a00801f001c0078ead1355003e003800f00363ab459988c503ea222489f400f801e11ac03d80071d5a02d44b4405ba28e001a00dc00700b2258a007c0071d5a001c4bc8bff03ea211400780650e0e19c4163810313521dd483c816312d1003e00b805b001e1de400d8ca7000d006e00780130036262202dc00f12ca258c00dc01b000d003e007898a80af09a4080826e80ab1fa45ed40538212009a028c4df075601ea027d187018100060009144809700040aa40498002351a023c0011991011600091a48087))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26368 : (runProg 6 (evenMask 217) (s26368,get4 s26368 0) p26368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26368 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4651 u50 50),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5264 u22 22) u38 38) u53 53),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨Z289,(R (R Z4803 u12 12) u76 76),Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5456 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2334,Z7314,Z2334,Z2334⟩,Z3579⟩,⟨⟨Z436,(R Z4922 u22 22),Z436,Z436⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5683 u53 53),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2590,Z7676,Z2590,Z2590⟩,Z3835⟩,⟨⟨Z693,(R (R (R Z5082 u50 50) u84 84) u90 90),Z693,Z693⟩,⟨(R u107 Z1805 107),Z6402,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u56 Z2885 56),(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4740 u12 12) u38 38) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z5317 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2079 u120 120),Z7055,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3415⟩,⟨⟨(R u7 Z315 7),(R (R Z4828 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),Z5509,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2393 126),Z7378,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3619⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4972,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1577 u63 63),(R (R (R Z5739 u38 38) u50 50) u53 53),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2646,(R Z7752 u28 28),Z2646,Z2646⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R (R Z5127 u38 38) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u4 Z1834 4),(R Z6518 u108 108),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2962 121),(R (R Z4271 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,(R (R Z5346 u50 50) u90 90),Z1053,Z1053⟩,⟨Z2151,Z7084,Z2151,Z2151⟩,Z3456⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4853 u12 12) u38 38) u50 50) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5545 u50 50),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7491 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3689⟩,⟨⟨Z628,Z5013,Z628,Z628⟩,⟨(R Z1654 u95 95),Z5821,(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R u56 Z2683 56),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R (R Z5172 u50 50) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1911,(R Z6638 u108 108),Z1911,Z1911⟩,(R u126 Z3200 126),(R Z4399 u50 50)⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R (R Z4782 u12 12) u22 22) u76 76),(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z1108,(R Z5380 u90 90),Z1108,Z1108⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7145 u98 98),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3517⟩,⟨⟨(R u71 Z369 71),(R (R Z4884 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5613 u53 53),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2500,(R Z7590 u28 28),Z2500,Z2500⟩,Z3750⟩,⟨⟨Z663,(R Z5052 u53 53),Z663,Z663⟩,⟨Z1714,(R Z6130 u28 28),Z1714,Z1714⟩,Z2761,(R Z4079 u38 38)⟩,⟨⟨(R u65 Z840 65),(R Z5214 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z6891 u28 28),Z1977,Z1977⟩,(R u126 Z3303 126),(R Z4523 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4679 u50 50) u53 53),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z919,(R Z5285 u22 22),Z919,Z919⟩,⟨(R u71 Z2023 71),(R Z6936 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373⟩,⟨⟨Z293,(R (R (R Z4809 u12 12) u53 53) u76 76),Z293,Z293⟩,⟨(R u71 Z1158 71),(R Z5467 u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2344 u125 125),(R Z7328 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3595⟩,⟨⟨Z457,(R Z4937 u90 90),Z457,Z457⟩,⟨(R u126 Z1535 126),(R Z5693 u50 50),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2612 u98 98) u118 118),(R Z7703 u95 95),(R (R Z2612 u98 98) u118 118),(R (R Z2612 u98 98) u118 118)⟩,Z3860⟩,⟨⟨Z701,(R Z5095 u84 84),Z701,Z701⟩,⟨Z1819,Z6422,Z1819,Z1819⟩,(R u56 Z2897 56),(R (R Z4211 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4745 u12 12) u50 50) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z5327 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2083,(R Z7064 u108 108),Z2083,Z2083⟩,Z3425⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4834 u12 12) u53 53) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5519,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2403,(R Z7413 u28 28),Z2403,Z2403⟩,Z3635⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),Z4979,(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨Z1614,(R Z5768 u50 50),Z1614,Z1614⟩,⟨Z2658,(R (R Z7799 u98 98) u108 108),Z2658,Z2658⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z736 71),(R (R Z5141 u38 38) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1850,(R Z6542 u28 28),Z1850,Z1850⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4291 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4764 u12 12) u53 53) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,(R Z5353 u90 90),Z1060,Z1060⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7097 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3471⟩,⟨⟨(R u7 Z337 7),(R (R Z4860 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z5564,Z1341,Z1341⟩,⟨Z2461,Z7515,Z2461,Z2461⟩,Z3696⟩,⟨⟨Z635,(R Z5017 u53 53),Z635,Z635⟩,⟨Z1658,(R Z5838 u50 50),Z1658,Z1658⟩,Z2694,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),(R (R Z5181 u50 50) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1921,Z6682,Z1921,Z1921⟩,(R u126 Z3206 126),Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5401 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2256,Z7164,Z2256,Z2256⟩,Z3524⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4892 u12 12) u50 50) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5627,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2507,(R Z7594 u28 28),Z2507,Z2507⟩,Z3760⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5062 u22 22) u38 38) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1738 u38 38) u50 50),Z6166,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R (R Z2769 u118 118) u125 125),Z4116⟩,⟨⟨(R u65 Z849 65),(R (R Z5224 u22 22) u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z6895,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3319,(R (R Z4540 u38 38) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4716 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u3 3),(R Z5290 u22 22),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z2052 u38 38),(R Z6961 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3382⟩,⟨⟨Z297,(R (R Z4816 u12 12) u76 76),Z297,Z297⟩,⟨(R u71 Z1171 71),(R Z5482 u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2377 126),Z7336,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3610⟩,⟨⟨(R Z462 u12 12),Z4953,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1546 126),(R (R Z5711 u38 38) u50 50),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2623,(R Z7723 u108 108),Z2623,Z2623⟩,Z3864⟩,⟨⟨Z705,(R Z5105 u84 84),Z705,Z705⟩,⟨(R u4 Z1825 4),Z6446,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2945 57),(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4751 u12 12) u22 22) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R (R Z5334 u50 50) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2117 121),Z7071,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441⟩,⟨⟨(R u71 Z324 71),(R (R Z4842 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),Z5530,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z7449 u28 28) u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3645⟩,⟨⟨(R u107 Z538 107),Z4986,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1643,(R Z5774 u50 50),Z1643,Z1643⟩,(R Z2665 u123 123),(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5151 u50 50) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z6582 u95 95),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,(R u57 Z3033 57),(R Z4347 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4771 u12 12) u22 22) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R (R Z5363 u38 38) u90 90),Z1072,Z1072⟩,⟨(R (R Z2188 u98 98) u108 108),Z7105,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3495⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R Z4864 u12 12) u53 53) u76 76),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1369,Z5570,Z1369,Z1369⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7568 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3715⟩,⟨⟨Z647,(R Z5036 u50 50),Z647,Z647⟩,⟨(R u1 Z1669 1),(R (R Z5858 u50 50) u53 53),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2713 u120 120),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R (R Z5195 u22 22) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1954,Z6710,Z1954,Z1954⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z4447 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5425 u50 50),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2295,Z7232,Z2295,Z2295⟩,Z3564⟩,⟨⟨(R u65 Z418 65),(R Z4906 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5648 u53 53),Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R Z7605 u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3784⟩,⟨⟨Z682,(R (R Z5071 u22 22) u84 84),Z682,Z682⟩,⟨(R Z1788 u3 3),Z6342,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2851 u53 53) u63 63),(R Z4139 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z5236 u22 22) u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z6899,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3328,(R Z4575 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4736 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z5308 u22 22) u53 53),Z958,Z958⟩,⟨Z2069,Z7037,Z2069,Z2069⟩,Z3388⟩,⟨⟨(R u7 Z306 7),(R (R Z4821 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 Z1200 56),(R Z5488 u50 50),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u126 Z2386 126),(R (R Z7358 u28 28) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3615⟩,⟨⟨(R Z488 u76 76),Z4966,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1556,(R (R Z5728 u38 38) u53 53),Z1556,Z1556⟩,⟨Z2640,(R (R Z7741 u28 28) u98 98),Z2640,Z2640⟩,Z3881⟩,⟨⟨(R u7 Z714 7),(R Z5113 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,(R Z6498 u95 95),Z1829,Z1829⟩,(R u121 Z2951 121),(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1044 u22 22),(R (R Z5341 u38 38) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7075,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3447⟩,⟨⟨(R u71 Z329 71),(R (R Z4847 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R (R Z5536 u38 38) u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2434 107),(R Z7479 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3661⟩,⟨⟨Z615,Z4994,Z615,Z615⟩,⟨Z1650,(R Z5784 u53 53),Z1650,Z1650⟩,(R u56 Z2673 56),(R (R (R Z4006 u12 12) u38 38) u76 76)⟩,⟨⟨Z773,(R Z5165 u84 84),Z773,Z773⟩,⟨Z1900,(R (R Z6614 u98 98) u108 108),Z1900,Z1900⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4379 u38 38)⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R (R Z4776 u12 12) u22 22) u76 76),(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z1103,(R (R Z5368 u38 38) u90 90),Z1103,Z1103⟩,⟨(R u107 Z2233 107),Z7126,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3503⟩,⟨⟨(R u71 Z362 71),(R (R Z4878 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z5602 u38 38) u50 50),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2484,(R Z7584 u108 108),Z2484,Z2484⟩,Z3735⟩,⟨⟨Z652,(R Z5042 u50 50),Z652,Z652⟩,⟨(R u65 Z1701 65),Z6094,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6887,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u127 (R u126 Z3291 126) 127),Z4475⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1137 7),(R Z5443 u38 38),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7299 u98 98),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3570⟩,⟨⟨(R u65 Z427 65),(R Z4914 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5666 u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z7623 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827⟩,⟨⟨Z687,(R (R (R Z5077 u38 38) u84 84) u90 90),Z687,Z687⟩,⟨(R u107 Z1793 107),Z6374,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u127 Z2868 127),(R (R Z4168 u50 50) u84 84)⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R (R Z5247 u22 22) u38 38),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u71 Z2010 71),Z6920,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3341,(R Z4627 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4659 u53 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5266 u22 22) u38 38),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z6928 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨Z290,(R (R Z4805 u12 12) u76 76),Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5457 u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,Z7320,Z2336,Z2336⟩,Z3589⟩,⟨⟨Z440,(R (R Z4926 u22 22) u38 38),Z440,Z440⟩,⟨(R Z1498 u125 125),Z5685,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2607 u98 98) u118 118),(R (R Z7689 u28 28) u98 98),(R (R Z2607 u98 98) u118 118),(R (R Z2607 u98 98) u118 118)⟩,Z3854⟩,⟨⟨Z696,(R (R Z5083 u84 84) u90 90),Z696,Z696⟩,⟨(R u107 Z1808 107),Z6406,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u56 Z2888 56),(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4741 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R Z5319 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2080 u120 120),(R Z7058 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3420⟩,⟨⟨(R u7 Z316 7),(R (R Z4830 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5511,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z7398,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3620⟩,⟨⟨Z493,(R Z4973 u50 50),Z493,Z493⟩,⟨(R Z1578 u63 63),(R (R Z5748 u38 38) u53 53),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2649,(R (R Z7759 u28 28) u108 108),Z2649,Z2649⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z5132 u50 50) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u4 Z1836 4),Z6526,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2963 121),(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R Z5347 u90 90),Z1054,Z1054⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7086 u95 95),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3458⟩,⟨⟨Z334,(R (R (R Z4854 u12 12) u38 38) u76 76),Z334,Z334⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5546,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7494,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3690⟩,⟨⟨Z629,Z5014,Z629,Z629⟩,⟨(R Z1655 u95 95),(R (R Z5824 u50 50) u53 53),(R Z1655 u95 95),(R Z1655 u95 95)⟩,(R u56 Z2684 56),(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R Z5173 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1914,Z6646,Z1914,Z1914⟩,(R u126 Z3202 126),(R Z4400 u50 50)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4784 u12 12) u76 76) u90 90),Z194,Z194⟩,⟨Z1113,(R (R Z5391 u50 50) u90 90),Z1113,Z1113⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7147 u98 98),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3519⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4885 u12 12) u53 53) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨(R Z2502 u108 108),(R Z7591 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3754⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5057 u22 22) u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1734 u38 38),Z6142,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2764,(R Z4107 u53 53)⟩,⟨⟨(R u65 Z843 65),(R (R Z5216 u22 22) u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z6892 u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3306 126),(R (R Z4531 u38 38) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4687 u50 50),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,(R (R Z5286 u22 22) u50 50),Z922,Z922⟩,⟨Z2030,(R Z6938 u98 98),Z2030,Z2030⟩,Z3375⟩,⟨⟨Z294,(R (R Z4813 u12 12) u76 76),Z294,Z294⟩,⟨(R u71 Z1161 71),Z5468,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2345 u125 125),Z7332,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3596⟩,⟨⟨Z458,(R Z4939 u90 90),Z458,Z458⟩,⟨(R u126 Z1536 126),(R Z5696 u50 50),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2613,(R Z7705 u98 98),Z2613,Z2613⟩,Z3861⟩,⟨⟨Z702,(R (R Z5096 u50 50) u84 84),Z702,Z702⟩,⟨Z1820,Z6430,Z1820,Z1820⟩,(R (R u56 Z2903 56) u64 64),(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4746 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R Z5329 u38 38) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2089 57),Z7068,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3427⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4838 u12 12) u38 38) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z5522,Z1235,Z1235⟩,⟨Z2405,Z7418,Z2405,Z2405⟩,Z3641⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u43 43),Z4981,(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z518 u3 3) u12 12) u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5769,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u123 123),(R (R Z7808 u98 98) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R (R (R Z3987 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5142 u38 38) u50 50) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z6550 u28 28),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1064,(R Z5355 u90 90),Z1064,Z1064⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z7098 u95 95),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3472⟩,⟨⟨(R u7 Z338 7),(R (R Z4861 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5566 u50 50),Z1358,Z1358⟩,⟨Z2463,(R Z7518 u108 108),Z2463,Z2463⟩,Z3708⟩,⟨⟨Z641,(R Z5030 u50 50),Z641,Z641⟩,⟨Z1659,(R (R Z5839 u50 50) u53 53),Z1659,Z1659⟩,Z2695,(R (R (R Z4026 u12 12) u50 50) u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z5183 u53 53) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1922,Z6686,Z1922,Z1922⟩,(R u126 Z3209 126),(R Z4427 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4788 u12 12) u38 38) u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5420 u38 38),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2259,(R Z7167 u108 108),Z2259,Z2259⟩,Z3547⟩,⟨⟨(R u1 Z392 1),(R (R Z4896 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5628 u53 53),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2522 57),(R Z7595 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3762⟩,⟨⟨Z679,(R (R Z5065 u22 22) u84 84),Z679,Z679⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5225 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z6896,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3321,(R Z4547 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u3 3),(R (R Z5292 u22 22) u50 50),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2057,Z6976,Z2057,Z2057⟩,Z3384⟩,⟨⟨(R u7 Z302 7),(R (R Z4818 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),Z5483,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2380 126),Z7337,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3611⟩,⟨⟨Z473,Z4958,Z473,Z473⟩,⟨(R Z1547 u90 90),(R Z5725 u38 38),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2632,(R Z7728 u108 108),Z2632,Z2632⟩,Z3866⟩,⟨⟨(R u7 Z707 7),(R Z5107 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1826,Z6450,Z1826,Z1826⟩,(R u57 Z2946 57),(R (R Z4239 u22 22) u53 53)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z5335 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2119 121),(R Z7072 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4843 u12 12) u50 50) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R Z5532 u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2428 107),(R Z7451 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3647⟩,⟨⟨(R Z540 u76 76),(R Z4987 u53 53),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1644,(R (R Z5775 u50 50) u53 53),Z1644,Z1644⟩,Z2666,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R Z754 u95 95),(R Z5152 u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1871,(R Z6594 u95 95),Z1871,Z1871⟩,Z3071,(R Z4355 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4772 u12 12) u22 22) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R (R Z5365 u38 38) u90 90),Z1073,Z1073⟩,⟨(R u107 Z2226 107),(R Z7118 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3498⟩,⟨⟨(R u7 Z342 7),(R (R Z4866 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R Z5575 u50 50),Z1370,Z1370⟩,⟨(R (R Z2478 u46 46) u64 64),Z7572,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3729⟩,⟨⟨Z649,Z5037,Z649,Z649⟩,⟨(R u1 Z1672 1),Z6030,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2714 u84 84) u120 120),(R (R (R Z4036 u12 12) u53 53) u76 76)⟩,⟨⟨Z811,(R (R (R Z5197 u22 22) u38 38) u90 90),Z811,Z811⟩,⟨Z1959,Z6884,Z1959,Z1959⟩,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R Z4455 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4793 u12 12) u50 50) u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5433,Z1129,Z1129⟩,⟨Z2310,Z7293,Z2310,Z2310⟩,Z3566⟩,⟨⟨(R u65 Z421 65),(R Z4909 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5655 u38 38),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R Z7607 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨Z683,(R (R Z5073 u84 84) u90 90),Z683,Z683⟩,⟨(R (R Z1789 u3 3) u43 43),Z6350,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R u127 Z2862 127),(R Z4144 u84 84)⟩,⟨⟨Z859,(R Z5239 u22 22),Z859,Z859⟩,⟨(R u7 Z1996 7),Z6900,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3333,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4737 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R Z5313 u90 90),Z961,Z961⟩,⟨Z2074,(R Z7043 u28 28),Z2074,Z2074⟩,Z3390⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4822 u12 12) u53 53) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1203 u22 22),Z5489,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u126 Z2388 126),(R Z7360 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3616⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4968 u38 38),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1564,(R Z5730 u38 38),Z1564,Z1564⟩,⟨Z2642,(R (R Z7743 u28 28) u98 98),Z2642,Z2642⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5117 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u4 Z1831 4),(R Z6502 u98 98),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2952 121),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5342 u90 90),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 Z2126 121),(R Z7078 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3451⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4849 u12 12) u38 38) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R (R Z5538 u38 38) u53 53),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2438 107),(R Z7484 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3663⟩,⟨⟨Z620,Z4995,Z620,Z620⟩,⟨Z1651,(R Z5817 u50 50),Z1651,Z1651⟩,Z2674,(R (R (R Z4007 u12 12) u38 38) u76 76)⟩,⟨⟨Z774,(R (R Z5166 u50 50) u84 84),Z774,Z774⟩,⟨Z1902,(R Z6622 u98 98),Z1902,Z1902⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4383⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R (R Z4777 u12 12) u22 22) u76 76),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1104,(R Z5375 u90 90),Z1104,Z1104⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z7128 u28 28) u95 95),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4879 u12 12) u53 53) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5609,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2488,Z7586,Z2488,Z2488⟩,Z3737⟩,⟨⟨Z653,(R (R Z5043 u50 50) u53 53),Z653,Z653⟩,⟨(R u65 Z1703 65),Z6098,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2718 u84 84) u120 120),(R Z4055 u22 22)⟩,⟨⟨(R u1 Z825 1),(R (R Z5203 u22 22) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1974 u118 118),Z6888,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u127 (R u126 Z3293 126) 127),Z4484⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4799 u12 12) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1139 7),Z5444,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7300,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3572⟩,⟨⟨(R u65 Z428 65),(R (R Z4915 u50 50) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,(R Z5668 u53 53),Z1490,Z1490⟩,⟨(R u121 Z2550 121),(R Z7628 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3829⟩,⟨⟨Z689,(R (R Z5078 u84 84) u90 90),Z689,Z689⟩,⟨(R u107 Z1796 107),Z6382,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u127 Z2869 127),(R Z4172 u84 84)⟩,⟨⟨Z897,(R Z5250 u22 22),Z897,Z897⟩,⟨(R u71 Z2012 71),(R Z6922 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351,(R Z4635 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5269 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z6932,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359⟩,⟨⟨Z291,(R (R Z4806 u12 12) u76 76),Z291,Z291⟩,⟨(R u7 Z1148 7),(R (R Z5458 u38 38) u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2339,(R Z7322 u28 28),Z2339,Z2339⟩,Z3591⟩,⟨⟨Z447,(R Z4929 u22 22),Z447,Z447⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5687 u50 50),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2610 u98 98),(R (R Z7693 u28 28) u108 108),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3858⟩,⟨⟨Z699,(R Z5089 u84 84),Z699,Z699⟩,⟨Z1814,(R Z6410 u28 28),Z1814,Z1814⟩,(R u56 (R u54 Z2891 54) 56),(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4743 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5320 u90 90),Z969,Z969⟩,⟨(R Z2081 u120 120),(R Z7060 u98 98),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3422⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4831 u12 12) u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5514,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2396,Z7400,Z2396,Z2396⟩,Z3632⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4975 u53 53),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1579 u63 63),(R Z5762 u50 50),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2652,(R Z7761 u28 28),Z2652,Z2652⟩,(R (R (R Z3983 u12 12) u22 22) u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z5134 u53 53) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u4 Z1837 4),Z6530,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4762 u12 12) u50 50) u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1056,(R Z5350 u90 90),Z1056,Z1056⟩,⟨(R (R Z2159 u46 46) u58 58),Z7095,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3469⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R (R Z4855 u12 12) u38 38) u53 53) u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5549,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2454,(R Z7497 u108 108),Z2454,Z2454⟩,Z3691⟩,⟨⟨Z631,(R Z5015 u50 50),Z631,Z631⟩,⟨(R Z1656 u95 95),(R Z5826 u50 50),(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R u56 Z2685 56),(R (R Z4019 u12 12) u76 76)⟩,⟨⟨Z798,(R (R Z5178 u50 50) u84 84),Z798,Z798⟩,⟨Z1919,Z6650,Z1919,Z1919⟩,(R u126 Z3203 126),(R Z4407 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5395 u90 90),Z1114,Z1114⟩,⟨Z2253,Z7153,Z2253,Z2253⟩,Z3521⟩,⟨⟨(R Z386 u68 68),(R (R Z4887 u12 12) u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5625,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2503 u108 108),(R Z7592 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3756⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5058 u22 22) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6150,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R (R Z2766 u118 118) u125 125),Z4114⟩,⟨⟨(R u65 Z845 65),(R Z5217 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z6893 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3317,(R (R Z4532 u38 38) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4688 u50 50),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,(R Z5287 u22 22),Z926,Z926⟩,⟨(R u56 Z2038 56),Z6939,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3378⟩,⟨⟨Z295,(R (R Z4814 u12 12) u76 76),Z295,Z295⟩,⟨(R u71 Z1165 71),Z5471,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2346 u125 125),(R Z7333 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3606⟩,⟨⟨Z459,(R Z4944 u90 90),Z459,Z459⟩,⟨(R u126 Z1541 126),(R Z5709 u38 38),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2619,(R (R Z7708 u98 98) u108 108),Z2619,Z2619⟩,Z3862⟩,⟨⟨Z703,(R Z5097 u84 84),Z703,Z703⟩,⟨(R u4 Z1822 4),(R Z6434 u108 108),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2940 57),(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4747 u12 12) u53 53) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z5330 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7069,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3428⟩,⟨⟨(R u71 Z321 71),(R (R Z4839 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),Z5525,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2424 u43 43) u63 63),Z7421,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3642⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4984,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5770 u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u123 123),(R Z7823 u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5149 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z6562 u28 28),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,(R u57 Z3020 57),Z4315⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4768 u12 12) u22 22) u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,(R Z5356 u90 90),Z1067,Z1067⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z7099 u98 98),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3489⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4862 u12 12) u50 50) u76 76),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1363 u28 28),Z5567,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2472,Z7520,Z2472,Z2472⟩,Z3710⟩,⟨⟨Z644,(R Z5032 u53 53),Z644,Z644⟩,⟨(R u1 Z1663 1),(R Z5841 u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2700,(R (R (R Z4027 u12 12) u50 50) u76 76)⟩,⟨⟨Z808,(R (R Z5193 u22 22) u90 90),Z808,Z808⟩,⟨Z1923,(R Z6694 u108 108),Z1923,Z1923⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4431⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u118 118),Z5421,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2264 u12 12) u43 43),Z7182,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3550⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4899 u12 12) u53 53) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5630,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2535 121),(R Z7596 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨Z680,(R (R (R Z5067 u22 22) u50 50) u84 84),Z680,Z680⟩,⟨Z1771,Z6214,Z1771,Z1771⟩,(R Z2771 u125 125),(R Z4131 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5227 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),(R Z6897 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3322,Z4562⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z4734 u12 12) u22 22) u76 76),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z943 u3 3),(R (R (R Z5299 u22 22) u50 50) u53 53),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2061,(R (R Z6997 u28 28) u108 108),Z2061,Z2061⟩,Z3385⟩,⟨⟨(R u7 Z304 7),(R (R Z4819 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1177 u95 95),(R Z5484 u53 53),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u126 Z2382 126),Z7338,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3613⟩,⟨⟨Z484,(R Z4960 u50 50),Z484,Z484⟩,⟨Z1554,(R (R Z5726 u38 38) u50 50),Z1554,Z1554⟩,⟨Z2634,(R (R (R Z7737 u28 28) u95 95) u108 108),Z2634,Z2634⟩,Z3868⟩,⟨⟨(R u7 Z710 7),(R Z5108 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u4 Z1827 4),Z6470,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2947 57),(R Z4247 u22 22)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4753 u12 12) u76 76) u84 84),Z35,Z35⟩,⟨(R Z992 u28 28),(R (R Z5336 u53 53) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7073 u95 95),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3445⟩,⟨⟨(R u71 Z326 71),(R (R Z4844 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R Z5534 u38 38),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u127 Z2430 127),Z7469,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3649⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨Z1646,(R Z5777 u50 50),Z1646,Z1646⟩,(R u56 Z2671 56),(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z758,(R (R Z5153 u53 53) u84 84),Z758,Z758⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6602 u98 98),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R (R Z3092 u58 58) u64 64),Z4363⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4773 u12 12) u22 22) u38 38) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,(R (R Z5366 u38 38) u90 90),Z1074,Z1074⟩,⟨(R u107 Z2228 107),(R Z7120 u98 98),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3500⟩,⟨⟨(R u7 Z343 7),(R (R Z4876 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,(R Z5582 u53 53),Z1375,Z1375⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7578 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3732⟩,⟨⟨Z650,(R Z5038 u53 53),Z650,Z650⟩,⟨(R u65 Z1698 65),Z6050,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5198 u22 22) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1965,Z6885,Z1965,Z1965⟩,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z4463⟩⟩,⟨⟨⟨Z247,(R (R (R Z4794 u12 12) u76 76) u90 90),Z247,Z247⟩,⟨(R u7 Z1132 7),Z5435,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7294,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3568⟩,⟨⟨(R u65 Z422 65),(R Z4911 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5658 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R (R Z7608 u98 98) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3823⟩,⟨⟨Z685,(R (R Z5074 u84 84) u90 90),Z685,Z685⟩,⟨(R (R Z1790 u3 3) u43 43),Z6358,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u127 Z2865 127),(R (R Z4148 u38 38) u84 84)⟩,⟨⟨Z864,(R (R Z5241 u22 22) u50 50),Z864,Z864⟩,⟨(R u7 Z1997 7),Z6918,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3335,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4738 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z5314 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2077 u120 120),Z7053,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3412⟩,⟨⟨(R u7 Z309 7),(R (R Z4824 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1210,Z5492,Z1210,Z1210⟩,⟨(R u126 Z2390 126),(R Z7364 u95 95),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3617⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4969,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1574,(R (R Z5732 u38 38) u50 50),Z1574,Z1574⟩,⟨Z2643,(R (R Z7746 u28 28) u98 98),Z2643,Z2643⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5119 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1832,Z6506,Z1832,Z1832⟩,(R u121 Z2953 121),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R (R Z4757 u12 12) u38 38) u76 76) u84 84),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1049 u53 53),(R Z5344 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2128 121),Z7082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3452⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4851 u12 12) u38 38) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z5543,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7486,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3665⟩,⟨⟨Z621,(R Z4998 u53 53),Z621,Z621⟩,⟨Z1652,Z5818,Z1652,Z1652⟩,Z2675,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z778,(R Z5167 u84 84),Z778,Z778⟩,⟨Z1903,(R Z6626 u98 98),Z1903,Z1903⟩,(R (R Z3118 u108 108) u123 123),Z4384⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R (R (R Z4778 u12 12) u22 22) u50 50) u76 76),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1105,(R (R Z5376 u50 50) u90 90),Z1105,Z1105⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z7133 u28 28) u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3506⟩,⟨⟨(R u71 Z364 71),(R (R Z4881 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1391 u123 123),Z5610,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2489,(R (R Z7588 u28 28) u95 95),Z2489,Z2489⟩,Z3739⟩,⟨⟨Z654,(R Z5045 u50 50),Z654,Z654⟩,⟨(R u65 Z1704 65),Z6118,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2757,Z4066⟩,⟨⟨(R u1 Z827 1),(R (R Z5211 u22 22) u38 38),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6889,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,(R u127 (R u126 Z3294 126) 127),Z4487⟩⟩,⟨⟨⟨Z287,(R (R Z4801 u12 12) u76 76),Z287,Z287⟩,⟨(R u7 Z1141 7),Z5447,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2321 u61 61),Z7301,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3574⟩,⟨⟨(R u65 Z430 65),(R Z4916 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5680,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u121 Z2551 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨Z691,(R (R Z5080 u84 84) u90 90),Z691,Z691⟩,⟨(R u107 Z1799 107),Z6394,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2874 u120 120),(R (R Z4176 u53 53) u84 84)⟩,⟨⟨Z909,(R (R Z5260 u22 22) u38 38),Z909,Z909⟩,⟨(R u71 Z2013 71),(R Z6924 u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352,Z4643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4667,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5271 u22 22) u50 50),Z917,Z917⟩,⟨(R u71 Z2022 71),Z6933,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3372⟩,⟨⟨Z292,(R (R (R Z4807 u12 12) u50 50) u76 76),Z292,Z292⟩,⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2342 u125 125),Z7326,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3593⟩,⟨⟨Z450,(R (R Z4931 u22 22) u50 50),Z450,Z450⟩,⟨(R u126 Z1530 126),(R Z5689 u53 53),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2611 u98 98) u118 118),(R Z7695 u28 28),(R (R Z2611 u98 98) u118 118),(R (R Z2611 u98 98) u118 118)⟩,Z3859⟩,⟨⟨Z700,(R Z5094 u84 84),Z700,Z700⟩,⟨Z1818,(R Z6418 u98 98),Z1818,Z1818⟩,(R u56 (R u54 Z2894 54) 56),(R Z4207 u22 22)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4744 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R Z5321 u50 50) u90 90),Z971,Z971⟩,⟨(R Z2082 u120 120),Z7061,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3424⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4832 u12 12) u50 50) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5515 u50 50),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2401,Z7412,Z2401,Z2401⟩,Z3633⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z4977,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z1606,Z5766,Z1606,Z1606⟩,⟨Z2655,(R Z7798 u98 98),Z2655,Z2655⟩,(R (R (R Z3984 u12 12) u22 22) u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z5140 u38 38) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u4 Z1838 4),(R (R Z6538 u28 28) u98 98),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,(R (R Z5352 u38 38) u90 90),Z1058,Z1058⟩,⟨(R (R Z2161 u46 46) u58 58),Z7096,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3470⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4857 u12 12) u38 38) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5560 u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2459,Z7499,Z2459,Z2459⟩,Z3692⟩,⟨⟨Z632,Z5016,Z632,Z632⟩,⟨(R Z1657 u95 95),(R Z5833 u53 53),(R Z1657 u95 95),(R Z1657 u95 95)⟩,Z2686,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5179 u50 50) u53 53) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1920,Z6666,Z1920,Z1920⟩,(R u126 Z3205 126),(R Z4408 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z5398 u90 90),Z1119,Z1119⟩,⟨Z2254,(R Z7163 u108 108),Z2254,Z2254⟩,Z3522⟩,⟨⟨Z387,(R (R (R (R Z4890 u12 12) u50 50) u53 53) u76 76),Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5626 u50 50),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2505 u108 108),(R (R Z7593 u28 28) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3759⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5061 u22 22) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1736 u50 50),Z6162,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R Z2767 u118 118) u125 125),Z4115⟩,⟨⟨(R u65 Z847 65),(R Z5223 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),Z6894,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3318,(R (R Z4539 u38 38) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4715 u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u3 3),(R (R Z5288 u22 22) u53 53),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u56 Z2047 56),(R Z6942 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3380⟩,⟨⟨Z296,(R (R (R Z4815 u12 12) u38 38) u76 76),Z296,Z296⟩,⟨(R u71 Z1167 71),Z5481,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2347 u125 125),(R Z7335 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3609⟩,⟨⟨Z460,Z4952,Z460,Z460⟩,⟨(R u126 Z1542 126),(R Z5710 u38 38),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2620,(R Z7714 u108 108),Z2620,Z2620⟩,Z3863⟩,⟨⟨Z704,(R Z5100 u84 84),Z704,Z704⟩,⟨Z1823,Z6442,Z1823,Z1823⟩,(R u57 Z2941 57),(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4749 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z5333 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2115 121),Z7070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3430⟩,⟨⟨(R u71 Z322 71),(R (R Z4841 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z5526 u50 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7442,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3644⟩,⟨⟨(R u107 Z535 107),(R Z4985 u50 50),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5772,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2663 u123 123),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5150 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z6566 u28 28),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,(R u57 Z3022 57),Z4319⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R (R Z4770 u12 12) u22 22) u76 76),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1070,(R Z5361 u90 90),Z1070,Z1070⟩,⟨(R Z2187 u98 98),(R Z7103 u108 108),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3491⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4863 u12 12) u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1364 u28 28),(R Z5568 u53 53),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7529 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3713⟩,⟨⟨Z646,Z5034,Z646,Z646⟩,⟨(R u1 Z1666 1),(R Z5855 u50 50),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2706,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R Z5194 u22 22) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1952,(R Z6698 u108 108),Z1952,Z1952⟩,(R u127 Z3245 127),Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),Z5423,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z7217 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3563⟩,⟨⟨(R u65 Z415 65),(R (R Z4904 u22 22) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5632 u50 50),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2538 121),(R Z7603 u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3764⟩,⟨⟨Z681,(R (R (R Z5069 u22 22) u53 53) u84 84),Z681,Z681⟩,⟨(R (R Z1787 u3 3) u43 43),Z6246,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2825,(R Z4135 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5229 u22 22) u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z6898,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326,(R Z4567 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,(R (R Z5301 u22 22) u50 50),Z954,Z954⟩,⟨Z2067,(R Z6999 u28 28),Z2067,Z2067⟩,Z3386⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4820 u12 12) u50 50) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5486,Z1182,Z1182⟩,⟨(R u126 Z2384 126),Z7347,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3614⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4964,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1555,(R Z5727 u38 38),Z1555,Z1555⟩,⟨Z2635,(R (R Z7739 u28 28) u95 95),Z2635,Z2635⟩,Z3875⟩,⟨⟨(R u7 Z713 7),(R (R Z5109 u50 50) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u4 Z1828 4),(R Z6494 u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z5340 u90 90),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7074 u98 98),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3446⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4845 u12 12) u53 53) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5535 u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7470 u108 108),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3651⟩,⟨⟨Z609,Z4992,Z609,Z609⟩,⟨Z1649,(R Z5779 u53 53),Z1649,Z1649⟩,(R u56 Z2672 56),(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z761,(R Z5155 u84 84),Z761,Z761⟩,⟨(R Z1897 u53 53),(R Z6610 u98 98),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4371⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R (R Z4774 u12 12) u22 22) u76 76),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1075,(R (R (R Z5367 u38 38) u50 50) u90 90),Z1075,Z1075⟩,⟨(R u107 Z2230 107),(R Z7124 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3501⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4877 u12 12) u50 50) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,(R Z5601 u38 38),Z1381,Z1381⟩,⟨Z2482,Z7581,Z2482,Z2482⟩,Z3733⟩,⟨⟨Z651,Z5040,Z651,Z651⟩,⟨(R u65 Z1700 65),Z6058,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2716 u84 84),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5200 u22 22) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6886,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R Z4472 u38 38)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R (R (R Z4795 u12 12) u53 53) u76 76) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1135 7),Z5438,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7297 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3569⟩,⟨⟨(R u65 Z424 65),(R Z4913 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5664,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7614 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩,⟨⟨Z686,(R (R Z5075 u84 84) u90 90),Z686,Z686⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z6370 u98 98),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u127 Z2866 127),(R (R Z4167 u50 50) u84 84)⟩,⟨⟨Z866,(R Z5245 u22 22),Z866,Z866⟩,⟨(R u71 Z2007 71),Z6919,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3339,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4739 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z5316 u38 38) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2078,Z7054,Z2078,Z2078⟩,Z3413⟩,⟨⟨(R u7 Z310 7),(R (R Z4826 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1222,(R Z5494 u50 50),Z1222,Z1222⟩,⟨(R u126 Z2391 126),Z7377,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3618⟩,⟨⟨(R Z491 u90 90),Z4971,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1575 u63 63),(R Z5733 u38 38),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2645,(R Z7749 u28 28),Z2645,Z2645⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5122 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u4 Z1833 4),Z6514,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2961 121),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z5345 u90 90),Z1051,Z1051⟩,⟨Z2136,Z7083,Z2136,Z2136⟩,Z3454⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4852 u12 12) u38 38) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),Z5544,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2440 107),Z7490,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3670⟩,⟨⟨Z625,(R Z5010 u38 38),Z625,Z625⟩,⟨(R Z1653 u95 95),(R Z5819 u53 53),(R Z1653 u95 95),(R Z1653 u95 95)⟩,Z2676,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z5170 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1905,Z6634,Z1905,Z1905⟩,(R (R Z3120 u108 108) u123 123),Z4391⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R (R (R Z4780 u12 12) u22 22) u53 53) u76 76),(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z1107,(R Z5377 u90 90),Z1107,Z1107⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7135 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3512⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4883 u12 12) u50 50) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5611 u50 50),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2495,(R (R Z7589 u28 28) u98 98),Z2495,Z2495⟩,Z3741⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨(R Z1706 u98 98),Z6126,(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2758,Z4068⟩,⟨⟨(R u1 Z830 1),(R Z5212 u22 22),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6890,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R u126 Z3302 126),(R Z4515 u38 38)⟩⟩,⟨⟨⟨Z288,(R (R (R Z4802 u12 12) u38 38) u76 76),Z288,Z288⟩,⟨(R u7 Z1143 7),Z5452,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2332,(R Z7303 u108 108),Z2332,Z2332⟩,Z3575⟩,⟨⟨(R u65 Z431 65),(R Z4919 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5682,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2556,(R Z7650 u28 28),Z2556,Z2556⟩,Z3833⟩,⟨⟨Z692,(R (R Z5081 u84 84) u90 90),Z692,Z692⟩,⟨(R u107 Z1802 107),Z6398,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u56 Z2884 56),(R (R Z4191 u22 22) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5261 u22 22) u38 38),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6925,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26368 ok26368)
