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
private def s30774 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126453166161972) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 15705145384) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 981896882375311432) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 1044936278552674324) (lf 2007229) (lf 2007229))) (node (node (lf 112711552966797) (lf 116561923891284) (lf 112711552966797) (lf 112711552966797)) (node (lf 846773498580074636) (lf 123158993928288) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287332425) (lf 9150621008329054142554) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 7453232287984164061210) (lf 3162407) (lf 3162407))) (node (node (lf 29139004465157) (lf 954857689472204828) (lf 29139004465157) (lf 29139004465157)) (node (lf 16644513974) (lf 15705145396) (lf 16644513974) (lf 16644513974)) (node (lf 123710025212065) (lf 1103496269726875696) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473749) (lf 7674638258362913259556) (lf 3473749) (lf 3473749))) (node (node (lf 121506840682645) (lf 1053965468576776220) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 8043645209526441345082) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 7674593209172499939340) (lf 136355080093924) (lf 136355080093924)) (node (lf 100064618266664) (lf 1071965575314260038) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1204359) (lf 1035927976698888203) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109426215) (lf 15705341992) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16040845519) (lf 9150566955237920948296) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 7453178242589612261398) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 1117009263874179083) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 128657894244448) (lf 16040452267) (lf 16040452267)) (node (lf 12765570287405265141786) (lf 1103475377126588436) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391797) (lf 1044919782925336602) (lf 3391797) (lf 3391797))) (node (node (lf 819742003734659206) (lf 128653329858588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107357) (lf 1117015860944044084) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 16442392644) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 8781442903887011250214) (lf 3359079) (lf 3359079))) (node (node (lf 2080595991) (lf 136350985551912) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 1117004870257147962) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648378493358686254) (lf 6272568606372032331796) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 126453166161960) (lf 936857579513495620) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 4630618117) (lf 125356808290315) (lf 4630618117) (lf 4630618117)) (node (lf 7046832169) (lf 900819992575541302) (lf 7046832169) (lf 7046832169)) (node (lf 1008921229322190992) (lf 1035947774753685594) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149))) (node (node (lf 401425) (lf 1117015861950873696) (lf 401425) (lf 401425)) (node (lf 3557187619) (lf 864793387331960884) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 1103478676466827296) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 8560036935707285307424) (lf 3277119) (lf 3277119))) (node (node (lf 85232590831888008332066826) (lf 1026922980091314204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 8486367065097252634678) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 5903624713299868942348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539321) (lf 891803991590617126) (lf 3539321) (lf 3539321))) (node (node (lf 6509830173) (lf 112162400288808) (lf 6509830173) (lf 6509830173)) (node (lf 127557309112518) (lf 918844288031850560) (lf 127557309112518) (lf 127557309112518)) (node (lf 974931) (lf 828750302298767380) (lf 974931) (lf 974931)) (lf 116559776407636))) (node (node (node (lf 352267) (lf 125357210992651) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 900825490133680192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522516036) (lf 8486511196778003169364) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3522841) (lf 8191264178321450680342) (lf 3522841) (lf 3522841))) (node (node (lf 10403094675) (lf 819740897712603164) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 1035933474257109044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321423) (lf 134702523793446) (lf 15101321423) (lf 15101321423)) (node (lf 3211591) (lf 7674755349754201849888) (lf 3211591) (lf 3211591))) (node (node (lf 15944730714125) (lf 9150485866255372320796) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027619828400288) (lf 1053958873251741750) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1071983720075411622) (lf 6051225687487578062860) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 954848891969896476) (lf 909823886718648368) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 1008911880453079184) (lf 954868679756480552) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8634058124478226456714) (lf 1026937276158607424) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147495) (lf 747678906567671828) (lf 8121147495) (lf 8121147495)) (lf 105557411659787)))) (node (node (node (node (lf 155659) (lf 837769590141796363) (lf 155659) (lf 155659)) (node (lf 1315073083908046852) (lf 125358553333800) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 6375989319) (lf 128656552296520) (lf 6375989319) (lf 6375989319)) (node (lf 17181819102) (lf 936830091722784788) (lf 17181819102) (lf 17181819102))) (node (node (lf 385041) (lf 126457528238091) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 981901278542774356) (lf 4228259887) (lf 4228259887)) (node (lf 5973385289) (lf 9150621011627589025888) (lf 5973385289) (lf 5973385289)) (node (lf 3309863) (lf 765696603612069914) (lf 3309863) (lf 3309863))) (node (node (lf 117108525670547) (lf 128654404452380) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 125358553333812) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564942032) (lf 16443179076) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391835) (lf 909817289648881700) (lf 3391835) (lf 3391835))) (node (node (lf 121506572181645) (lf 9150620974244193681436) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468216364308684866) (lf 918844287629197370) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 136355080077512) (lf 7453277316283856453644) (lf 136355080077512) (lf 136355080077512)) (node (lf 105562176487464) (lf 1044946176573243466) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 1335435) (lf 1116992771199516683) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 100067101294644) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223433) (lf 9150593976835685220424) (lf 6510223433) (lf 6510223433)) (node (lf 3350935) (lf 720658407912374294) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 1035947767908483083) (lf 1302663) (lf 1302663)) (node (lf 4362477609) (lf 1117019162968784998) (lf 4362477609) (lf 4362477609)) (node (lf 122610245001371) (lf 1103492969312894996) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 738678303980027936) (lf 3522869) (lf 3522869))) (node (node (lf 270359) (lf 7379517370382741323804) (lf 270359) (lf 270359)) (node (lf 864795044787617948) (lf 128658296324148) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 128108474425509) (lf 134703462678598) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408241) (lf 909828290939273254) (lf 3408241) (lf 3408241))) (node (node (lf 6375596055) (lf 109955995041832) (lf 6375596055) (lf 6375596055)) (node (lf 5436416071) (lf 8486457139288823463994) (lf 5436416071) (lf 5436416071)) (node (lf 16040911055) (lf 7453160227091591118868) (lf 16040911055) (lf 16040911055)) (node (lf 11543863348) (lf 1044949469739221060) (lf 11543863348) (lf 11543863348)))) (node (node (node (lf 11074117765) (lf 128655343837242) (lf 11074117765) (lf 11074117765)) (node (lf 1342097980609806346) (lf 125356540788790) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107603027) (lf 1035951073288568928) (lf 6107603027) (lf 6107603027)) (node (lf 3326221) (lf 7674638250666331865110) (lf 3326221) (lf 3326221))) (node (node (lf 5436219409) (lf 15705341963) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 981886979388424244) (lf 12550856883) (lf 12550856883)) (node (lf 14832738461) (lf 1103509462792863776) (lf 14832738461) (lf 14832738461)) (node (lf 3408193) (lf 792721501253402656) (lf 3408193) (lf 3408193))) (node (node (lf 102814874558611) (lf 7822284264148849655836) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926222913568) (lf 8265042165009354391606) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643271) (lf 6493920523659648335884) (lf 128108608643271) (lf 128108608643271)) (node (lf 3383707) (lf 936839987864404006) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293649) (lf 125356539822120) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663051) (lf 1026930679088742464) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7674566191972782178324) (lf 679987) (lf 679987)) (lf 123156845821963))) (node (node (node (lf 1400971) (lf 1116998268757737483) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 1008911881190768704) (lf 97318390292645) (lf 97318390292645)) (node (lf 134154714497172) (lf 128658163007572) (lf 134154714497172) (lf 134154714497172)) (node (lf 3277083) (lf 6051252716781923729434) (lf 3277083) (lf 3277083))) (node (node (lf 12013723795) (lf 954848888546983964) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 954873077803057204) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070879) (lf 1103496269055787046) (lf 14967070879) (lf 14967070879)) (node (lf 3342663) (lf 936836689329520672) (lf 3342663) (lf 3342663))) (node (node (lf 1279039888305635340) (lf 8043735265026314502172) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033730115) (lf 8486484158687564480566) (lf 5033730115) (lf 5033730115)) (node (lf 7047274537) (lf 7453178237092054122508) (lf 7047274537) (lf 7047274537)) (node (lf 1008892087498440732) (lf 8560199074089963962416) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 2885984291) (lf 128655745876008) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082829) (lf 8265123235300205346880) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264484952) (lf 747678907909849108) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 13690634251)))) (node (node (node (node (lf 548883) (lf 900819990360948790) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 1008926169741606952) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448519) (lf 1026937276695478344) (lf 14027448519) (lf 14027448519)) (node (lf 2105593) (lf 7674755343157132083220) (lf 2105593) (lf 2105593))) (node (node (lf 647179) (lf 981901273039798283) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 1117009267364134996) (lf 7449468971) (lf 7449468971)) (node (lf 8120967257) (lf 1117021365884354662) (lf 8120967257) (lf 8120967257)) (node (lf 3195179) (lf 7453277323980437848090) (lf 3195179) (lf 3195179))) (node (node (lf 116558702747794) (lf 864776894657495068) (lf 116558702747794) (lf 116558702747794)) (node (lf 102816351084699) (lf 1008926169741606964) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913024067) (lf 134705745166440) (lf 6913024067) (lf 6913024067)) (node (lf 3162463) (lf 828755801064947750) (lf 3162463) (lf 3162463))) (node (node (lf 8117414157133615939724) (lf 105564659515432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468229558850871362) (lf 8486403096093294919738) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 129207851638955) (lf 1044912086343729164) (lf 129207851638955) (lf 129207851638955)) (node (lf 13691346984) (lf 1044957171689521246) (lf 13691346984) (lf 13691346984)))) (node (node (node (lf 1597603) (lf 112162669420602) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 13691617332) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085573325) (lf 1117021363871088712) (lf 123709085573325) (lf 123709085573325)) (node (lf 3547567) (lf 8560009908611962896406) (lf 3547567) (lf 3547567))) (node (node (lf 1695903) (lf 1117012563684425818) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 900819985864507444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253801626) (lf 1103472078725873686) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522871) (lf 738678305724858400) (lf 3522871) (lf 3522871))) (node (node (lf 729109) (lf 1053942378832248860) (lf 729109) (lf 729109)) (node (lf 35738356211743) (lf 918836590779252790) (lf 35738356211743) (lf 35738356211743)) (node (lf 134155989721252) (lf 1103509465611436106) (lf 134155989721252) (lf 134155989721252)) (node (lf 3391859) (lf 1044936279760633894) (lf 3391859) (lf 3391859))) (node (node (lf 14966595743) (lf 123151745187880) (lf 14966595743) (lf 14966595743)) (node (lf 5436416069) (lf 9150566947541339553850) (lf 5436416069) (lf 5436416069)) (node (lf 7449944145) (lf 6125012668180596998164) (lf 7449944145) (lf 7449944145)) (node (lf 102266125246522) (lf 8560226107782356140102) (lf 102266125246522) (lf 102266125246522)))) (node (node (node (lf 1368199) (lf 900825487919087680) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 900822191598796858) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916691) (lf 136354744336504) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 101165136805910) (lf 3260687) (lf 3260687))) (node (node (lf 11879587985) (lf 128658296324107) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 128655343173684) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034719) (lf 134701180813348) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522881) (lf 1044936279357980704) (lf 3522881) (lf 3522881))) (node (node (lf 6862900449933387776138) (lf 1053947876390469660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115288670369) (lf 981896881167351862) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608413863) (lf 7305577262904345001996) (lf 128108608413863) (lf 128108608413863)) (node (lf 85770967089180) (lf 1044936280029069354) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 123708011454623) (lf 900822184887795752) (lf 123708011454623) (lf 123708011454623)) (node (lf 120410282221763) (lf 954875284074168384) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219)) (lf 15704883211))) (node (node (node (lf 9887580933094851559428) (lf 981894679258415176) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511141) (lf 954873083708735560) (lf 103915728511141) (lf 103915728511141)) (node (lf 14967005335) (lf 1117021364676395092) (lf 14967005335) (lf 14967005335)) (node (lf 3440925) (lf 720660606935629850) (lf 3440925) (lf 3440925))) (node (node (lf 7748434236364146507923) (lf 1035913683047612444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167352135830) (lf 1035937872303685684) (lf 101167352135830) (lf 101167352135830)) (node (lf 53332690018385) (lf 1103478677137915946) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667))) (node (node (lf 103914654638235) (lf 1053958871506911260) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 9150593966940080570422) (lf 14161600707) (lf 14161600707)) (node (lf 8121032745) (lf 828750301761896460) (lf 8121032745) (lf 8121032745)) (node (lf 1116978478555529244) (lf 12348751934) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 11476967587) (lf 1008916274136809512) (lf 11476967587) (lf 11476967587)) (node (lf 114362968260748) (lf 1026943873228472384) (lf 114362968260748) (lf 114362968260748)) (node (lf 141303956185273) (lf 7674611227969055965204) (lf 141303956185273) (lf 141303956185273)) (lf 119855827861556)))) (node (node (node (node (lf 1138821) (lf 1008906381149601846) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 125359358738472) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 8265123239698251857992) (lf 14966972619) (lf 14966972619)) (node (lf 17249018049) (lf 936830092259754004) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187979) (lf 1035944471588290644) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 128657491591258) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275530) (lf 1103478675124649996) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 7453376403172240179226) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 981870486713958428) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 1117012562409111604) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369789635) (lf 16442392638) (lf 15369789635) (lf 15369789635)) (node (lf 3440993) (lf 7453277330577507614758) (lf 3440993) (lf 3440993))) (node (node (lf 2214846491) (lf 119858310889512) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 981896881435787322) (lf 15503777987) (lf 15503777987)) (node (lf 129207784521898) (lf 1044912086343942156) (lf 129207784521898) (lf 129207784521898)) (node (lf 15301926952) (lf 936859778536783934) (lf 15301926952) (lf 15301926952)))) (node (node (node (lf 172037) (lf 981886979388424203) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 15302230068) (lf 3288670247) (lf 3288670247)) (node (lf 123709085556881) (lf 128657089200212) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 738672808166719510) (lf 3227913) (lf 3227913))) (node (node (lf 139277) (lf 1035951068658057312) (lf 139277) (lf 139277)) (node (lf 105564995944592) (lf 1008906378532012084) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832853205) (lf 1103475377529241626) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 7453232291282698944544) (lf 3506491) (lf 3506491))) (node (node (lf 50029859676187) (lf 918836589034422300) (lf 50029859676187) (lf 50029859676187)) (node (lf 11732417495893935570990) (lf 1026922981836144694) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 57731273252903) (lf 134706147213400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424633) (lf 1044926379994890278) (lf 3424633) (lf 3424633))) (node (node (lf 999887088878043286) (lf 136347495333928) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 7047094345) (lf 9150593969139103825978) (lf 7047094345) (lf 7047094345)) (node (lf 860209) (lf 693635712381304852) (lf 860209) (lf 860209)) (node (lf 109962706640968) (lf 1071967769371279434) (lf 109962706640968) (lf 109962706640968)))) (node (node (node (lf 1188989886728896516) (lf 981890277923356683) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 102816082649251) (lf 1008908582655885370) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569923) (lf 8265123246295321624660) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 909809593067536406) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 136355146301451) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 954868679756480564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576312102422429726) (lf 1103509463061299236) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227973) (lf 1044923081460006944) (lf 3227973) (lf 3227973))) (node (node (lf 8043618172539877081226) (lf 8043681221830785957916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 869298094524989600) (lf 1117004869988712502) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1071984270166999238) (lf 8191020978444014092300) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 837755301658050588) (lf 1044928579018358826) (lf 837755301658050588) (lf 837755301658050588))) (node (node (lf 123708011454609) (lf 125356808290344) (lf 123708011454609) (lf 123708011454609)) (node (lf 129207314800843) (lf 128656552230976) (lf 129207314800843) (lf 129207314800843)) (node (lf 134155586912434) (lf 738671708655091732) (lf 134155586912434) (lf 134155586912434)) (lf 100064886702132))) (node (node (node (lf 112711552868493) (lf 1035937874518523976) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123812) (lf 1035937877001551944) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14899888278) (lf 9150593986731289870426) (lf 14899888278) (lf 14899888278)) (node (lf 3178789) (lf 738675007189975066) (lf 3178789) (lf 3178789))) (node (node (lf 46732801122323) (lf 819749700650844188) (lf 46732801122323) (lf 46732801122323)) (node (lf 136902151184567) (lf 119860458373172) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457315872) (lf 134701986070576) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342673) (lf 8560036937906308562980) (lf 3342673) (lf 3342673))) (node (node (lf 103914386186381) (lf 1053962170041843740) (lf 103914386186381) (lf 103914386186381)) (node (lf 1017928978064261315) (lf 1117021362663129142) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608659657) (lf 7674584201973245181964) (lf 128108608659657) (lf 128108608659657)) (node (lf 11543052299) (lf 127555697705028) (lf 11543052299) (lf 11543052299))) (node (node (lf 12013854883) (lf 116561923440680) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 1117018064799334464) (lf 1695823) (lf 1695823)) (node (lf 2105589) (lf 792714904183635988) (lf 2105589) (lf 2105589)) (lf 123154631229492))))) (node (node (node (node (node (lf 155653) (lf 15703900171) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 136353133035560) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1008918480139583560) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 909808493555859476) (lf 1810621) (lf 1810621))) (node (node (lf 6346382602072256233604) (lf 119860458373131) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 15302492332) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 1117021365079048282) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 7674593216869081333786) (lf 3211559) (lf 3211559))) (node (node (lf 46731190509573) (lf 981879287236476956) (lf 46731190509573) (lf 46731190509573)) (node (lf 136352328261814) (lf 136353133035572) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025113761) (lf 134701986283568) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490133) (lf 792723700276658212) (lf 3490133) (lf 3490133))) (node (node (lf 103914654638221) (lf 9150593952646429409308) (lf 103914654638221) (lf 103914654638221)) (node (lf 56629748359235) (lf 8265006138411358617658) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108541542600) (lf 747674509863337996) (lf 128108541542600) (lf 128108541542600)) (node (lf 100059182333963) (lf 936859785516154954) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 1335431) (lf 1035927979182309430) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109418018) (lf 136354743648296) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1712209) (lf 1026943873765343304) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 6125039690877872898070) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 1008926169741606923) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1117015864433901664) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350171) (lf 1103478675661520916) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424565) (lf 6125057710773940551712) (lf 3424565) (lf 3424565))) (node (node (lf 2214780949) (lf 1116978477548339228) (lf 2214780949) (lf 2214780949)) (node (lf 12953559213) (lf 126459138850868) (lf 12953559213) (lf 12953559213)) (node (lf 15772442819) (lf 134705744511044) (lf 15772442819) (lf 15772442819)) (node (lf 3457383) (lf 101166210334758) (lf 3457383) (lf 3457383))) (node (node (lf 4228112411) (lf 100059182432296) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 8043735281518988918842) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943847) (lf 6493929535256949604372) (lf 16040943847) (lf 16040943847)) (node (lf 15704612904) (lf 108857557303364) (lf 15704612904) (lf 15704612904)))) (node (node (node (lf 2483200005) (lf 125356808953914) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 112162401255478) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1008921229322158224) (lf 128657491853402) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244301) (lf 747680007421476886) (lf 3244301) (lf 3244301))) (node (node (lf 663569) (lf 1117015860944044043) (lf 663569) (lf 663569)) (node (lf 3959873587) (lf 900822184887795764) (lf 3959873587) (lf 3959873587)) (node (lf 15101304989) (lf 1103490771094913056) (lf 15101304989) (lf 15101304989)) (node (lf 3309887) (lf 7453250305681208459296) (lf 3309887) (lf 3309887))) (node (node (lf 85232590957989897410068490) (lf 1053944577855537180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 1053947878135300150) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 6051198665889813790732) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3187075) (lf 7674755353052736733222) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777233) (lf 954863182198259752) (lf 53328528777233) (lf 53328528777233)) (node (lf 15570903238) (lf 7822320312737077985344) (lf 15570903238) (lf 15570903238)) (node (lf 974899) (lf 720657308400746516) (lf 974899) (lf 974899)) (lf 119858310889483))) (node (node (node (lf 614411) (lf 1035933474257109003) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 112163072344128) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531272257522515988) (lf 1053965472334872660) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162395) (lf 8781559988681230073878) (lf 3162395) (lf 3162395))) (node (node (lf 12013707411) (lf 837755296490520604) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 128655745876020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321375) (lf 134701315031078) (lf 15101321375) (lf 15101321375)) (node (lf 3227975) (lf 909815091565248544) (lf 3227975) (lf 3227975))) (node (node (lf 18143888187405) (lf 125358017052700) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602263833815416992) (lf 9150539923744552026166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1908841) (lf 6125012663782550487052) (lf 1908841) (lf 1908841)) (node (lf 954848888546885643) (lf 1044931877553029168) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 1008911880453062800) (lf 981890277923356712) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8634058123378647646346) (lf 8486457142587358347328) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 7305658332095684329492) (lf 8121147447) (lf 8121147447)) (lf 105562444922932)))) (node (node (node (node (lf 286731) (lf 837769595577647158) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 1035944469373550632) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 1117004871196672072) (lf 7449731143) (lf 7449731143)) (node (lf 2097390) (lf 81369766592532) (lf 2097390) (lf 2097390))) (node (node (lf 647185) (lf 15705145355) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1008922876307046484) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 1117021365481701472) (lf 8120901717) (lf 8120901717)) (node (lf 3326247) (lf 7305676349792728727578) (lf 3326247) (lf 3326247))) (node (node (lf 117108525670533) (lf 1116987276057837596) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371814629418) (lf 1035944469373550644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564941984) (lf 134703463465030) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440987) (lf 936838888352776228) (lf 3440987) (lf 3440987))) (node (node (lf 6936696433977169445004) (lf 1117021360918298652) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106405347394) (lf 7822320309438543102010) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407411962059) (lf 909828289194442764) (lf 131407411962059) (lf 131407411962059)) (node (lf 105557411561483) (lf 114361558040656) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 1597579) (lf 864793387331960843) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 102266124582964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510223377) (lf 1035953272043389000) (lf 6510223377) (lf 6510223377)) (node (lf 3449251) (lf 7453205264187376533526) (lf 3449251) (lf 3449251))) (node (node (lf 1433735) (lf 128657490919435) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681310224) (lf 136355146727544) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120410684874907) (lf 1103496267847827476) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 738678304382681120) (lf 3359031) (lf 3359031))) (node (node (lf 729111) (lf 7822239228152575868956) (lf 729111) (lf 729111)) (node (lf 35738356244535) (lf 1117019159478976564) (lf 35738356244535) (lf 35738356244535)) (node (lf 134155989721314) (lf 1103503967784779846) (lf 134155989721314) (lf 134155989721314)) (node (lf 3457393) (lf 936849888703545382) (lf 3457393) (lf 3457393))) (node (node (lf 6375858207) (lf 13690634280) (lf 6375858207) (lf 6375858207)) (node (lf 5973286983) (lf 9150539925943575281722) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 675621313871790100) (lf 16040911023) (lf 16040911023)) (node (lf 100067101294603) (lf 127550328864836) (lf 100067101294603) (lf 100067101294603)))) (node (node (node (lf 11074183301) (lf 1116994971229945914) (lf 11074183301) (lf 11074183301)) (node (lf 1342104577880973322) (lf 1035927981396901942) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1745107) (lf 1117015866581385312) (lf 1745107) (lf 1745107)) (node (lf 3162383) (lf 792716003695263766) (lf 3162383) (lf 3162383))) (node (node (lf 10805715085) (lf 15705342091) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1008908577555300404) (lf 12282388643) (lf 12282388643)) (node (lf 8265136760400524181660) (lf 1103473179177041956) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440961) (lf 8560081971703559094304) (lf 3440961) (lf 3440961))) (node (node (lf 120407060603027) (lf 8043645193033766928412) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171377) (lf 1026930678417653814) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 828743704692031500) (lf 128108608643239) (lf 128108608643239)) (node (lf 9060024331) (lf 1044926379995103270) (lf 9060024331) (lf 9060024331))) (node (node (lf 87046201075363972919820304) (lf 1035927976698888232) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1486230763019452426) (lf 8486403099391829803072) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1666396739890462770) (lf 720657310145576980) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123156846174304))) (node (node (node (lf 1663115) (lf 112163608944712) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 125357211877440) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269653364884) (lf 1117018066141511764) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293467) (lf 6125039693076896153626) (lf 3293467) (lf 3293467))) (node (node (lf 14161207443) (lf 981870486713860124) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 981894675969933364) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 134701315194918) (lf 1827023) (lf 1827023)) (node (lf 3162443) (lf 1044923081460219936) (lf 3162443) (lf 3162443))) (node (node (lf 1279038238836817932) (lf 8265096193911231774748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6644342851) (lf 1053962171786674230) (lf 6644342851) (lf 6644342851)) (node (lf 66527500755017) (lf 693631314334793740) (lf 66527500755017) (lf 66527500755017)) (node (lf 1008892084880637963) (lf 936845485422542896) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 2886000675) (lf 112163608395816) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 1026940574693539904) (lf 121509793849485) (lf 121509793849485)) (node (lf 206716307161192) (lf 8191102047635353419796) (lf 206716307161192) (lf 206716307161192)) (lf 116557292929076)))) (node (node (node (node (lf 548899) (lf 954863185621057590) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 125358956036136) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966989007) (lf 8486457146985404858440) (lf 14966989007) (lf 14966989007)) (node (lf 2105569) (lf 909808494495481876) (lf 2105569) (lf 2105569))) (node (node (lf 647199) (lf 1008922873824018516) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1008926174841929818) (lf 4228243495) (lf 4228243495)) (node (lf 8120901705) (lf 1103463281961631756) (lf 8120901705) (lf 8120901705)) (node (lf 3244331) (lf 909828290133966874) (lf 3244331) (lf 3244331))) (node (node (lf 116558232961156) (lf 900805692213329948) (lf 116558232961156) (lf 116558232961156)) (node (lf 103366643826858) (lf 125358956036148) (lf 103366643826858) (lf 103366643826858)) (node (lf 6913024035) (lf 134703462531134) (lf 6913024035) (lf 6913024035)) (node (lf 3277151) (lf 7453250308979743342630) (lf 3277151) (lf 3277151))) (node (node (lf 8117414155484147122316) (lf 109962706092072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512067) (lf 1053952276450312250) (lf 13490512067) (lf 13490512067)) (node (lf 130857656139978) (lf 7453376395475658784780) (lf 130857656139978) (lf 130857656139978)) (node (lf 116557292929064) (lf 1071984267011932264) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 7158066364012550996100) (lf 954865384644313146) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 116559775957044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573321) (lf 981901280690258004) (lf 123709085573321) (lf 123709085573321)) (node (lf 3383707) (lf 6125057705276382412822) (lf 3383707) (lf 3383707))) (node (node (lf 1695919) (lf 125359359058016) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 112162400288820) (lf 105564995961004) (lf 105564995961004)) (node (lf 990912328639266970) (lf 1103478675795738646) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359035) (lf 6494001599448057430048) (lf 3359035) (lf 3359035))) (node (node (lf 729121) (lf 9150404801462079504412) (lf 729121) (lf 729121)) (node (lf 34638576148527) (lf 7822257256844736544822) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 1103509466014089296) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 15301247016) (lf 10671579287) (lf 10671579287)) (node (lf 5973286981) (lf 1026943872825819194) (lf 5973286981) (lf 5973286981)) (node (lf 7449944113) (lf 6272586620770541846548) (lf 7449944113) (lf 7449944113)) (node (lf 105564659515403) (lf 1044943972181147718) (lf 105564659515403) (lf 105564659515403)))) (node (node (node (lf 1630343) (lf 112163071459339) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 112162669690938) (lf 102815948431523) (lf 102815948431523)) (node (lf 1794259) (lf 128658297159782) (lf 1794259) (lf 1794259)) (node (lf 3293455) (lf 1044936278686892054) (lf 3293455) (lf 3293455))) (node (node (lf 14027071633) (lf 128658296627302) (lf 14027071633) (lf 14027071633)) (node (lf 837769598262853778) (lf 1116994970222805044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12913153249393756454942) (lf 1103490771363348516) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 1071957877122252832) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 9150449837458353291292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197695665) (lf 1008918478931623990) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 7453151215494289850380) (lf 131407143526567) (lf 131407143526567)) (node (lf 85765396856843) (lf 909820588183765034) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 106113677893777) (lf 954865381221548072) (lf 106113677893777) (lf 106113677893777)) (node (lf 129206375243971) (lf 981896881838440512) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 738671706910261268) (lf 1859795) (lf 1859795)) (lf 136350985551883))) (node (node (node (lf 1206973497100812292) (lf 1008916276754251848) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390243469) (lf 981894681473007688) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161600663) (lf 1026943874973302874) (lf 14161600663) (lf 14161600663)) (node (lf 3490077) (lf 7453205266386399789082) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 128653329760284) (lf 1220629) (lf 1220629)) (node (lf 828762948696850582) (lf 128656282812468) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332690018337) (lf 1103490771766001706) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178833) (lf 7453232293481722200100) (lf 3178833) (lf 3178833))) (node (node (lf 121506840682651) (lf 9150539909450900865052) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235342531) (lf 1035953270835429430) (lf 15235342531) (lf 15235342531)) (node (lf 7047028777) (lf 7453205258689818394636) (lf 7047028777) (lf 7047028777)) (node (lf 1116978477548142603) (lf 127555697705022) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 12013838499) (lf 125357747929128) (lf 12013838499) (lf 12013838499)) (node (lf 990906280989769868) (lf 1053965470992695360) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140754200461544) (lf 828759098391920660) (lf 140754200461544) (lf 140754200461544)) (lf 119852807651339)))) (node (node (node (node (lf 1204357) (lf 1008906381418037302) (lf 1204357) (lf 1204357)) (node (lf 10846928735012546469922) (lf 1035951066443415592) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 16040714443) (lf 1026940575230410824) (lf 16040714443) (lf 16040714443)) (node (lf 17248821441) (lf 1044916484390453268) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187975) (lf 1035944469373550603) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1117012565899018330) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275482) (lf 1103509461450686476) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 7674755346455666966554) (lf 3244337) (lf 3244337))) (node (node (lf 1252030385236402194) (lf 1008892084880834588) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 102816283967642) (lf 125359358738484) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 134705744511038) (lf 15369789603) (lf 15369789603)) (node (lf 3490145) (lf 7674638259462424887334) (lf 3490145) (lf 3490145))) (node (node (lf 2214846487) (lf 123156845821992) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 1008918479200059450) (lf 15503843527) (lf 15503843527)) (node (lf 1071985919098699946) (lf 5682272796012252938260) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 15301148683) (lf 111056580591678) (lf 15301148683) (lf 15301148683)))) (node (node (node (lf 303109) (lf 981886982677020730) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 126455380754484) (lf 7046766631) (lf 7046766631)) (node (lf 1008921229322191048) (lf 1117009269511618644) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293449) (lf 6494001593950499291158) (lf 3293449) (lf 3293449))) (node (node (lf 3288473613) (lf 1035951066443415563) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 125356539822132) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 1103492969715548186) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 7674593220167616217120) (lf 3522875) (lf 3522875))) (node (node (lf 50031738724379) (lf 7822257242551085383708) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 7379562420672666271798) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 65428391780423) (lf 1103512766159634536) (lf 65428391780423) (lf 65428391780423)) (node (lf 3449251) (lf 891803990382641190) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 837769590141796392) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 1117018064396681274) (lf 7047159881) (lf 7047159881)) (node (lf 663601) (lf 6051252713483388846100) (lf 663601) (lf 663601)) (node (lf 13691617291) (lf 1044949469739286608) (lf 13691617291) (lf 13691617291)))) (node (node (node (lf 1138699) (lf 981890281211904064) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 125356809224250) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569875) (lf 1026940576035717204) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 891795195497594902) (lf 3277079) (lf 3277079))) (node (node (lf 1812111379) (lf 136355146457208) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 981890277923356724) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321435) (lf 1103512761596231716) (lf 15101321435) (lf 15101321435)) (node (lf 3293509) (lf 909815090625675296) (lf 3293509) (lf 3293509))) (node (node (lf 1286173) (lf 8265042150715703230492) (lf 1286173) (lf 1286173)) (node (lf 1153027620096901296) (lf 8265096208204882935862) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1071984270166999206) (lf 8559955859918876213260) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 837755296490422283) (lf 909828291610361904) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 864779649745649808) (lf 1116994970222805032) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 129207314768067) (lf 1117004870659801152) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040053) (lf 6494001592850987663380) (lf 2040053) (lf 2040053)) (lf 102263641554996))) (node (node (node (lf 95118293049477) (lf 1117002668079775816) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 128656283631688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14094483606) (lf 1035953273251348570) (lf 14094483606) (lf 14094483606)) (node (lf 3195173) (lf 6272640667264605274138) (lf 3195173) (lf 3195173))) (node (node (lf 3557007381) (lf 864785696924631068) (lf 3557007381) (lf 3557007381)) (node (lf 12886417590) (lf 123158993305652) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401457250336) (lf 134701986119728) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375445) (lf 7453250307880231714852) (lf 3375445) (lf 3375445))) (node (node (lf 121506572230797) (lf 9150566931048665137180) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734143692867) (lf 7379562422871689527354) (lf 46734143692867) (lf 46734143692867)) (node (lf 136904835915977) (lf 738667310608580620) (lf 136904835915977) (lf 136904835915977)) (node (lf 11543863336) (lf 909835988728627270) (lf 11543863336) (lf 11543863336))) (node (node (lf 15235080355) (lf 119860458373160) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 9150620994035402981440) (lf 5436465227) (lf 5436465227)) (node (lf 2105565) (lf 101165002375188) (lf 2105565) (lf 2105565)) (lf 15301246987))))) (node (node (node (node (node (lf 286725) (lf 136347495333899) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 981901273039798312) (lf 29139809902627) (lf 29139809902627)) (node (lf 6375989323) (lf 125358017413192) (lf 6375989323) (lf 6375989323)) (node (lf 140753864720572) (lf 81369766543380) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 7526974222789667537028) (lf 15302492171) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 15705145516) (lf 3288719403) (lf 3288719403)) (node (lf 6510288981) (lf 1035953273654001760) (lf 6510288981) (lf 6510288981)) (node (lf 3227943) (lf 747682206444732442) (lf 3227943) (lf 3227943))) (node (node (lf 46732801187861) (lf 1008900885000749084) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644571321) (lf 981901273039798324) (lf 16644571321) (lf 16644571321)) (node (lf 123709890896033) (lf 1103509463866605616) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539285) (lf 8560081973902582349860) (lf 3539285) (lf 3539285))) (node (node (lf 121506840682637) (lf 1035953269090598940) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151028807) (lf 1026926280639512634) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117020816129425608) (lf 8560036924712169029644) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 102258474024971) (lf 111063023157322) (lf 102258474024971) (lf 102258474024971)))) (node (node (node (lf 1597575) (lf 128655074705419) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 128658296324136) (lf 100617059360931) (lf 100617059360931)) (node (lf 53331750412361) (lf 8486511190180933402696) (lf 53331750412361) (lf 53331750412361)) (node (lf 3252619) (lf 6493974572352735019030) (lf 3252619) (lf 3252619))) (node (node (lf 1433739) (lf 1008926172627337306) (lf 1433739) (lf 1433739)) (node (lf 1071953480082866342) (lf 15705342124) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610245066955) (lf 134702523645972) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 6493992592248802672672) (lf 3473717) (lf 3473717))) (node (node (lf 188437) (lf 6863008536317934354460) (lf 188437) (lf 188437)) (node (lf 12953559197) (lf 15705342004) (lf 12953559197) (lf 12953559197)) (node (lf 15772442787) (lf 134706147213380) (lf 15772442787) (lf 15772442787)) (node (lf 3285391) (lf 101166210383910) (lf 3285391) (lf 3285391))) (node (node (lf 6375596059) (lf 102258474123304) (lf 6375596059) (lf 6375596059)) (node (lf 4899528773) (lf 8265096210403906191418) (lf 4899528773) (lf 4899528773)) (node (lf 16040943823) (lf 828744804740546580) (lf 16040943823) (lf 16040943823)) (node (lf 136348502523944) (lf 1044943972181000260) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 4630683653) (lf 1035930175722176523) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 954863188104085558) (lf 1400875) (lf 1400875)) (node (lf 1008921229187940496) (lf 1117012568046501978) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260685) (lf 7453250300183650320406) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 126459138850827) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 112162668757044) (lf 3959840803) (lf 3959840803)) (node (lf 14832804045) (lf 1103492970118201376) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 828759099197227040) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 9150422815860589019164) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028272) (lf 918844287360761910) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118569510) (lf 6124985642184786214924) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3219847) (lf 909818390100131878) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293661) (lf 981884780365135912) (lf 53330676293661) (lf 53330676293661)) (node (lf 127557309112518) (lf 8043681241621995257920) (lf 127557309112518) (lf 127557309112518)) (node (lf 811091) (lf 7305631310497920057364) (lf 811091) (lf 811091)) (lf 119858311290970))) (node (node (node (lf 1155211) (lf 128655745875979) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 954868685662224448) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531272257522401300) (lf 9150593983432754987092) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195163) (lf 936831191771381782) (lf 3195163) (lf 3195163))) (node (node (lf 14161191059) (lf 864776894657396764) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1116998268757737524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070927) (lf 1103490771497566246) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 8191264183819008819232) (lf 3260743) (lf 3260743))) (node (node (lf 10477894764999764770828) (lf 128656551936028) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1597507) (lf 8265123229802647207990) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 6272586616372495335436) (lf 8121032807) (lf 8121032807)) (node (lf 954848892238331932) (lf 8560181059691454447664) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 1335331) (lf 1008911876090232872) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 1053958873922830400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 7453232284685629177876) (lf 7986798647) (lf 7986798647)) (lf 109960491499572)))) (node (node (node (node (lf 548875) (lf 864791188308672523) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 128657088217128) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 8043735289215570313288) (lf 7449862223) (lf 7449862223)) (node (lf 2097374) (lf 7453376399873705295892) (lf 2097374) (lf 2097374))) (node (node (lf 253963) (lf 15705145483) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 125358554054740) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 1117019166726881382) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457321) (lf 7453250302382673575962) (lf 3457321) (lf 3457321))) (node (node (lf 85771907383428) (lf 819740897712701468) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414164371814629402) (lf 128657088217140) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214430625952) (lf 134704134553680) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3490139) (lf 8560226089090658467876) (lf 3490139) (lf 3490139))) (node (node (lf 8117288054694580748428) (lf 11543150632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229558448218178) (lf 8265042167208377647162) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131407411962027) (lf 1044936278015803404) (lf 131407411962027) (lf 131407411962027)) (node (lf 109960223064104) (lf 1044949475108126800) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 1335443) (lf 900822189384204346) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 105564659515444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 128658162909256) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3482023) (lf 7674566193072293806102) (lf 3482023) (lf 3482023))) (node (node (lf 1695879) (lf 1117012563415990362) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 837769590141796404) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867210) (lf 1103509461987557396) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408183) (lf 7453223284083444187168) (lf 3408183) (lf 3408183))) (node (node (lf 270357) (lf 8043600157037493141532) (lf 270357) (lf 270357)) (node (lf 35738356244527) (lf 136355146301492) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099005867797004452) (lf 1103509465343000646) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3482023) (lf 101166210547750) (lf 3482023) (lf 3482023))) (node (node (lf 10805829787) (lf 116553870114856) (lf 10805829787) (lf 10805829787)) (node (lf 7047028807) (lf 8265123232001670463546) (lf 7047028807) (lf 7047028807)) (node (lf 1076488969238724782) (lf 5903651739295679725588) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 100067101990966) (lf 909835982286176326) (lf 100067101990966) (lf 100067101990966)))) (node (node (node (lf 90169886736517) (lf 1116994970222805003) (lf 90169886736517) (lf 90169886736517)) (node (lf 10994520702000933650442) (lf 128655075672118) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698586323) (lf 126459139686502) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 101165136592918) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 136354743648267) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 125356808290356) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 1103478676735262756) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 909828290536620064) (lf 3473729) (lf 3473729))) (node (node (lf 120409073885339) (lf 8265006121918684200988) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171361) (lf 1053952276181876790) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777095) (lf 666609714825691148) (lf 131407277777095) (lf 131407277777095)) (node (lf 126452897726475) (lf 7453277332776530870314) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 106113677910173) (lf 128655074705448) (lf 106113677910173) (lf 106113677910173)) (node (lf 12175256455500754599946) (lf 1053952276852965440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 6125057704176870785044) (lf 2007267) (lf 2007267)) (lf 15302230027))) (node (node (node (lf 1155085) (lf 954873081225707592) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 1116998272247857216) (lf 103915460059301) (lf 103915460059301)) (node (lf 134155184283796) (lf 1053968770869805140) (lf 134155184283796) (lf 134155184283796)) (node (lf 3375389) (lf 6272613645666841002010) (lf 3375389) (lf 3375389))) (node (node (lf 12013756563) (lf 1008892084880736284) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1008916274136809524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826975) (lf 1103509463195516966) (lf 1826975) (lf 1826975)) (node (lf 3195211) (lf 8560289137286418513952) (lf 3195211) (lf 3195211))) (node (node (lf 1279039888305586188) (lf 1026937273742688284) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033746499) (lf 1026943872557383734) (lf 5033746499) (lf 5033746499)) (node (lf 66527500754985) (lf 6051252709085342334988) (lf 66527500754985) (lf 66527500754985)) (node (lf 1035913683047514123) (lf 8781695110963702595632) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 6644129827) (lf 954873077803057192) (lf 6644129827) (lf 6644129827)) (node (lf 121510062301325) (lf 1053962172457762880) (lf 121510062301325) (lf 121510062301325)) (node (lf 206716307161176) (lf 8560036929110215540756) (lf 206716307161176) (lf 206716307161176)) (lf 116553870114827)))) (node (node (node (node (lf 9518817198302440800260) (lf 954863185889493046) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 125355869642884) (lf 1035947767908483112) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040730831) (lf 1053958874459701320) (lf 16040730831) (lf 16040730831)) (node (lf 2105537) (lf 8191264177221939052564) (lf 2105537) (lf 2105537))) (node (node (lf 647215) (lf 1008922874092453972) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 125358956707930) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 1103473177566429196) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 1044936278955327514) (lf 3260715) (lf 3260715))) (node (node (lf 954848892909928580) (lf 112160655441948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103366643826842) (lf 1035947767908483124) (lf 103366643826842) (lf 103366643826842)) (node (lf 15504023779) (lf 134703730999358) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 13691617320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893181639) (lf 9150485882748046737466) (lf 13893181639) (lf 13893181639)) (node (lf 130857656139946) (lf 7674755338759085572108) (lf 130857656139946) (lf 130857656139946)) (node (lf 119855827861544) (lf 111055641018430) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 1089541) (lf 954865381221548043) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 119858310889524) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085556937) (lf 1008922878454530132) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178761) (lf 6493992586751244533782) (lf 3178761) (lf 3178761))) (node (node (lf 7600842271574581133446) (lf 125359358738443) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 954863182198259764) (lf 97318457409680) (lf 97318457409680)) (node (lf 999919527894007962) (lf 1103496267982045206) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391803) (lf 828753601639006240) (lf 3391803) (lf 3391803))) (node (node (lf 1261056276323024916) (lf 7084387479601361141788) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 34638576148511) (lf 8043618185729653817398) (lf 34638576148511) (lf 34638576148511)) (node (lf 61029942616135) (lf 1103512764549021776) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375481) (lf 909818389160509478) (lf 3375481) (lf 3375481))) (node (node (lf 14966579355) (lf 126450682724392) (lf 14966579355) (lf 14966579355)) (node (lf 7047028805) (lf 8486511182484352008250) (lf 7047028805) (lf 7047028805)) (node (lf 7449747505) (lf 828747003763834900) (lf 7449747505) (lf 7449747505)) (node (lf 109962706608200) (lf 936859779073704010) (lf 109962706608200) (lf 109962706608200)))) (node (node (node (lf 335889) (lf 954868683179196480) (lf 335889) (lf 335889)) (node (lf 129204227498147) (lf 954865387127341114) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728707) (lf 1117019165116268646) (lf 1728707) (lf 1728707)) (node (lf 3326223) (lf 909809593067487254) (lf 3326223) (lf 3326223))) (node (node (lf 14027202705) (lf 1117019159478976523) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856932) (lf 900825483422728244) (lf 169328347856932) (lf 169328347856932)) (node (lf 1576312652513886238) (lf 1103496268921569316) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3178821) (lf 909815090625626144) (lf 3178821) (lf 3178821))) (node (node (lf 8043618172539944263818) (lf 918844285615931420) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197695649) (lf 125358017265718) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 7674512144379207122956) (lf 127008828350631) (lf 127008828350631)) (node (lf 85771235524636) (lf 909820589123387434) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 123705863938193) (lf 981886979388424232) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314784459) (lf 1008918479602712640) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859763) (lf 7453223277486374420500) (lf 1859763) (lf 1859763)) (lf 136350985707640))) (node (node (node (lf 95118293082253) (lf 1008916274136809483) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 1008916279237279816) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966907031) (lf 8486511200076538052698) (lf 14966907031) (lf 14966907031)) (node (lf 3522845) (lf 720660608680460314) (lf 3522845) (lf 3522845))) (node (node (lf 1946329107) (lf 1116978477548240924) (lf 1946329107) (lf 1946329107)) (node (lf 101167352037526) (lf 1117002666804314164) (lf 101167352037526) (lf 101167352037526)) (node (lf 53332689952801) (lf 1103492970789290026) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211601) (lf 7674593222366639472676) (lf 3211601) (lf 3211601))) (node (node (lf 86322065875085) (lf 8265123215508996046876) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1117018064128245814) (lf 14161633475) (lf 14161633475)) (node (lf 66527500509225) (lf 7674566187574735667212) (lf 66527500509225) (lf 66527500509225)) (node (lf 1116978478823964700) (lf 108863999754308) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 15235063971) (lf 128656282812456) (lf 15235063971) (lf 15235063971)) (node (lf 120960038027404) (lf 9150593972437638709312) (lf 120960038027404) (lf 120960038027404)) (node (lf 140754200461496) (lf 7453277320681902964756) (lf 140754200461496) (lf 140754200461496)) (lf 119856096297012)))) (node (node (node (node (lf 1335429) (lf 125356539822091) (lf 1335429) (lf 1335429)) (node (lf 10847144907794660253730) (lf 128657893621800) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14966972615) (lf 8486484168583169130568) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 5903651740395191353366) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 128657088217099) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 125359359361120) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224209946) (lf 1103512759985618956) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 909811793030365210) (lf 3309873) (lf 3309873))) (node (node (lf 12282159251) (lf 125354794975260) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 1035951066443415604) (lf 12953559227) (lf 12953559227)) (node (lf 15772475619) (lf 134703462531140) (lf 15772475619) (lf 15772475619)) (node (lf 3514795) (lf 792724799788285990) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 15302230056) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 125358017298490) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 5903633724897170210836) (lf 1957999) (lf 1957999)) (node (lf 15301959720) (lf 999910174259494974) (lf 15301959720) (lf 15301959720)))) (node (node (node (lf 565253) (lf 1008908580172857402) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 15704883252) (lf 3288670245) (lf 3288670245)) (node (lf 8265082710607389065360) (lf 1008926176989413466) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217))) (node (node (lf 5435957261) (lf 128657893941344) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1035927976698888244) (lf 3691421747) (lf 3691421747)) (node (lf 14832853149) (lf 1103472079396962336) (lf 14832853149) (lf 14832853149)) (node (lf 3211583) (lf 747685504979615776) (lf 3211583) (lf 3211583))) (node (node (lf 50031738740763) (lf 8043618171436002656284) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893667069982) (lf 7822284278442500816950) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 5534689831825006821388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473785) (lf 936839987327434790) (lf 3473785) (lf 3473785))) (node (node (lf 53330676293663) (lf 864791188308672552) (lf 53330676293663) (lf 53330676293663)) (node (lf 128107132035271) (lf 9150620990736868098106) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047094321) (lf 6125039689778361270292) (lf 7047094321) (lf 7047094321)) (lf 13691617419))) (node (node (node (lf 106507) (lf 1008911878707740736) (lf 106507) (lf 106507)) (node (lf 129205167022243) (lf 128655344107578) (lf 129205167022243) (lf 129205167022243)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 7674755344256643710998) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 94568469299228) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1008911876090232884) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 1103475378334548006) (lf 15101321435) (lf 15101321435)) (node (lf 3342661) (lf 7453376406470775062560) (lf 3342661) (lf 3342661))) (node (node (lf 18143888236565) (lf 1026930676672823324) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620096901280) (lf 1026937275487518774) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1044962122311188646) (lf 8781316788803793485836) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 837755301926486044) (lf 101166881636400) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 1008894837821505680) (lf 900825483422728232) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8043708269824413548682) (lf 8043735284817523802176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 828753600833699860) (lf 2007269) (lf 2007269)) (lf 102258474123275))) (node (node (node (lf 112710479093893) (lf 116561923858516) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580123788) (lf 1117002670294368328) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14899789974) (lf 128658163056730) (lf 14899789974) (lf 14899789974)) (node (lf 3227941) (lf 828753601236353050) (lf 3227941) (lf 3227941))) (node (node (lf 5704491029) (lf 900814493943660572) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261814) (lf 15302492212) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738332016672) (lf 1103490772168654896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391829) (lf 828759099465662500) (lf 3391829) (lf 3391829))) (node (node (lf 88521223348365) (lf 1026943870812553244) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953868501719538221060) (lf 918839889582620730) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136904835899593) (lf 828753600296828940) (lf 136904835899593) (lf 136904835899593)) (node (lf 9060122664) (lf 936857586492899398) (lf 9060122664) (lf 9060122664))) (node (node (lf 12013887651) (lf 123158993305640) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 1117021363334217792) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 909828289731313684) (lf 2105533) (lf 2105533)) (lf 15301959732))))) (node (node (node (node (node (lf 548869) (lf 136348770959412) (lf 548869) (lf 548869)) (node (lf 10773132748219717271556) (lf 1008922871206674472) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7449731147) (lf 1035940077903855688) (lf 7449731147) (lf 7449731147)) (node (lf 17248936159) (lf 1044916484390240276) (lf 17248936159) (lf 17248936159))) (node (node (lf 139275) (lf 15302492299) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 136353133461624) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 1117018066946818144) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 828755800259641370) (lf 3260711) (lf 3260711))) (node (node (lf 46732801122309) (lf 125355869569052) (lf 46732801122309) (lf 46732801122309)) (node (lf 1531963) (lf 1008922871206674484) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 1103512762401538096) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359067) (lf 1044936279626416164) (lf 3359067) (lf 3359067))) (node (node (lf 103914386137229) (lf 1117018062383415324) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630151012419) (lf 9150449853951027707962) (lf 56630151012419) (lf 56630151012419)) (node (lf 136355080093896) (lf 7453250294686092181516) (lf 136355080093896) (lf 136355080093896)) (node (lf 102263909990440) (lf 999910180299456586) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 1204363) (lf 128655075401782) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 136355146301480) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510223439) (lf 1053965471529566280) (lf 6510223439) (lf 6510223439)) (node (lf 3318163) (lf 828750302432985110) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 125358956036107) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 136354744074360) (lf 1450033) (lf 1450033)) (node (lf 122610245066907) (lf 1103490770289606676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 828752502127362080) (lf 3506485) (lf 3506485))) (node (node (lf 5972877333) (lf 7084369465202851627036) (lf 5972877333) (lf 5972877333)) (node (lf 12684992669) (lf 136354743648308) (lf 12684992669) (lf 12684992669)) (node (lf 8634112179769926238370) (lf 1103496271203270726) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309935) (lf 891813892429758502) (lf 3309935) (lf 3309935))) (node (node (lf 4228112407) (lf 105557411659816) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 1026937275755954234) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943791) (lf 675621312126959636) (lf 16040943791) (lf 16040943791)) (node (lf 11543150603) (lf 114355115524164) (lf 11543150603) (lf 11543150603)))) (node (node (node (lf 10000375941) (lf 128655343173643) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 981884785868357686) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 125359359623264) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 7453277321781414592534) (lf 3293453) (lf 3293453))) (node (node (lf 5436088337) (lf 126459139154022) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 954865381221548084) (lf 3959840787) (lf 3959840787)) (node (lf 14832803997) (lf 134700912541728) (lf 14832803997) (lf 14832803997)) (node (lf 3375425) (lf 7453277327278972731424) (lf 3375425) (lf 3375425))) (node (node (lf 120407194837147) (lf 7379562406379015110684) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028256) (lf 7822320307239519846454) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777123) (lf 6272559594774731063308) (lf 131407277777123) (lf 131407277777123)) (node (lf 3416479) (lf 8191264187117543702566) (lf 3416479) (lf 3416479))) (node (node (lf 6510092321) (lf 1008906378532012072) (lf 6510092321) (lf 6510092321)) (node (lf 15570960585) (lf 8265042170506912530496) (lf 15570960585) (lf 15570960585)) (node (lf 811059) (lf 7453205263087864905748) (lf 811059) (lf 811059)) (lf 123156846141536))) (node (node (node (lf 1269899) (lf 1116998269764829248) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 981890283426496576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184283858) (lf 1035953272848695380) (lf 134155184283858) (lf 134155184283858)) (node (lf 3244315) (lf 1044917583902081046) (lf 3244315) (lf 3244315))) (node (node (lf 10403111059) (lf 900805692213231644) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 112163608395828) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 1103492970520854566) (lf 1827035) (lf 1827035)) (node (lf 3293511) (lf 8781559994178788212768) (lf 3293511) (lf 3293511))) (node (node (lf 1279039888305635348) (lf 1117004868243882012) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4765294659) (lf 1026940574022451254) (lf 4765294659) (lf 4765294659)) (node (lf 7047274569) (lf 828747003226963980) (lf 7047274569) (lf 7047274569)) (node (lf 981870486713761803) (lf 909823887658270768) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 2617548835) (lf 1035933474257109032) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301387) (lf 9150539929242110165056) (lf 121510062301387) (lf 121510062301387)) (node (lf 2039929) (lf 7674593213570546450452) (lf 2039929) (lf 2039929)) (lf 13691314228)))) (node (node (node (node (lf 286739) (lf 900819990092513334) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 1117009263874179112) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 8265096218100487585864) (lf 14027448523) (lf 14027448523)) (node (lf 1949918) (lf 891794095985967124) (lf 1949918) (lf 1949918))) (node (node (lf 385035) (lf 136353133035531) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 128657088938068) (lf 4228243499) (lf 4228243499)) (node (lf 6510288969) (lf 136355147186296) (lf 6510288969) (lf 6510288969)) (node (lf 3162411) (lf 7674611231267590848538) (lf 3162411) (lf 3162411))) (node (node (lf 954848892909928580) (lf 837755296490618908) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 1117009263874179124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 16443179096) (lf 1859683) (lf 1859683)) (node (lf 3539291) (lf 1044925280483475492) (lf 3539291) (lf 3539291))) (node (node (lf 8117414157133615939732) (lf 100067101294632) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1468229558850879559) (lf 1026930678686089274) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 131407411765419) (lf 909804095509348364) (lf 131407411765419) (lf 131407411765419)) (node (lf 109960491499560) (lf 127555697705048) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 1597587) (lf 112162668757003) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 109962706092084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912858317001) (lf 1117018065336205384) (lf 114912858317001) (lf 114912858317001)) (node (lf 3514795) (lf 720658409657204758) (lf 3514795) (lf 3514795))) (node (node (lf 1433759) (lf 1117012562409111563) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 864791188308672564) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253867162) (lf 1103512760522489876) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424567) (lf 7674584212968361459744) (lf 3424567) (lf 3424567))) (node (node (lf 5972959253) (lf 1026920781068025884) (lf 5972959253) (lf 5972959253)) (node (lf 35738356244511) (lf 7379535399074901999670) (lf 35738356244511) (lf 35738356244511)) (node (lf 134155788370084) (lf 1103512763877933126) (lf 134155788370084) (lf 134155788370084)) (node (lf 3359091) (lf 999900283486847014) (lf 3359091) (lf 3359091))) (node (node (lf 10805829783) (lf 119852807651368) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 1026940574290886714) (lf 48933703852101) (lf 48933703852101)) (node (lf 909361) (lf 6051225691885624573972) (lf 909361) (lf 909361)) (node (lf 102266124582923) (lf 936857580050448454) (lf 102266124582923) (lf 102266124582923)))) (node (node (node (lf 1237127) (lf 900825487650652224) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 1116992774689718326) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916739) (lf 15705342156) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 909828289865531414) (lf 3244303) (lf 3244303))) (node (node (lf 14026940557) (lf 136354743804024) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 1035930175722176564) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034767) (lf 134702523777060) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506497) (lf 101165807894560) (lf 3506497) (lf 3506497))) (node (node (lf 120409073868947) (lf 1026926278626246684) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557105825) (lf 9150485880549023481910) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 666609715228344332) (lf 131407277777063) (lf 131407277777063)) (node (lf 94568469200907) (lf 909828291207708714) (lf 94568469200907) (lf 94568469200907))) (node (node (lf 123705863954589) (lf 1116992771199516712) (lf 123705863954589) (lf 123705863954589)) (node (lf 129206509478091) (lf 9150485886046581620800) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007251) (lf 6272631656766815633428) (lf 2007251) (lf 2007251)) (lf 126455380754443))) (node (node (node (lf 9887580933094851559428) (lf 954873077803057163) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 112163609215048) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967005383) (lf 9150621005030519259220) (lf 14967005383) (lf 14967005383)) (node (lf 3391773) (lf 828750302701420570) (lf 3391773) (lf 3391773))) (node (node (lf 14161240211) (lf 125354794876956) (lf 14161240211) (lf 14161240211)) (node (lf 101167352135846) (lf 125357747929140) (lf 101167352135846) (lf 101167352135846)) (node (lf 1843297) (lf 1103512761730449446) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 6494001601647080685604) (lf 3244363) (lf 3244363))) (node (node (lf 88521223397525) (lf 8486457122796149047324) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 8486511180285328752694) (lf 13624729795) (lf 13624729795)) (node (lf 8121032777) (lf 6125039685380314759180) (lf 8121032777) (lf 8121032777)) (node (lf 128653329661963) (lf 111063023042622) (lf 128653329661963) (lf 128653329661963))) (node (node (lf 11208532131) (lf 981894675969933352) (lf 11208532131) (lf 11208532131)) (node (lf 120960239378634) (lf 9150566950839874437184) (lf 120960239378634) (lf 120960239378634)) (node (lf 206716307046488) (lf 7453250299084138692628) (lf 206716307046488) (lf 206716307046488)) (lf 116557561364532)))) (node (node (node (node (lf 1106053) (lf 981884783653765174) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1117012562409111592) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 9150539933640156676168) (lf 13893198023) (lf 13893198023)) (node (lf 17249018081) (lf 8781559987581718446100) (lf 17249018081) (lf 17249018081))) (node (node (lf 9961593105864873607178) (lf 125358553333771) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449600047) (lf 1035947772606201946) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 1103475376589717516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 909811792090742810) (lf 3309867) (lf 3309867))) (node (node (lf 116558702747780) (lf 954848888547082268) (lf 116558702747780) (lf 116558702747780)) (node (lf 103366643761306) (lf 128657490919476) (lf 103366643761306) (lf 103366643761306)) (node (lf 15772459235) (lf 134704133701694) (lf 15772459235) (lf 15772459235)) (node (lf 3408225) (lf 7305703377987562766374) (lf 3408225) (lf 3408225))) (node (node (lf 1302559) (lf 116559775957032) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 954875283671515194) (lf 15503794375) (lf 15503794375)) (node (lf 130857655943338) (lf 909804096448970764) (lf 130857655943338) (lf 130857655943338)) (node (lf 123154362794024) (lf 108857557303358) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 106501) (lf 954865384912748602) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 123156845822004) (lf 2751782949) (lf 2751782949)) (node (lf 114912724066449) (lf 125358554316884) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211529) (lf 7674584207470803320854) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 125359359090784) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 981884780365135924) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101305051) (lf 1103509462121775126) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 747685503637438496) (lf 3440955) (lf 3440955))) (node (node (lf 1269787) (lf 7379535384781250838556) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 8264979114614571089974) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616103) (lf 134705744511064) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408249) (lf 91265371193382) (lf 3408249) (lf 3408249))) (node (node (lf 14966579351) (lf 15703900200) (lf 14966579351) (lf 14966579351)) (node (lf 5973352521) (lf 1053965470590042170) (lf 5973352521) (lf 5973352521)) (node (lf 860241) (lf 7453178241490100633620) (lf 860241) (lf 860241)) (node (lf 109962706092043) (lf 999910174259609674) (lf 109962706092043) (lf 109962706092043)))) (node (node (node (lf 598057) (lf 954868679756480523) (lf 598057) (lf 598057)) (node (lf 129205167038635) (lf 981886984891613242) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728659) (lf 136355146989688) (lf 1728659) (lf 1728659)) (node (lf 3211543) (lf 82469278171158) (lf 3211543) (lf 3211543))) (node (node (lf 936845490254913676) (lf 1117019160754192486) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 169328347856916) (lf 112163071459380) (lf 169328347856916) (lf 169328347856916)) (node (lf 1576312652513787934) (lf 134701180977188) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195205) (lf 87966836310048) (lf 3195205) (lf 3195205))) (node (node (lf 8043618171440365453450) (lf 7822320292945868685340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197630113) (lf 128656552149046) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143297191) (lf 666609716570521612) (lf 131407143297191) (lf 131407143297191)) (node (lf 819740903416971292) (lf 8560199070791429079082) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 123708011454621) (lf 1008908577555300392) (lf 123708011454621) (lf 123708011454621)) (node (lf 129206509461699) (lf 125358017347648) (lf 129206509461699) (lf 129206509461699)) (node (lf 1728691) (lf 7674584206371291693076) (lf 1728691) (lf 1728691)) (lf 100059182432267))) (node (node (node (lf 112710479126669) (lf 125357747929099) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 125357748748360) (lf 103915460010125) (lf 103915460010125)) (node (lf 14899888326) (lf 1053965472737525850) (lf 14899888326) (lf 14899888326)) (node (lf 3277089) (lf 7453223280784909303834) (lf 3277089) (lf 3277089))) (node (node (lf 46731190509587) (lf 94568469397532) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617260679318) (lf 116561923440692) (lf 100617260679318) (lf 100617260679318)) (node (lf 1585320401457315920) (lf 134702523875376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244369) (lf 747687704002871332) (lf 3244369) (lf 3244369))) (node (node (lf 121506572230805) (lf 1026940572277620764) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 9150620988537844842550) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 7453223273088327909388) (lf 136904835916005) (lf 136904835916005)) (node (lf 11543830568) (lf 114361557975108) (lf 11543830568) (lf 11543830568))) (node (node (lf 11476983971) (lf 1117002666804314152) (lf 11476983971) (lf 11476983971)) (node (lf 120960239378572) (lf 128658162843712) (lf 120960239378572) (lf 120960239378572)) (node (lf 1153058410180968632) (lf 7674638249566820237332) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 123154362794036)))) (node (node (node (node (lf 1597573) (lf 125356540518454) (lf 1597573) (lf 1597573)) (node (lf 10847144912192706764834) (lf 126459138850856) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 16040714439) (lf 1053962172994633800) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 693636810148102166) (lf 3187075) (lf 3187075))) (node (node (lf 1433745) (lf 1117009264881107028) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1035951071141085280) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 1103473178103300116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375413) (lf 8191264180520473935898) (lf 3375413) (lf 3375413))) (node (node (lf 12282224791) (lf 1035913683047710748) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 128657893621812) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 134704133701700) (lf 15504007363) (lf 15504007363)) (node (lf 3539297) (lf 8560081975002093977638) (lf 3539297) (lf 3539297))) (node (node (lf 6375612447) (lf 15704883240) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 128656552181818) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 6124994653782087483412) (lf 7449927759) (lf 7449927759)) (node (lf 126452897726504) (lf 127550328864830) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 2483134469) (lf 1008908580441292858) (lf 2483134469) (lf 2483134469)) (node (lf 7046766629) (lf 136350985551924) (lf 7046766629) (lf 7046766629)) (node (lf 941365585509941392) (lf 125358956970074) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178765) (lf 7453232285785140805654) (lf 3178765) (lf 3178765))) (node (node (lf 270353) (lf 128657893621771) (lf 270353) (lf 270353)) (node (lf 3959857203) (lf 1116992771199516724) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 1103473178908606496) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 8191102054232423186464) (lf 3244351) (lf 3244351))) (node (node (lf 85231410240267290920763402) (lf 8264979100320919928860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 8043645207327418089526) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798918) (lf 5682263784414951669772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506553) (lf 91265371242534) (lf 3506553) (lf 3506553))) (node (node (lf 4362346525) (lf 900819985864507432) (lf 4362346525) (lf 4362346525)) (node (lf 13960290502) (lf 1117021362931564602) (lf 13960290502) (lf 13960290502)) (node (lf 1657385142991847472) (lf 6272613642368306118676) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 116559775957003))) (node (node (node (lf 221195) (lf 1008911876090232843) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 1116994973712973882) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972254741) (lf 1026943874570649684) (lf 48933972254741) (lf 48933972254741)) (node (lf 3424537) (lf 909809594007109654) (lf 3424537) (lf 3424537))) (node (node (lf 10134659219) (lf 85765396955164) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 125357210992692) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843423) (lf 1103478676869480486) (lf 1843423) (lf 1843423)) (node (lf 3162439) (lf 891800693055733792) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236557) (lf 1053952274437046300) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620096835744) (lf 8486457137089800208438) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1071984270166769830) (lf 7453160222693544607756) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 112160655245323) (lf 1044936280431722544) (lf 112160655245323) (lf 112160655245323))) (node (node (lf 1008911880453079196) (lf 112163071459368) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8634004080183119200394) (lf 8265096213702441074752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007253) (lf 747678906165018644) (lf 2007253) (lf 2007253)) (lf 102263909990452))) (node (node (node (lf 112711552835717) (lf 116561923440651) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 119860459044954) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122059885166742) (lf 1117018066544164954) (lf 122059885166742) (lf 122059885166742)) (node (lf 3309861) (lf 747682205102555162) (lf 3309861) (lf 3309861))) (node (node (lf 5704687637) (lf 112161730035740) (lf 5704687637) (lf 5704687637)) (node (lf 136352328261814) (lf 126457528238132) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401054597152) (lf 1103492971191943216) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424597) (lf 7453277329477995986980) (lf 3424597) (lf 3424597))) (node (node (lf 103914654638229) (lf 8486511165991677591580) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459205866317692932) (lf 7822284280641524072506) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1117020816129425608) (lf 7453232280287582666764) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 9328558120) (lf 1044943977549987910) (lf 9328558120) (lf 9328558120))) (node (node (lf 15235113123) (lf 15302492200) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 954875284611039304) (lf 6376005711) (lf 6376005711)) (node (lf 2007261) (lf 101165002588180) (lf 2007261) (lf 2007261)) (lf 126450682724363))))))
set_option maxRecDepth 524288 in
private def p30774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c602f815b02fa04fc06d8da89cb3030472c803d00b20ecc72f50d3808e04321b0c29306c23a44746906b8472018483543618526017c0d1912b061207ac12686930d221ccc3a286850d7a4154869836106820bea896d12d1c7d44be144833aa25b04ac7a2512b9c8a44a60958f54a15f42bc1265127863e0c5a892c5fd0c1942be85786688d871c5436151238bf6180c1ad51218526068c1849055067e1a1439986be86c308e47ad435986c217f41ac511f9e52447616f8e4e8de31b14378511b8c7e198e3a18662a233017405d803f00dd19f6399867d0411445e13f9115819a0ada889c051035e0bac0905111835e02d2887c1ef042519461cb847a89a7025c32887250e26134a849d09304993f4e0348fd2a21b10742b0510b8ca2025a884c0d5082202d2883c0d5220b104c05a46298c5201ca371c29d056d193e04b864f0e661b8c87051038dbe18d2880c0630c4e438a87fc6d30da20d2287ec36d079943ee1469054a1f3035487b46ed8e8a1bb287bc069053202d21f0c06b07c1192e04b864b0e8618d402c8005042943d606881dca1e7001c1c443e580d60f92878c051053602d2877c3b1085943b605090eb81660ad2874c0970c9e1ccc3719076a1a3434419d50e7806e01ca872c0a1056d435e060840321ad438e1fd836d07520e2a86fd0df012d43861d4838ea1bf193c86ed08b00b1195632a8096a1b7027486cc0af0569435e12083ad0c4943563258096842b085410e47318e8e1cc42e550d386120cda868c341056d1b0639286c0a19f0274866c0af056d417632c86668c43005404b905d0c41432e38a8696a0cb01a483250c98166110a862c1a300be431236cc7330db1431e0f8827c8dd31b1437450c5866e04fc861c6c30e2a19aa314c629012d4306024826f217f07c410750bd8c9a025a7f1c097085a3f8c32550bba1420d2285cc0cd0561091e18482468e57014439550b780c2091a85ac2430d1a1cf2859c0e1032942c6068835121451ad63a386b4a15f1c9434a50ad81a20ada855c6f90d8a1922854c06f214f1a5c38a8646a14b033413982b0a1470a6c15b508580ca03341399084a1431ce4365509f81f603fc4b846a58d4a1a36396868ca08f112424590468c5f18bc381472b85361caa384c7470e1140e615483448d6740e435947398e761ce2329c653012d1bf63a386fca13b0afc16b506b83d641ac82a509b868a18ce31986b2a1330afc16a50538196414a84bc415016942561249093812e417434850918e861a3a847c1eb0a7a088a846c7330d09422e3998638a1131d243595087a07e17aa320c7450c8142160248082a10701840f5907920d7092434186898e8a1a42314c64b0e8618fa313c6e9012e18a432a461f8d021a2430f86270c6a1b9c83550818c9e025a312c0970c96193c30f86250c6a1b8c835d06b00b141fe04b838b0c9e41f639986e2a0f71a2438a86e6a0f307ac10e50778a7a0db41c8507580de0aac32090738e8a1a62838c06b20df103c05a46598e661962836c0970c9e189432c811a8d3b189c34e506b800e0e2a829c06502fa414a834c7250cd1416682c8680a0cf1d0c34046658e8a1992832c1f104cd1b7e3a186dea0c7025c32790618c4a1b8c1c4505f812e199482ec7450c9905560338154a0b7037c09050598e8618d27f9c06b1fe5415e3138688842b1a2404b86270ca50846108801d042905660338158a0ab07ac10d415981ce0562829c04701051cae0f7822a8c5b18b43955051803e00c4107504f80ce0562826c38108f5404624684290ade4042358c5df098a119a318c6310d6140c681886b28beb177c2fa504b83f207ec2ec5019864a132480c50498bb615ec2f9504788c61c0c2f6862f8c5e1cfa822c1c109f1410e03b83f6a08304ec0b35025a04a1aca81fc7370d431d1c350462b8e7218ac3658344a07b176c30c82f90be91b1e7fa80328c6718cc363503b838e0d1a81cc6330d8e0d1a81bc34705c640d636386ab8e921aaa819c2191e9140c63a4869ea05f19c437fc73b0dfd1c1e38387490cd940b607685d8a0571c3438e86b8a0531d2438350278e0e40963a48734a047075c2865021862a0c5c1678260a03f19c4351c73b0d454076016802f0a4d406e0ff82a104c140660e980770321405e1928604a02b0a7c130501389760f541f750118bd2403e27b84458e721cec38c443b88760284222452b8bba14aa0f9c1f303e20c62136c1f104da097a806c47508de03c2805c5fb0c0612fc1ad81dea013038c0864fe186de3f82803c06b082e0dbc1f2500598a215946265003821a00b41095001863e0c627ffc6151ffb0c8c3024ffb814202c40ee465b8e4a196a7fcc39d0a9217627fbc0a7015a00ca7fac1f303ea17627f9c41907c93fc626083f29fdf174c23c45f78c3217da7f6c1af03b91c463a187109fd7037c08741e389820fda0efc1e3013a077a5c3ca6d063e2e1a7f4c5db0be93f9e281841308853f960688351056d3f8e3a186f29fc301ac20b83dc9fbf141c28286048a0306c40ed81dd0c3614043024fdd8bc612442f64fdb8b9e3f662648fd7864e18127eac4c90c093f4e15082629fa307dc12f4fcf8b9e3f3626086049f970394077818e9f9303bc0a94fc78aea12342f74fc58bc617b27e1c44f08a200ca7e0c2c306560c2a7dfc1f7053e08ca7dec2190485) (ReplayFast.packedGroup 6 0x1c26fac15b02c236246f74d938d0e196c08d4d8981be18e267fd08d21f517de323806f05ba36247b08e911e9a33fc147830903d642dc3498695211a41a4360821b0c9a08dc11d8f5b06823bfc7b480491b263b1c2fb8df50252391c06f8113021a0c1426381870be218126c9c2dd1e9a07ac7b0828f1d220c2485b8693211a086c11b8eff00923d6c67f8e3f035e0ba46c9831b1bea036c6544e3f83463d34184828f03d642dc34986590e76391a6c4c06f0e923b0c6c48cf5035e1a3c6c9c04702fa44f26c4ce45024a37bc0be90d3059a0bda3a4c647050e01bc16e906a8e8f42dc34486bc8e8b04c474e474381b61c92340d07b0715191e7408f351e263c64184828f0d0235fc05d8e592196191c389473b81ba046a361c1e90e751a067408f3503463c4c14783091e3201bc16e86c31d720d0c19b86810d791b0e74086c31c7e06bc0d183090e8a1d0c0be8de48e873a0418481a30d8638fc0d787430e8b032c14781db1cb20d0434a86c1066d1d0e74080db01961b0c71f81a3051e0c240ad9135218919760d5865c8e770a3c89b473380ba41d2314c05d0c511cbe0298ff88e5b018c86b472788064402392c28f2151091e03082468e47030c877472180c643f226cc40d09b11c76263900a8e37012c801471580a64422389c05d21cd1c3614690828e07012c107413f80be04fa039c05d00e5092603082488283017c0a0414380be050a1e5c063079501c602e8070879b018c1e646af8e761aba32fc73b0cbd19be3a3866e802b1ccc00a46eb8e86435230ec7430c391b4e3a186ea8da31b4c36846bb8da61aea354c6d30d5119d636986748cc31b4c33046f98e3a1c6a36ec71d0e191b5e38e87028ce71c7433946c58e5a1c8a2e5c7490b951a663a487208d2f1b1437c46918d8a1b72342c7150e4d19fe38a867e8cf71c9438946778e4a19da334c7450dad188e3a2867a8b971cbc2e540158c46005230ec61d0029193618481a3051e0cda31cc04b021917de0cc91448be701a480d453180d24052297c04b201109b6034826c8a5b176c2fb446d81a63f9a1eec06b07b908ae028822a87bf01ac1ef43e380d60f8a119c051046508be028822e845b0144116423180a208c2133c06904cd097e034825e84c301a4130426380d2098a235c0691fa10996034826488d3176c2f9439d80a60e72090c04f0241021603280848107019404144678bba14c21c3c5dd0a590e0e2ee852e86c3177c23643358bbe11a2198c5df08cd09362ef846a831b019c7e4415380ce054a0a8c06702a1055e033815681eb01447df40c58c261812037c36100de3cd47b080f51daa3a5c7a9805f018a0632125c1331f35063611c81eb050e092434987330c723e5474f8f9a81eb451c04bce0302623e6a037c361066a01bc7488f191e9a362402f81a305260c240f5824d0d2e1c54335818d22763d9a037c28900de025c7408d691d1a39cc11c805d03d6092483990ae812f025c761805f05120c240f5824d0d2e1c5432380c100be439c6b981331b2d025e02f82891e263ae46bf83090182057c01b824a80df44bc8a381af0512013c03080971b6e3a046b4803903d6030411c82490d261a4434b87330e8a1c5434286990c8e4154155806f01ea0cc4090802f0705025e8a381af0512013c0d183090cd204841448061061207ac12686910e8a193434987330d0a18e431181a3005e036485480c10472025c83c83f90a6645240b08039002a01641c3839f073a364a8a4c53307f2354c01b801500b20e1c1cf839d1c1919a60308d7f1bca036c0b08668a28f06bc82dc04f20b50cd61b083351d223c647a6829303d63d547b3cec702663d9a8a2c05f01b6057409f4f55809e06bc090801b01b203a406f831b19510cd61b08335225e3b0e7aa8ec2a283148c0194f5582663d52152c5a7054944be0d7804f0242037c347cdef067704c47aa4335866a0cec3478edb9ce604cc74e468f83d601841448309049a1a4c34887330e8a18e435e80c104721a3c1a18ee31db63a7e01e83b300b11a3e0d1912e86770a247408eb903460c241a1833b0d031d143488e5886771af419d433586c245040f581af0512013c090801b005e036407480df063632a46db80c1047200e48a281eb00c206ac74f84751d323a741d580590c6a1d0c340868f20aa0cd41265145807208e406081eb00c20a240278249070707ac03086930d221ccc3a286230c721a14326801500b241e404b8383073e14cc1fc839d1d3144f606580650106076c89e832304f132a60658065061242a40ad8085010607740ed861b09820c8c30285df0b9a32a42cc9143a13e2b428a0c361035e013c09080df227e379289ac1af00c20d0489a81daa27f04c47a2513d81960194042808303ba076c13b861b1f9944ee02781af0241063602f80d901be04fc0b08df483170634301818a8cfb19f4349513981b2037c854913902be05746a951399ae605846e3513780c20c2412686970e2a191c854800300dd42be14480c506860aaa854c06103460c24857813ea0e741cc348424ba152092a89ac15b0cd319a409f436186c239540958f9aa2670084017839c86c30d848964e5980c2092a334c6690e4a1a5412546c381ba068c18482890cbb046c32e86c3067d0d86149836105be38847238e4500be08e418481eb049a1a4c39986391cb1)) (q (ReplayFast.packedGroup 6 0x13b432c4ca98a4a450232cd101051a07ac32c8475195204cc7cd8fad2126141c2058fb9053a4552654d10101aa0a340f58ed51dba424c283840b0e8f1b8c773424b8e660a340f580612202092c32c81b719ce07ac849874702663ed41ff8fb68cb3440468a8e5f03d60a3418490b70d2619646548e2a849744046d480df02420b741258743851a07ac18487428497092c76a4da99cbe3b8a68aced50252395265dc0af22a91cce399812d1fcd1d1e77083ff1dc91cce7098dc68a0f0d040278309212642dc1fc86950d82193416e8121004e006c06c91390e4a03340ad80b5055a020a0cbc06f032e1d146db912b0a0e06bc710812b1d39141e7498cbb01a2076c204c1e1030205fc779419780de09cc2048733032e034486680d103c2140c283860c832f01bc139840901a21ccc3a38da9032e06bc0d88d151edd36a60ed815b1ede07ac0d190930e4a03747c18f431c9e0ffc23a8f868e8f0a340f580610e8e065c0d781b11a2a339e7cc8ce71f39345614681eb0612424c85b86930cb23984654c0dd05be046a3a3c0d103b607840ad818102fe1d1c68a8ef28e8f034414681eb0612068c8498725216e037434a86c10dc60a3488f8e5d0802398a399c28d03d60d443a38f6e8a0b03440be8047010a045c26285df22cd10262048dfd035e375439980d1051a07ac7b783090346424c85b83f90d2a41a42828e11212a44d2282c1eb195244d2204c73306a203440f58e111b52076c0f084090a0a01948af4da9835e06c47e4828d1c0636a479a8e148813384406881db03c21c540ad85031c2e380c70a8e0d034610248494e1181a202bc14e81db03c2056c2818e111c2f036c09887251f3538467018e171c2a068c20690929bfb375472747338e6607ac7b7913503d60a343998f6f061242dc34a9069034637540688ca91bfa02bc0d790d1226242126fec7331ede32a40f580d103b6056c8884ca983d60a3418490b70d2a1b040d18341069e0cdc18b82dd223a37f40d7812101b6006c6544dd5824a37f2399c28d03d637543998e0320e6363a399c35101a238448a281af1aee07840ad84c3226e1cca708c1251ed137561a880d11c22006c01a80491baa3e647018f091f2a049411b83b11caa01640d781210c6a0b7483390fa9bab0a340f583090346434485b80af0d261a540ed908d20d2056c7bd813f2262036c7aa82371ba938461a880d1051a07ac70890a5012e434614681eb0612068c84990b707f21a4c34a908d20d23dec84a81af0362398672e83ff1cc1425603281db016a013c8984f7b824a0b7c6ea823721f5384606880af053a076c0c18317012e068c8498ca901b638442008e169e8f131c3024f4581aa43427a1cf6f1f063dec1fe90929e6b0c2432ec0dd05be1972779c3051d8f185c302474786121d1c87e4d7f89be1422673c3ff21291cce392873301b63b1c6a9427384e63ae40998f4486e30dcc1b885d884e7339c0378273018602e47a18d7f227e45a46f2427384e63ca2331c6e9071109ce037913f1bca3a041398d7f006e3bcc0ad86631e693bce0688d77225909ce1a880d119ce414c0be827504e614040ed81df1e6a3f7c7798f47032e3d0c0f483ff212701841478309212545ae82c821ca2d3011c829817d031209d47ef916703bd0bfe1a881df05fe3f7a8b3c357069e18127aac1eb06123d5485b916585ba33fa8b1c4110739458608984c70321457e0c983270561457667f90b6a2b7112424c515981a235da8abd059043541d683a821ea2ab035415b515387fe1baa8a8c29d0c15453e28181e0a29b0d2c302514b8c26452626f860c9d3f07ac1468e9ea23f447c8a35137832609c415c5135a26a362a6bbc1af226d1cce6bb87331ba945166af87331b5144f60db8120a26f0d440ed5035a06a0d1289ac7331bf944be28b852aa2570d44749511f85ba0cfa888c72501b637f2884c04f222144060d181991da9198e331863f00e143f61a083510c9a0b748a3911ea1e7185430550ef898a1812331c309051e198c84890e7001e42da873c309034604fa33ec1e90cf9435e28e8598a1ab112c35850a986ce0e22841c32704fd088616e8220a0f7145c2cc5075a0f60e3a839c1611d3d41ae29485d89d3f00dc05c8e9e86170afc1854d97825e365a82ac4c50499406e16a86a10d920d1280acff504250fb613b86048313033c0c483ed0109402e37586550c6a1ba48054e5f826604a472f500ba1e60162709c1331c2507ce0f9820ea01305f40ed50039aa604c46cb4ff98256365a771ce2b02563b8a7f3c1311dc53e166fe81311f093f4682c90fa9f7f3efc7e4c1250262397a7dfcda91ed304ac7094f678c26181417fc5db05fd33fe67f86929ec3086c16e82fa9eb70d9c1c54f539fbe07827a6c41f01693c6610781f50b3119f633e82489dff1bcc2164efb81ca1762763c03f03d23a7e03890a70491396632b8df58c8201ca3a4c1a50dd5191e3088fe88677184c26f860880df01bc16e864706763d847488f4d051e0c240d181eb0e8742dc34a86c1067d1cce0b0874286770cec3a48ec28bef02ec01f87328677191c11c806f0c8e1d2474685f71b0e44ac01b80bb06761a0c3208e591df637d40384e59806e1a0c3118def83ce082219dc28705ba086c0f38efb067637bc06f804b0c72044c0c08e4788960cc271fc6370c82) (ReplayFast.packedGroup 6 0x7748ae8d6b027645044524d6b825635aa8aecd9b1a7a057c6ce4da19b42369a8a2c12b1c0936866d083091b35450624281c11b9544fe231913985ae44de3548704a26b0194013801900ce45840c55131a0f6236a896c065225701a413f51298146009c090511f8c2a183288ec2b704f5151e2a385d8a2230c8c032801900d200a47ff91058cb209fa881c27d2203029404c82b68e8b100c3a250fd8a2a1762446c0190052084a443c06b00d2223483d8886896b01ac03384b4a1a701ac3e281970f950b8e2f182e29b731ad43564d6b80ca019c6b58db885c70b8c2f686318c621d026b5ce7502c635aa868c44307e5433622984b2a06f178c161832b206d18be3178462a14f04143ef43638c060d8a852c6191fd112d622984e70969425614f81f7045941de14d907283ff07f40ff85d8a0e707bc116501981aa1102801c40720ed3fe629e838e9fcf0f7c1f284bb1c253f2603184050dd53efe14981ab21013ee627884d69f6f0d441594fb581a23eb60d880b49f3b0a6415a4f9b882210fa7ccc29904d23e560f8825e9f0f112424d4f6f809e3dba7c2cd57025634f27c1c1250262392a7bdc2fb1fd13dbe029847c9ed30ff41d487338e660e3a7aac04b02253d3e03890a7216d3d160d080dd027d3d0e0f582489e6b1654803418383061812784c4e7209d3bce076904e9dcf07a485b4ee5855e0c8c03c827c9dc70a140f482489c07102c29a838a8573105c70142b38572027c1594ee18d461b2a76ec35d1db706043024ed584f209f40c283ec9d9b0b241894ec3899202040ca4e9d964e3a6e2b889b29d2718643024117897e0cc2088c11700360442730c57d08d1231646283309cbb1134198426d854209b2708c0cf0881380e1b7839c91ab12e4226824c91a3112c19a48c58ba614aa45dc6b70d464272454c2572001222628b859290c712ec1ea84ac8fff017c0318da908921c2c37f84628f9f1cdc2f6476d8e2e1c6437e873908c617042f6474d9112380c30a88630c2622ec3a686b90ce6371c3b685fb0f9e234404087ff1152226e1ea83f48fff380c3a686b90dba1adc35185fb00be018c730849f1b52172444d824d01e60b5c3ff484582160932410c51b0a3200ca3a6c74d1042139c45448219c061d3430385f900be018473087cf118a234428b85d90b2a0aec12b8e108e9b39744548e030c22235430988bb0e9a1cdc24888208e9b398470186131176185443185fb0bf21d3402d805f00c6018433787091b8e127c3b685c911121f3c46288d101020c3c28b884507060fd42ec82d1059e0834731c3d30065208672e88a91cc2380c30888d50bfa17e47e288211cc6176474988450c1e0c4c2c688d09d27017c030830f0b8617b2731c05f00c20aec1648e109cc3380c30988bb0c22235430a88630bfa17ec02f8063088e127c385870f0e121bfc33a87171b8e1db444487cf0102397c225889a9cbf120c23180f3032a0fdc0dd842309fd397646884531c0617ec25683d51111385e0a68e1388a612ba701c8891c2e1c3c35d8e13117613043e788c51c0639562ee86049c07017c030831f1c0538ae18f860483ab42841a341cf83aa073c05a4e179c2e38ac4544e4f820a05aa715ce13117613743064e179c2622ec70b805f00c636a424f889b088e0cc270bc05f00c612dc25f8e2a9c27384c70b876d09922222715c8a91b52226a70bce1300be018c30684cd1c2e19b4814849d115212ec4444e1780be01740b587ff020a226c26288889c27231470b88451c261db402f80610bba1f3c7ff87ff10c60afc6e3830f211219b270bc8c50bba181418f87ce9c2b095c2ca4e13918a177430283270f9d384618788449c1b095c1894e03908a1ffc6fec2bf061d37560f882609b8f017c02e8db7838a05a26d4c449093d3656373907d20ae4204005821c9b1f019406580b49b170b4c6bbc01b041d357e2649019064a02d4032819099cf12ec2594cc586120cfa65dc04b04251d161b683ad0e870e2c399d10300b11a4e0d880d322091a3e1448343066d19662ee82128a0f00f40608241076a0162282c51d0b25139605d80410c51102627282ff88a612b213ac1b301ce0542139c4a70319092e0d98120832f114c25b84db0959062607081ad02de054204bc0bd008201ca037c06f012e3b0c7a7868f06a2034467a91291c8a06bc2048d76812f01bc139819700aa02fc06180b9012e3b846b98ecd198a39cc14681eb0496011c0c482751c56037c76a8309216e1a4c84690d321f6061c16e860502420d4c65d42759daa0a340f5830905be4572125cfe71b8d025e125809705fe362c282905302fa011c13a81df022e177c7ef42ff9f0a025e04b8d6905fe1d146db4097851a07ac04b82ff1ff2357c8a38d8f05ba0c248ae42ff851a07ac829817d04ea09248b282fe812f3efc801828d1eaa025a125cd95049639740958fb484973a6c1468f551f31065e0cb8edb00de09cc0cb824b0e66196428380af0e8604cc6738f9a9a2b035415a4ce784961ccc28380af22020c240f5828d216e1a543608f448e87440414681eb1daa0c2485b86950d823d1476a465d80760162283d1010cba037c09082dd0a0e04cc3a147479fea1c0a3a1c7431f35141e88080d5051a07ac76a8ee52126141c20687468cbb345472f8309051a38ac32e8ee48cb3065c03782730496))) (q (q (ReplayFast.packedGroup 6 0x38b411d8dd91c611e7e02991b91c663ba476f8dd91dd6465c29c823b0f3d38ce0278129235e399411d8dd91ccd13f63bb864705f602a404d81e1002e008c1098e33237a38e4028804f046e1e5c3be91af09fa38bc38b81250d420b5c15d82f69c73013c71c81291d6146f6054809b03c238cc00b8023042602ac0108f83046e3f6c08982b7047204c46e84f839fb63e0a719c017004238cc8dcc051009e390c0948ebc8eef01440278021002e1ddc8dc8e43024a37a48ddcfdb02253766056809b1bb146e601080171c673f6c0898051009e04ac0988d9e90270144027812b1c651dde30c84690c8e0be43bb88131fb7014c027844b08f5204e409857b10db21b4244848510e521b6449848f10d9204e7c18819090a226410c88129033206410c88b89f071e5c24287929bb315f4221477780a6013c01080170eee399423d844b0226049470c47778c8e1ddc029804f0042005c23d844b022636ac027812d1c5e0d447c182390efa03fc3c94777815a026c221861908d2186405680a90136014c0278021002e008c2be821308820494094847b21aa044c6e58dd903ba08dc7ed8776a36f206445c82190f2d46d6054809b009e46dc0958133236a389a8dbc0a90136013c72881291d9e46d685281e0a36746cc094812d1b4946ce6e081251c4d364e6c98222a363008400b8112a35f1e5c0e387889d870c9c76151ad8d420b5a8d5c873038e213a8d4c6a30e31469e3088468a34b02ac04d82b6a34708ec1208eb2a3430c741af519f897a18128ced1372139466e028804f05920bda77ec239046e3bf243cc80f043221e28ccc0130721465e02980510a2a157217ac051009e0bd2882c60122091a3e0ce868e8c3f187c10e51958592446e18f8314828302f40d28161092e01c488d8140a32712f40ca519186ce0e8c1c4518f852a08728c6c405092e0da41e686ef8dde462e36c837ea313044c08684c7066102561c580950439437621690dd0ded461e00f8025005600c47e18334a30b0fec1e6837d0db21bba7fbcff707393d3e20f839c8cd714742cd46459d9608e4760414181b605840a044a7894e413a001c3090c8a04fc001800f1e9d1916335906921961914123800500e1460e1908fd4a303125c0a1517f83560a5c19f4f4f850a3d3a39dc1a10e7545f622a83770bb145ee00e810ca2f30a34111517780960e0a8bac0e1209d45ce20d858b06ee0f7a8b8c31d1d9945be8b780fb01fe25b28b7c91d01fa2c223b0d16f0ea203fc3b0516f81fa03ec3f5516d80a208b401480b4a2d7126c0b4c70702d144fe18e8604a1af17842f44ffd889617627f4c61b1ff9231e2c18468904f17042e1913e903f114c25682b908fd09b628b907b04da164a405c51522c1200628b82510b291f66193808104f91dfe035806921ad14b60cb90a50a5a1ec43d4832300d60194034881f0b0241ec13e827f054e080c46d880b0bd61cdc39e86a10d1a42643ec88011f7a1dfa40fc06b00d23fa440f88d300d601a483d88c6903f14b405280290456065c053806b00d245ac41385ad20f6207a413c0a5005208ac8b58f9300d601a42ce8597104d45ae10c8f30a2d315c42b287a0a2cf186423451658a2a44c61cb855c8a5b01ac034852d0ae23fa63ce907b0f4514b60cb85630a5a210e03580692262233a3d8c06b00d2210c83d88488f531ea43d847d5a2d601623d4c7a91fd21f528b0c5790a553fa630c81971fd1457e014822aa1a710d42864fdd80d601941fa47bd80ca009c00c80670226064a3d6c4c907e51ea63d687bd0f5136d66e08db502be352a3dec44b0d621ef23e0c7370d4242720cbc19706011ea63d482c30f82122c07f82d70d4e1aa436b874108c63f7422490d2a2bb0b5c8a0c6a90e8217b2894c59d0c153b561918da180ca00640348029042609fa6b5c06500d209f2440c2bd01f60b5a41dc2bd05ad12d6192806500ce12d2411c44b0ca1206e25f8360902f36ec0af8d42902b15c43ce480b8bc6178441147ef8d4242623e2c7410ecb15c42f544b58986075c0c841978bb618640cb8325226a075c25a87650f520d4419280691da91d96192913503ae0d4430c85db1e8e0194013801900d2019c0898193099212f413e87c5057a1d9441b883f0f0f03fc16b91370ead1d963c387650f951e1e84e80ff0f811d963b280ff11011d9635386d70f821d5e24287558892118a25ac065004e0064033880b0fb2206c15f84b505ae1a9c36b8755022620540c98485097a118c22488168eab176c7a344b580ca019c07980ff0326131c40a4197832e009c00c810d11a1065e0138019021a44a403480670eaa12d440587570fb2205415f82d70d4e19cc36b8da10eca457c0358449102e065c8a0881a8ecb1d5c051809900d606ec0ee81670276065c40b47558eaa03f407d87ee8eab1d5407f8764896b12d40138019021a0294014822b2252028c04c87650f0e452c0ee478780ca019c8ae8129107512d60528029045644a425a87870eb920ee6de8d9d05be370a3c3c027003204340348067228a368225ac027003204340528029045644a425a87df0f0e0af416b86a70dae35ac41d8351228a367c11c8da2a28b451409582df1bd120ee035806500ce45740cb883b0892457e09584629ad7028c04c883f03ba450225ac0270032043404c91290146019403384b52296) (ReplayFast.packedGroup 6 0xb242ec523da47a0982315c62b0bd54af6164831aa5530a9c95452bb86ea11da821c4c920854ae607f8462a47b146c91e52b78a1e14aa3e7c2bd0e621f3a95ac0ff24cd44e6016826088cb44e423252b38d321cd2958c2bd0bca172a55ec5e115794abe2418b1ca55b121c241895aa55712ac2ec4e339c663f12954c1bb06914a9e15e82d4a54b0c7474952a38b9e1812950c31d22814a7e241810524cd4a760248084a537120c933c82724cd4a662f0856d23854a5e10182d4a04f409c6d44e33857a38ca94ac4c5081e0cc4227844d07c94a4e84e82d7057a2ce22b5c5750ad6287a948c3e5081e0fda947c1c1129d4a36248849318454a2e01783e4908b1314422528986463a4a943c1c5085213fa942c32b24754a0e308860c909f403c42751afa35e119a940c29904cd49b605780b124d949fe09b8dfca4fb00bc00f8112a4f7120c72f85eea4f3120c2f7527781e60b5a93ac437016949ce07f82d69d8f176c76350bba17617b2938c0ff208d0dde1bb83e49cbf132439b873f0dfa1be472f526f88360a84936c26700620f92935c1b324d3039c0a952678bda499639b922f8d421bf4917526384060e0a930c0d30885497e71985eea4bb1ce42f7525b883645f41f2514d8aee453292ccf970e6d494e0829252a4af00cc168925588ae1762078c11d08ae03c2929c1c5107649467708348a1430d2485085eaa49f1a8c385524d81fa411a925c01f0425492681385eaa48f06b41af5203872e480a749c5db1d25491605781e0a48713fc222c4450bdd40c66fe90312131490637c86d109fe48fe2dd8348a47b07c41c151bda37a3f1291dc1d51f8948e61068382a46f12042418c2ea46b0a6415b5233838a059a918c1f7053e099a917c4632393172416b51a38902120c57a50dd81864372001c2890005463601d918ca127068c849518586d24612322d1a30c893ee61ff8fb89ed3030c7b44cc5851e3312393c0c30e4d00fe01f80729f4b47247d25181834a460244dc4bb11353ff62ef8ffc9ff3102c7fc522d817a01c27cdc0d51f35091e1478246a457100c39044d983561362847c291211d483e0fc920e879b0fec1e651e1836a478271cc4c91c7148a614e8fe49c2f12f470b424b81ce092a389c0b90e25489e18e8314894f06d425351e98a9647a2139c1b504e517ce2c685f2a44b1844305446b853e11aa911c53d0c3d488602f80611bf9487e21082a1016948762b285eaa43715dc234521983de08aa90bc2c905dd485614d8230a42700b400d8212a42300b418d831320960c842298152a41f0b9c117520d83de08ba905c00d0711482628b8386a40f030430f520586ce0e32436c41b0542163c2d6461f90da187a8bcc1eb22f1480e22984e708ed48062738e12a3ff184c30651fd809604528e3c4bf0499159e2b3856f19193ec68e38fb0a3f715cc617857113e515ce2b9856f144547e661785651855129e07784a6a3ef079c149821aa3eb113425751f38a4200ca1e6c369079947c62a68f4e8a6307dc2985009835e032c80451ef8a460f4c2c951ed803e46228f5c25704f147a62e685d323cf412c14d822ca3230ebc02080bd07fa0d9c8c886e120fa19a437b837d090a10b2830c36707fa025c8308642a31f14f48c751e5889211828f1c353060947862548152a3bf083c1c151dd9182476e81f84fc9aff184c6bf51d9869213fc37c86cea3af175c17b51d5a14217ba8e9c4dd209d05060228140a3a3174c126514d8a2a14aa1a9c3532299473e3a085eea39b079c10d51cb8642054a807d00f207f13347b74fb38bd640fc16b4fa59f663e8c1dd8fa49f670ecc1da8fb2a3930e941d683ab1f55471e1d583a9075a3eea6c1ce8502be360a83cc28d20f147162258116a387421c41d500fa01e470626f8f6ea37f168c3055145829a45061648314a037450484e500f9fb6406c27e88c11126121c80783a507524512807d01b09fa23041cf80ad0136014c7ed8893090e3e8c1d8900ea37b1cdc350883a9f633ec41db83b91f653ec67d783bb1f61406e277901aa37714541c351b58ba611ea8d7c5890b0e465e28a8382a037406c1d583a5085245161cf80ad0136110c7d3501b88520e7c27e901b091a12047ed889ea03702b404d8053201f110c7d74f978d420b6a7c1d00f0bdd3dd61d28f769ccb112c82a4e5b87aa164a71cc08107ed189e31383909c671cdc35082d48f831f042f7486d802600143a1480f87520ec47ba479f8c6a1b7c1c444fd9cca1864234886d1cca40f472d8e3309fa01440278021002e3e0c4078e390f3e390c09291bb22893e0e2be8e3990da39947198051002e008c8da82131c7246e477b83511dd308f478e4e39846e08e471c83511e0521b672d84fd0846014c3c6886d07893b7e17d86469ccb396c7198e65234e02a404d81e10156005c01191b9046e08e471c82130afa46ac15b8ec89ccb02a404d81e1009e008400b91af1c5e04947324e5b9c6613f476f903d00a6014402783a91cb63d047cb805705be1e0276fc0a901360784029804f0752396c0948ede9ccb46ec6e54e3389fa1ddc2118053077d38c615e901a9c5b1a84364881985520d223cfc5770f3e10a440c4dd980a6013c23d48798552213a436c57d0f311e7e2bb857d10f11dde7ed886c89fb02a43bb809b03c213f43cf8f8300a2013c09581331c46)) (q (ReplayFast.packedGroup 6 0x13c8da453b80a60144027853b236e22f617b85d708f514ee29d88c1267e13f229dc8b9013602ac15b805110ba0aa479088bd00a63c5c29d85691eca179c2c087650a2e1cf4346926304853d9602980511eda3d9429e8f1ea4df02049bc450d897a14328f5c58f24dd02ee18f91ea807f02ec01f4f9b877a3e6a9d7c4b7275d052e25e814aa3db0dd48f65211859e484276ec3251db91a0629e8681231d4946928909ca7a70abc15680b4a7a306fc81753cf8b56182a9e6c10521394f2e0699096a79341049e3d01f21394f1630582a108720c5c076815283ab07542f5515d81f64572817c44901fa118c81790409f6b0a747da53c39bfe049472853c184d20c5a97ac06700ca4bd29dfc11d05e54ef69ca9254a6d3019c032809901464da29ddc5d705e14be628c852a800702ec0014409897a4dcc2598409036a02d25b1d2f916c54ee628d820b070d491604f9244a76f06b482753b5832a06440708f54a7670b3482753b19e1e08dc7a553af89b6384a9d6d09914a14eae033806906314ea62fe8194a5eb026405192f498930c14177414b829631229d3c299053a16529d2c29904bd48b6020922ca74707c413253a18baa14aa9cbd2a1060135de0168d769c5f38bc5c68487174938be24193969b5738bc6e581291b554e7e503821918c138be092812d1c5d4e661ba83dca5f34be42469398a1873d7411c8f2c998b036c87390c319894e7620e839ca737051c2575399968e2d242418b4ea70b4e147025383a72a176277ed3831dfa3bc29cbc48d17154e561659394a70708f49c15395859a00ca9c9d00f0f194e46151822ca71f122c2488c0ea6f73d647cf83091d414d1e9bd92f2a61f4c3c9a38c64a71b03fc2f09046a7173d7c11c8f30a713115c16685d88f5b02043d6538788ee2dc62eb82ee96c72dc45b15385824a395a9c1cefd1e294e062618ec69df7038c77d537f814202c40f0537d848208ec78a537b8362063a9bcc4c907e94dce25e84ac86f311541bc5371857e0af459b536983c2062a9b3cb6f0ad2271a91fd23f09f506e608f81b8a0671764074847aa0330aa42df4fbd83d6424a624c45b095d310608f847e8d4b2b3c4d28219155900961938257004a053418b4025a6ee177428b82570b2a166420d936707ba0dd429593730ac60e0c01280311fc201ac19385a70b464da42ec822b00ea09f4153901926f217ec26393710afa310415d8203079216741938c490d4a16fc394870926de0c5a352c429260e2d144f586a5180d312615d8afb16a627f462486a59f7a1a9416a4c418afa30f46208c3309023002620cc3d18022d444fd8c41085240ca9bcc6050c224dc29bbc5dd064e4dd29b3d3670a2e095c2cc806b0b2a0c9c04084c924721f641e9827f053a082c15b809b01a200cc0a48190a6eb130c062537384ae0c9c7665371877e161a9b7c13726d74c7424e53678bba4dac9b682570a2e16642ca841b26ce0c9c03583dd004a4da29b6c5dd09923ffa9b5c4bd1ffd4da62d380b5028a0c5a9b3c32700ea0abc13e536588f644f423b47b5a01e1ed2286c14d0965073e284850d09c2073a9b1c6ed0de94bae1908145062910e69758312886310e421880b4a6c3131c126535f8bb247ce28f91f2a6bb40a47c3535b89d618223e7c5e30f9d4cd699a869ea6b34b8c05a52cb85924b2c90b5273857a49ca9abc48509f14d560928e4aa6a7071c8ec4ee1a0763b8416b53518c2248949a7c4210c1949d600e802d022510be21792749e9b014c7a6425984b22a929a6c04702254d2e15e8786a69315f48d35347891e305a9a2c48915d94d0e2b191a6a683167499fc4cd25ad4cf615090f2a67711541c98378a67310641f0533788aa176299ad02909354cce1548998a52f0aec94b533188a61762997c51526414cb607f8756a6571564994c2a304554c9e1cb83c4a64b07c4976532389164ad230ec61d0daa0dfa990c3970ab14c7e24d931d899a183298dc4f306914c6628a857922614c5e0e3834884b30964542530d88e2176287ec5dd21f9096612c91df89ce385a12cc4c923be4c44948806504b24c5c1c1832126194c5e19092c883e707cc1c15315899201f41fb53138ae2159450d53118992007c03e9290a61f12142448c28a61b42fc10782cf06252dc65b88481169d4c2e15e85e305c14c2663c844918c9468e8d18af51642120458751a3a612468c2468ae8a6132bb42438b06a5f32d6c2438b48a1a301940358099014e434291ed2f70625410e069904284b348f4055825925f1477e018801f0a32477a983c42915cd4c161f093038832106c96b53018ade15c44d452ff8c2a181297ec06700d20c5a97dc0990146078489a52f986424bdc019814906294bde16782d100654bd60f08190a0430c5c0349020a5e7063c0c992f181960782948d29107e94bbe1fa80cf08854bb614c8260a0431854810831725d70a8430552e9862617cc2ec52e78ade17ba972c5c1093d47268e4849aa5c7074c1af5277888e172493b52e185760b527fbc51b0a2a3fda96fc4c71c8d49de93b824ca5bb3fd410752db826e127a96cc44924f5397625c8e5ca5af184430452d58bf61832969d2590bdd4b460e284f8a59f220452652cd819a020a965c531062542860e290a0a593175418952c785923ff2962c0f310754b0e25c844d2583012c12652bf8bb6) (ReplayFast.packedGroup 6 0x352c1758d3ca9af16d46a454d5864609faa69c2df1a9953462da8d54a99f42b4a66c3511a95532e2de8d48a993030c02c43a7874e355aa63c2eb1a950e3e205838ea98b16cc6ad54c38a7a102c83e908d0716004c8c740c981920a5411c87d58752488a325c5370faa192aa60cd3d08ea35623eac00100161f52a5fd07d071d52f61d58d56a96f039ca5b54bb8b6a3572a5cc24b296f34fc0d18d4ca96b14f41b3840b0721417645d88b29e8b1cec82e8f44a9670c9c03a8194a9630e941d48fa6a61f4c3c9c7c493271d36d6245849118bd35c66b88db488df11bc8254e279d9e04ac7134d9d825604c40998d9ca95f0c7c18954ad89062b74241810512994fc65f38953020a2b929f7d3ef27e152ae9ca82f0920352ac48080ff11ed52ae07d80fd14654e6e25e939aa95313241f7510f8bba443a08ac0470229529e37a86ed0795192e14a823b0c954e2e2ed830519494df60988d36a687425483b827e9e630c14178401180220e22783d3431e0e08dc7985343847608fc7784ef992de03fc48f49e5a6fa4e2a472c9e5038e070447249e593ca06fc4764eef9dde3be28b4c1c5208120569a191691029408618e9020a2d3529c4059168a94f4d0ca5385710f1d529e2b79342a94b112407e8462a2d345a49a150259f8a40947e0479d8f46522c3ce54a38efe232aa50c4c51fb920c61848830a93f0afc3c3549d863a4eaa815d02b093d19ae03580690cd5205e40b8dae9b7735b473481611b753bbe11d8241047e3bbaa4ac327226940060348067059240026b7c1611add4d0ea4a948b2686236aa4dc06900ce4af2a4cc06900ce525a893c06900ce449aa4bc31d062d52569a188cea88b1474a225493806200bc1695491898a3d92a47c02f08b2339ca0584aca6b30c9c9ac548d8a2e00bc12b82d11c2a41ec800841b029e0f72a45c06900d641eaa44c257063e02eca43c27f290b033404254838a36082c1c152959c724a54937548186221762882d1051a6551fe1d88d22a20b0ea4696455ba806156a3d4c5d10c0200a4034801900ca4eac88287a8a8fb030c0608d00843f079c11b821ea8f7178c84392a6a8f317742ed8580a8ef0ef42c454758bba176c2c45473829a4a829acd3d326b151c60eb850aa8df095c8b8546d852a0a1c683546b83ce51a6143821ca8cf034414041d58bc60752a32cc6b246e321aa30c48728c1518e6119237182151862468c5ea8bf1244630545d92e603fc491545b92e612144c14dd98b9e3762a2cc2a104f1515e2ee85db284d156e2ad856128ab0e5c2c454538a3a1652a28d11f1f6a43caa27c4c51d2549a62739268a89b06c488f544b862209cc97454498a3a168c2ca4f478bbe0c9c7a3544783fe0982a22c5a30ab1510e2d190f2a77b4ef40194fb588423ed2a20c5a325ad50fe276860ca87b06d418a543b8b46156a782c4532731224e10c88929df33be411c82371e093be677c823d1e3d072e27a81caa8730304142910aa86f07bc65d54358bbe12e4302542f8c0609f29f6c4c727d91bbe1b486ef07954aae9558318a3c3178c3b24e6f84ae0c5c18985d501da47842cc4d71a85e39bc6b854338d06190401f543180d20a849e5542f82c635c26b1c16302ba358a911c40b244550b605c8058a69f4d3c2d6542b8542099aa14c5e5043220f284dcfc10656426a853d4291a8920de8538836a85336c40af8dbc9ae335c40ae8d669cdf05847375427943e509c5114a1f8ae2159450f54278ad232328afd15f0169509611c8e429ca304cc0948e50a847412c1165421805a0432a0fcefb021950767fa8cbaa8370c940c8541983fe097aa0bc49502a550562f38588a827152c2ec4e1f833a387aa08c2930dd5503e161830ca81b43dc8b88300a81706d40a8540980c2017c6b246918d221922a03c3272701501628a8577070d500e0fb829f04554f6e9ed823101d602bc09052f3a5e606bc0c7400d801a004c10a5401889611e29ffd1e920ee0e0a9fec40d080213da9fdc3d519cd4fe61518230a7ef12e490053f588320f729f9c5d708f14fc6548848515454fbe248848b15154fb67e18330a7d70f6c25653e988ae11ea9f3c31d062e0d7c0d693caa7cb155c1e14e1187d238429f1c61708d14f8629e85371efd481e1439206a7bf1a4c2088476a7bb096c1278258a0df06b403380d320dd060e0c28182a7b7412c117477b80d2019413d877aa7b301a414f80b4a7af100c1b68388a7ab039c8f0411b8352046a9bcc12d0252368a99fc5170b29230646086c8a3eb12e48fa52c5818201628eec51d1c2946de80f81669edb03241a44f178816079c3404e0d8b1e0f7a460c6b5116522e6082883a866b4b1419a48b3857e0c32449c2c305c121ce263901690bb014c027845309ce11fa3cbc2bf0b9514ee29d87968c5f18bc2f4483d85860cac170476980a60144027855d0baa0bda29dc53b201e21cc78b87688fef0c7c70647698a76014c02888c10ab914ee8ee88b90ad214ec2ce80530bc2403c3b288730e7a18b43b4885d055216fc3e3c423077d1da629d88b90bc21d9439e86c50ad2167439b86a10ed246dc2a088b30b8e143c3fb926305a91da6028804f23360bdc41e87f70ba2427407f87c701f6224c7ff84c70ed114ee879853a9ecb47441c14f219c2a095c9644f178af222ca29dc05100a614ec2b088c180a6)))) (q (q (q (ReplayFast.packedGroup 6 0x355a21fc43f0982110a7fcd5031a993f9ea668d409f9303046a4829d05360a646ae8d451a8e14dc11d90790d161ba47e48d51075a3fe27e4c0c11a920a6c6a2823b053a357429b82991f7b351c83c86870cf61b046a68e039f0a03aca78812108ea0b746ac917f09b2448418384951c05196ea7880b70186355440a80c11a92196c6ae8715016a35442078d9506da354a7dcc6df27ad380e8278d3e9b2b0eb47014d93833e3f22390d4f1077a356c40a8053081a35746ab93cb21c11bc606a865a8d2b04a469e43918a7a08e4006cd95001a0e42342d0e31aa516862088d54870b069c6a64005800a01620a1c23921620016002821a81d73e14a7680d9005e324c07380e901d634fc02f8143296e16846ae829d054235246a68d4701820c241c28d5108ea35647f38d532302101482f4385828616846ae82a31a8a0a746a482390542351c34281eb29da087406094b701ce34fc02f86950c6e42f41c294fb21611a560a185a11aba039c1508d3f1a9a351c1518d4503d653da342c1430b4235741518d4501ce34fc6a682a11a8e0c240f594ed200516863428683028616846a4829b1a8a039c69f82991a8e07aca5b805f29da1a5485e86f11aa201548c746f181ce03a42ce900d0c1d1a160738d3f028616846a48d4d0532351c184829b1a8a07aca768fbc8b4303ac074802d192616846a286851aa2155408e822e8d0b16846a280c1005a03a407586851a96039c69f80e901d653b401682eb29b608ba342cc930482356c6a582eb282608ba2d0c239018216846ac840d296e039c69f805f29da420483e865320ae1a146a8853d2332463a342d4b701ce34fc02f94ed028602cc07580e9005e324c32a839f0e5e364c6ad4655a9f6437a2d0c695018252dc0738d3f00be53b484084751aa252f4a6142478ca61a142d041439a9a039c69f805f29da068c0a18fb9048e0fe420f8421083619546a88d591aa61bc424b8720848f050c0738d3f29ea351407580e9005a324c12385330a8e356c11d906929da07ac184907920071a0c7dec689216d091e01781431f72039c69f805f29da068ca7a8d4501d203ac8018653219600b47de95051a8e07ac1234fbd992617642c68fbca0d3351ca5395049f7b3ef46a350039926400c6ac84051aa63f9e7f385d8a007324c23a8d512006100c6a950038b5a162c2ec4fb98042009ca7880b7018602d420a8d548287039c69f94f51a8a008401394f11aba050c05b80c3016a35542088413081e35446ac8d53092e400ca7984d8828735740738d3f034653d46a2805f29da050c34a910b210219ec83e8fb9296a35427dcc0e71a7e068c0178021004e53c423a8d591aae13647dc8495092e35546a99163085e3f820a1cd5d01ce34fc0d194f51a8a03ac07494ed005a324c2ec851d2a0a351c0f58309028642da34ac0e901ce10342058d59201a35420a1c05f29da036434a868920d242f40a1840b080e12546a890071aa55416133911b04c153d6a6394f4a9b7324ca6d8d5d081614cc02f85d90a96356c1d694b90c4953b6a828d4d059a53b46498297051e35746a3858d24a95416a83828329eb00b411554eda9ea53b46ae54f5850600b4a82826729ea351aa82c02705060084a83802f003600b464992f708ae08b4a6dc5530bb1533e88d8531063543e614a8d5d29e2105487c54a78b1a17627f3c41b0b163f9a825d5050c793ede27883ff01861bac37987229e6b324c2378d5903f6355c2788d5d03ee00c4a67839d073e353c7db8f3508a6412a7dbc4011aa63edc1b494a6a99f105c1ca859b09e20edc19d8c26a3a70a7405a82b70842447a8acc401052e42020b8cd4d035606746ac8d4101a235340d38d3d034634fc073819d1a8253c4a5c835122b20ba40f081710626474a870c1331a81345614c8d14a16308e49625097a99e35027dbc0c31aa60fec216465b853a425a1d1c1331a820e8c6a2865b047235221d1c36708160e8c299838b20fa3edc6a480c11f0a0bac6a69403297253746a34fb7826642c46a0465b81aa53c46498d450cb608dc6a58d431f6e0d447a9c2711ea5196e6a285331a963f9414c870d1a8d0046008864f8356353208dd1131a9500461d480c308160a44030910b0dd6195432d86350dd24384327853d1a8a41dc90a8d4305ba00ec02c94db1a7a004408d464f80c20a4420580c30c9d438606186550dd24382a84c29104914d0e29995091a8a0a6c15b82b506464d0aa84c3fd018653c429e8d5d08420a746a694fd21ee02d46a3806703d6424c69f54fd809e34f46a5922929f9541ea808d44a1530e8485455058d2e10b2a81c341067934561348d14aa030a4c6a64fbf9f7e3532a7fc1ff04cd534ea698d3ca9fb04a46a054fb807a353aa7cc551045953de3448246a9eb0a3c6a654f38cf61b92a78cd571f0a04cc0d78d40a9df09a415a54ed852e3532a75c8151a9a0a2414b8d491aba035420a90f0a1c314cc87054e988323562a6dc29b20ee08c4a6d8d42a9cf034488443cb87f60da41e554e58546107c2d654e38b6235526c9c3b51a9d003e0d382df00124204836908d001e088a004c0090016364aa70c27b047a264a0f4c1e9051a08dc10e5059a0b20162a6fc129024234f22aac5550bb152d6a5a8d4ea9bb01841479080a1f30a1c1468d4921f2351aa6dc2371a960bac6a254d9834e) (ReplayFast.packedGroup 6 0x352408d8d5b002204f46aa81711a8a0a6c2a8922882e304f46aa8d490022014ca78821502e210041fd8d5d1aa60a7403580b482e305c410a81e91a8e0a340308d4b027a35540618d490022014c11094f1210242348bc82dd048e357414e86e3016a52640cb42479a9208840f48d47051a04f46aa80c302e20184123417183d2352c0b88d48842b07a46a381eb051a04f46aa80c31a9200441fc841d083e35646ae864f00c2194c865950883d307a411b919883d304f46aa80c31a920044029822129e20b7c87b81e907f2107420b841f1a8635646a98d5d03ce018c14a864f04290b7e6a5813d1aaa030c6a4801100a6088408d8d5b29e2351c030828d20f2423482b839b05be02d41fc841d0ca6193c6ac42df80d60b7c3d0439b9a8e0184061829d1aba35340b8915885bf15242a6859b0f4507a68318d48827b3524a78811b1ab6004420882df1a8a04f402990f71a8e07ac1de8443087e40346ae822103d21a0c344950883d30acc0f491791a860b741388f671a950b7e14d855122d904f608d8d5b002210441de813c802314dc008413d887e0e6a056c43f1fd2110a008c5a11aa2353c1d28d51023600446a78367201a35742058221071602b483e813d056e35346a08299017e45fa09ec01129e2324c11b82b31ea6350a056c40b0d023c5c0f58d431a2a351a008c0111aa20884a788d55015a354c09e8d4700d243dc8788d45009e34f41c295010e4d04f66a882211aaa02b46a990e30dce415c09e8d45051a45e416f872705230b74a5c8d3c827b157c1228d51044235540568d5321c61b8437680110236356ca78805123d20a6c8af906921e2166c8b88d5d00ce0a449158d3f0e4e04f4424455f815a354c6a88d550abe16868518d448abf088487186e10d1207ac37195091ab902b66a88d5507fa0ea40618011044202b42af8d471a9635340b894bf29b9157ea7891a521ed02b600894f100d643c46a28d51015a357414e94fd01690b7e1fe80c3048a352c6a6817105be53748469178815b0ff406180eb29e20a5433f82371a86352c1a88d411a9a06748318d4729ba423484782dd29bd00466a880b30abe0adc87583f90442046c2d08d45299a350405f80ad1aaa00446ae84210836196c6ac8d5320fa018c7df4011852a19fc11b8d431a9609a46a3817100221c9c7ad40ada99a350405f83f9016602b405394f1201a441c20790f91aba35646a9819f00c643a233fc0c30fa9196e806841b0d0a35522d0d0eb0c0602cc2d08695212d1686a01872b04fd0e6e649839a8abf02cc64982b707370d4c6a5422184423514299811b1ab614dc3718d5d0a7a35441cd82b90abe35547cd8411087e0fd22afc5370dc635741108d450a7a3544299839b0572354c6a78407007a0ec4377439b8442351408d8d5b0a6e1b8c6ae829529e2014c1de8d550abe43dc9ec8d471ab201841cd455f883a105c6ac8d5300c60e6a29bcd5702663f9a1cdcd4f1aae193c7db423f841219fc31d42218a660a6c83b9095044235548aa94d50569088629990951a8e53c41108d5d053645b41cd8d5100224d0c6ac4221853645b4053805123a5046e40a82210a664f5c11f8d45279641dc08d8d4300760e6c6a88535075a357402c841b0c6a3ee46a9439b853648a42d0423f84422054a7885370a7235746a8829d1e99087e10f803b20b10886110804f1f090886110823b047e35146a18d4b05361cac34a8fe51a8108863a28d5d0ac653c432d839b1a8a157c11090f71f790e6e32d87451aba205407594f121e20fe41cd8d510e2a3554207841329d6354c6ac86e502423e12372c36d1b2a1b943608063075a0a6c16e864f0c4a02fc6a08ff921591c561d68d4f074e00f4374863d2991196e40a94f10cb635149e5829b20ee350c08d87331aa21c549148d54823703ac05f8f8502363502399c3ad00760fe4399465b8e8a357440a94f1052a088487b80b51a8e3f2483c8d4d0d0e1b0433d8e031aa2102c32d4221852a2054a7880b307f2088432d8d510e2a538a32dc3ad0c3d088607594f11f0a196c3739057044204823a2c81529e21bc414e8d55016a030c1fc841f083610846a88d531ab2438c031907d0b524f5c3a2803b1a8641dc7df8d44a7af08ec11f8d4520ee350a8cccd491a86418e14c94ee9eb753a46a943a787fa0e847ad40059aa2351414380c307f216d46ae841b0842354c6ac806306da0e9c83180eb29e206a469e93d70dce1ba482b863d23320012a09cd5d0836354c2108d59074e0db403180c307f207dc6a382850c9e418a914d229083e357479a85b11ab53cd679a94f8a45348a4a78916ca7b311d47c253cba9e243c4914d21501a2350434acd4b05d61a520a1c28701d653c4845908d02863e148ccc2dd0241463e6ab828b01820eac8c78d450472488a8c7d20d05d63e128c0c517070542f601d828b0182488c02c8d450c6a014484890bca2ff351c0ce94dca17b53c41458ee32446351c9ec8d44a16f0dcc1c1505fa17a355a806cd571ab640346a490e1082a53c4069905f04723514834c2a30a9e45b282fcd5701a6030420a906922fe351c31a9091216e3514151905ea2ff42f4884d4fb00b142f61d98d4ea16f03ac83390fb05ba44eca69506981a6105403482a122123e1282fd4f100a2153c9ec90731a8e3b8c6a1500d9a9648a4801cd410266)) (q (ReplayFast.packedGroup 6 0x524c1b847d588f6037c9b247a384ba08023d0c5a324491e7e15f82d88e973ad40948e3c8e8b0aa487f467f8cfe447a390c4850e411d0e273911e85c31794170473385861cc2396ca610552264a395c4e70e4f114c4314721891e29c4390857d15191c8627793ee80e301041be869100e11c5610a85d327f51c4607d80ff12911b9684c82db0dc703ec07f893a8d2b104c293901d22f5050e28b82152302226c0f8804904de050a342c54f27f1138627086818b52182233fc61506ba0d6c7da860a82a305440ab81b50959198e77c80fd01f62c2a32dc61b227d1956a1f8120831f0644023818e8ca7012c02481928c9f14ac89785192521192e07081528c4f032c312c0470109159e2b391f884cb00c412f8265054247ba30fc61f047a08dc759461f9d4a08e475145f784ae0c7c13f45a1a54245c4073909505ed166e2b88765055242d226ac53d162214f426a85e316ca43cc2f08c750c1e179c182859b05e211c487e8c728b3714f426a85e316ca43cc5f485e118ea284415485710c1e13b430585fd0bf6170c1648385175a157c4ba934701e60b5c35487410bde31cc249880b1831157e0df80fb24a114f626a833a8a3f147c1cc85588a6f3dcc7a883091d29135626a914b18ed14d613d82810c060c7c8f583f28a63130462145078a620bda26bd1cb062513562f085a3229631d220bc4ed1881104e017801f02190fe607e80ff12350fa61f4896901f62c121f4c0fd01fe24621d1c40f07d20f821cdc48b28bd0e4603584191f59078e21a81e2871306d4827438585924eca1c0d3c3025604c46d24373851617da16fc51d0a2e15fa14ac523266d0a467288e26848f0af48ae422184ae166210ac3d50b31050e041809f019e404c130413d8baa0bba08dc3ff03561baa075c11123650326192835e812717ec9d44011818e454a003c0cd04d63e72002cf85000a001c0689002800f35240038d450472355c0088635012608546aa4093800a034c87040119aae00441db80931aa900460088d5108ea35646ab8d49000e351400280b702861bdc0498d5507fe13c421640938e2200446a884751ab2355c6a480071a8a0a1c00280b7013e034c6a0819f09e6364c6a984d709aa103439084951aba0ae42d19006802335240038d45050e08e400886350dbe419ca5e809301920874009838c8127004431a86df297a35240038d45050e001411c906701d6355406b83fd0712004c10d82dd227500466a480071a8a08e400280b71aae0eac884400781d653c4a638120800b35340038005027a3542003c0931a8e01a40038d55000a3544029801129e2046c05a82a12975046e00880051aa2001c6aa841f2975024e0038d550126004408d8d45050e08e406080612102422c10acd4f001f00f41d894c8800f024c0028d5100a6004408d8d45050e0304a788411001e403440a80b50542351c03082152102422c0034215800a08546a8400f800a354410a80110236351414380c1001e354c03180930472417c32a42159a9a04f60d381ab2981003e6ae8093000a3544008811b1a8a0a1c11c80c11a9a003c15c839f077a356c7c2864b08ea06ac6ac400f8a66046c0028d51002235340498d45050e03040078d3d08ea183a049cf85000a354402980110236351411c80eb29e2048416e84751ab20ffc20684051aaa35746a9900d20e20a846a390fb20ce18d4003c5071a9d00160028093000d001608d8d45000a35540648011050e08e406094bd0c3d032629e80c8800f3e14027813d0806001c6a9413d800a3554008811b1a8a0a1c11c80c1001a0e44064c539201a3572003c0051aaa53c483894bd000a3554008811b1a8a0a1c11c80c12446357480682a10a72351c83c868b20ce1ba431a838d000e42c2002c3810022046c6a2828704720304a7880c9000a0ea41fe8d5d027a351c03482a1016a013c69e83850e96402a09ec13d1a9907a62518152827b046c6a281eb00c20ff41d48011050e08e4060900b07fa0ea4008811b1a8a0a1c11c813d04361a2c83386352162001c331413d834e0a4208dc01102360a8c6ae94d102360a7c6a382a31aba0044060813d073e05c46a181e90482356c6a583bd1aa2355c6a783a3231d07a61cf82a31aba03042d98d5b077a35446a7840b06ce00f43cf805882e300ec11e80590c6a4244771413d82360a8c6ae8011298a324c09e8d510aa2458c1b99337241e352a09ecd4f074a04f408d829f00220a9c0b8920d29c2350a0b8cd4f074a00f409e811b05463574205829f1a8e01846a68283002205c411e8d43231e352a0b8c0c129b2437a09ec11b054635742058011018214cc6a7803d06ce0e943a18d4b1a9e0e8c6ab411b80a2004406094f1023635548388d5300c605c46a8813d08060db4120823d201a350c6a58d5d20e64864175828b0a66353469e81a70c4d05c608d8d5500a253c420880b5005620546ad8551077a458a09ec11b1aaa014400894f1027a356420980b5102a40346ae8171073e42f46a190730cd61e8a0b8d4bd0f1d04f6a5e840300c6046c6aa80510022030409e900d1aba0a2c327862521be14cc01d90731a8504f600894f1102a02d420a8d5d0a6a0a2c327872c82370044153811b2996356a08dc0110236153ca5d411b8236354400882a729e2535c116941322d9046e2a88f350aa253c420f916c8023) (ReplayFast.packedGroup 6 0x1d624a1c5bb09fd1f7e0e383231fce0c9c0ef85e70f9f0c1476747599fce0c9c07f80f301f625ac399c60306c1048e079860306c2048a371c0fb126d0cce18f83271fce2b2c4878ac3038a10a40f6c56f2485048e18f8123159a0c7c091832701ee3e6c18f87df0fb60c9c300914303da2b12091c31f064e03dc7cd8fe70bce180409181050eb21d746ea8943127207b628b9389070648e41058e6304d9048e18f83270c060c8c0818123063e0c9c49d8fe7174a07144e9857123aa2062091c31f064e03cc30183611fce0ccc3718ac681ef3f9c193831f01ee07b40918333890624fc0828aca824707b43018323063e0c9c07b81031fce17f4199810502462b2a199c45d1aba0c7c1938fe70bce24f448784491c661f3c1018dd50a1e0e0a0f6c603063e0c9c07b80f303da0d8449d41ed8c060c7c07b80f306c23e120e1c4cd024f16ec27d41239f8a1cfc37c931d25a1040e0798935158204141b08b7e81ef178c7f38d5d064e0c8c0918127295a070c1cf85ed0e6e1bf44a880f7020a040c56d87e115be11248f2880b0e660dac6ab8ae083870c8c1938fe70246049ca568d5d0586178c2f687370e7e1ad437e86f912a203dc082810315ba2b6c3f08ad5027611248f290110852503c187873306d6133c26884ff066607b40e1862092a30c9c1918911129e25447198ff98a2e498a093c123058603cc301832306c22b64093873723c22782093c6a105aa080c5f2918117c1048e161832b024604bc09390369e870a347a14ff78b7217aa171c32b0586048e91d812305c53f9e2fe91489b4f04ac6d34fc99632410449143e982760fa27dfc1f504253ef68e281109f734e748da4fb78aee2f827d7c13b1d4b04147524fad82764cd484e4fa39fc24e6423d4fa1a77611ea7cec0a529553e6e5568925020a2cca269c3bd23e1101602f8497080a134a203c40720d93e1607d80fd158d18a61fd86289efb0e7c02c4f7382ce19c433686a3205247227b3d19d0ea93d6e84e81bf236d3d4ea2e80fd01f62c3a7a6c6a327e242745724e118656503a26dc453275e136c7084f35928e12044a64f178baa0bc2702c0ff1c093be615484291b493ace58d891d038a2b7a2aac6010aaa0bda6aec5fd1ab93a969e38d3c9d27071c0df893e9c4f114c2738e269cdf0a4c1478f1097e70c9c3009239283d19ee33d8bf3037e2602728c947038e256a713ce131c2309d423c423381ea08cc151933e85b344dc16c4e0392ba2bbc617929f184537565668ba71766250494f8bba9ab717442eb94fe82a305442594d5581da055a2d0c2cd0b410f461e8948e9a930c7c7374d47864a4b8a6a2c0612871350e0d8914e8007068c0014c9381aa324a6a0c61b1a8d33161fe90a88a7b13bc29e4b2d8aae5392594c51d28752c9601b942c881f103c70844e18c261382313c17d0c4d2c7e02e940882b306cc0ac4b1787424182204c45308112c361b792ba960307dc9084af383463312571c4c121a52b4628c8ff68d8f012c36341e9836a03840bb81e8947b0a842c78dd4936f26dc1d594b0936f26dc1d983b71f4126de6a08fa29243203c7be4803821604248f943ef898210d41f7467b8382071c4a844d989221114822442b89ee126421183c9295106f62158921037a2c9433d81bb100613620ded14b163e350c57181bd164a19ee33d8af2924335246ad8b2d22962c7c6aa8b0d0906350c57184270cf64ff4713873d136e18b480c442b9ab62cb48a58b1f1aaa2c342418d4315c610ac0e4867b09fd200e5928d4315c635246ad8b2d22962c7c6aa8b0d090619ec57981c5124228f42f787370d6a200c2e48449162e12f48ef920115a204dc196830c9007356c596914b163e355458684831a92350c2f787370dfa2b8c33d8af3038a248423180f31d862c0233dcd491ab62cb48a58b1f1aaa2c34241844489b335246ad8b2d22962c7c6aa8b0d0906200c885867b09b22c942228af39c062ca46ad8b2d22962c7c6aa8b0d090613fc214880b15e513668a58b1f1a862b8c0e289211a8a2c046a48d5b165a452c58f8d55161a120c6a18ae31c4e1cdc39e873f0e821bf431686f90da213dc51e8ec3136e03cc15487550b7e13641a24e279a92356c596914b163e355493c8b0c9a8b452c58f8e03165210a46a28af29c07452c58f8d4315c6071c8a58b1f1a862b8c6ad8b2d1aaa2c342418d4921ae1cfc37c84ff0bc216ec85d4da5838a47626a4cd5b1a9136562628e2a9ab718446ad8b009b27139c9414d5b9ab6176c7ec8a3c9ab7350c571914b163e24840e28d5b08d226dc15491d908522bcc2be8b249ab7452c58f8611164a39842478af29aaf144c30e4d439a8635545864d439a86452c2428b1e9a87356c5968d431ab62cb45808d5712421d0c58b8a3d22962c7c30a832501023d1c96c8b0c9abb139c3064d5b9aae24845808d5989920c947494d579602185498e8d570e2e452c8228b1e9aaf355458686fd164a177451e8fff0976529458b4d55a1aa2c026a9c6e9074d3546139847a9a9f071c9ab4201844e08026a6c4c10189352e26190229a93350c5964d47898651c26a2c80b1649350e2b889b69a830ec47d74d3f83ea14a465d4d3d820a059a68ac4bb07a20fd2649c41508852c16177812089d310241ec80b509d24e6a282c5a30a09218e28e852104cd212606881e086e3))) (q (q (ReplayFast.packedGroup 6 0xc7c3018b8f0902391c5d348ed863e17f447684690aee2b3249dcaed15d2071481748ed8aea126c09d85fd20923f9c6ae8327063e0c8c30188ed15da2b540e286b3156215540ef893b090a391c574493b827639d2476c3230bfa23b490d8ade91db3f9c2fe88ed24362c6a476c323063e0c9c6ae8fe7093617f4824857511da11a42bb848f163523b677c813b1362071435989a30aaa077c73a46b386561acc70845759aba0c8c2fe857508d215dc5f5457589363f9c6ae831f11da24ec2ba8c72927703ec2fe893b091e015c4ea909d0d423e1249dc5fd2092486c60d48ed8bfa11a42bb8b128c9f123c411449b9aba0c9c24d80f712f625dc2bac5fd2435126e07b8fe7064e17f42ba85fd064e03dc24d90491016261a24dc5fd06460c9c07b849b0c9e258419381c7091e208c47a464f864e17f419180f7093624ec4a1864f12ae123c47488ed12ad250e22e848512861c5c37e8755229a45ba4a1c48508ba353c7c284cd0dfa1d54a20909e9277248c824891311be24e624788ed838e208e154842923b1170e07f8f668aeb260c234857712f9126e4a984690aee253a199c5e31f6503de24d83330b860afc07b8d5d0bfa427434f90290aea208c4768fb30b82135409d931e91db15bc24d4823a13a1aa43a088228aeb0ccc07b85c3213a1aa43a0849b1fce0c9c4768575123f124c2f748ed866603dc2e1909d0d521d0424d8823891a4b9a24dc6031c8e126a327c6031c8d126e19980f70b86193c84e86a70ce6126c6ae832711da45a441148ed81ee0ccc24d83272536170c84e86a90e82255c4b6880b12de40dc47448238bfa4a6c84e86a70df225a40e283e987d24942327c49b066603dc191864f25362f8486a832317ad193e6ae8323064e126c19985c301ee180c2fe8e472536427434f908920520afc5ee8949027631b224dc49b1fce0ccc2e180f71aba427435487410c9e208c09d8c19101631d481b8a1090470ccc07b85c3213a1aa43a0849b1fce0c9c4ad880b12fe40dc476464f866603dc2e1909d0d3e40a47f383270c0617f4411864f1c8e18344b584cd1f0d208e19980f70b860afc24d8fe71aba306426a8fb310164c4a327c33301ee170c84e86a70ce6126c0b5806d066603dc2e1909d0d3e0afc8148fe71aba180c2fe8e470c9e30d432fc449263d193e301864f07ea158c1e492e51f65126e19985c301ee3f9c6ae83270bfa25f4639813b213a1a7c814860d099a126c2248c5f21aa311a2e1c65f08960c7c7f385c30d622e6a32fc333063e3f9c2e180f7174a499c717865f17660c7c2bc8bb513ae40dc39b8bb70d421f3e28b926305b5197e5db912f1765170e3e78327063e197c07b83330b86120c49d8823175217844e9856d122b0aa48504823863e197c07b8333064e3f9c3e785c31c5e179c4058dd48b870c9c18f9267127607142e147cf8cbe0c7c19980f706464a6c5bf465f863e0c8c32f87ce826b070409a816702da13fc061803b1cb21cea3e7d0d516f9197e18f83270cbe435449c4719a1aa313a32fc33301ee071424885c38cbe0d2485d86c90b8646b232fc5b9038a17bc39f86f912850fa60e1860c86670fa47f3831f0bfa1f3c565849106661c6498e904486670c7c7f387cf15961244193832315823a4c6ae8ac901ee1ce432f86ff0bda04d43ab83330bc204645638823159d1f3e1f48fe71aba0c8c07b85fd0f9e2b7458881bf02764104338866d0ce61ce481486cf0692183426689508f9f0fa407b849103821ccc6ae832315b63fdc1f487598b6e16e46d247338382124482086710cea1ce438f85ef0b6e13fa1f4cfe7064e246c1f48483122e435448a43e9864e3f9c48d83231222179c0ef87ce824746040de40f781ee1ccc7f38d5d064e1d6409185e7063e0c8c48f91a30aaa077c1fc8d5507d2070473a4d558bce0c9c19189110f9f071c3e7455582ae03bc0178554923f247c1938fe70eb21ccc1fc832315b2071c2488ff70e661d6474d8d551359247e3ac83271fce1ccc1fc8485064603f448881c7123e3fda1fcc3f9160d402e2e187649aab15b44058b0a923f1d6419388df1d3615b4405891e81ef1d6407b8327121a1ccc55a83231fce2abc55c81c509063fdc2b889a28aab35540aa926b016206d4620855507391d66079860306c21d62636c30f18da4daa3acc3230eb20c9c3884c6d8792091483d8be48e6703cc3994759a01603cc3018361020a1d645048d5d1fce03cc091860306c2402c082875918be040462d81c50bfa04ec3ef832d065e183426688c1918220623acd00b020a180c079875906c2048c2fe8c6d0406426435386a90d421be43a086c920b24c7481150599fce281c4058c61206f17842b685eaa047071491f5019838a2062636c75918da404e2bc91ba98db402c08280f30c060d848098563241228342b68c6ca027180c1b08fe7202646045065013a0261b2c39c85eb0bc24604636501390320714806d18118c5402e193860301e61d641b0812301fe23a4805896f0bc215b42f587370d424264101896d230225c2805c327101625b27c2c717038e3e12801c5fd26393fde2f7873f0df217f47c2d31d09f115d62ba88ec9cc741ec6314951893617047fb48c1838a1b24367866f0e121be46db849d09f618a605e86288fbf23041a3475981e6179c7f386030eb20d8498747598fbe) (ReplayFast.packedGroup 6 0x15825c1c25d06312df612b8316959f0c7497e867e918b164c2cc82a12831224e84a9216902f15f423485fb11890e1e28d81ef070d18c619588930c6240da0b1c8171b76058c0ae8d60959303dc14049e38952278a560c05d00c635a2507c4a508324e624f1c38513b7135c82749a588f646d42eb895a80e70fec21690ab00e525fe030805d00c6361a46ec2a911b925a67e1824c929b0d9c4a6495ba66e4ef24a6c40b20fd25162ec845b88b611640194943a2aa02cc1f4493f8afa44ba49dd1fd070524d6110841b1c2924ce024821291eb07044a248ed825204b46cd48e38a4a09542ca419b82563af20ccc1990342066c0d38e708333238c0cc81a31c51238e70f8e1c91830c7c12b827c89af135c18d4775883638323b8c069243d1d2602f87488dcb0ea490346718bbe43ba330c31d0625197e7dc8fee8aab182c7da860c8887062c8c9815887d30354221426d8e422a2a09ac257267d040e35885d30705040609b87de81ef04d419380f70202155409a810101ee0c9c4b389871316145c91c83e913121dc43ba831f128a040c300820b04da23d41e98033127e4e244994555930e46044c54271a25216fa080cfe701ee357409a810304e20c7c0808bb90c06155432f80f311d9197e4bf8c788aab31e409d85fd08ba04149e6869f0d4e40a43398942820303dc6ae8135020609c418f81c50202197c2aa8e2d142d197e32f813b0206071407b8135063e276c7168271063e197c09d80f7026a0404082845d1fce0c9c16d82031baa46045df465f84e2040408181c501ee357409a831f0bfa34f4338866d0d4640a432f8555a79a2ec2080c6031c8e0402197c2a90abd040608181c501ee357409a8271063e17f462e8bab141e04ec3ef832f065a040209ac10304e23f9c193831f0646180c2fe8e470aaa24ec09a88e2820318342668f730202230209ac1c501f6126c0ef81111b820bec16e8935265a121438286fd0cc219d43548717026a1b9249acba71cc22e2c2478dca893703ec24d48e3863e0c9c13881030bfa180c72385551276238c7f3832303be044402b893491c7238ca4f88e8926b071c49a89571cc225b249dc1030aaa35747f383270c06391c1388323127625a40ef8111038e24d607f8934927f0caca1486af0d9640e249dc6031c8e357449d893f181a015c502493f8bfa398462d493b8aaa040c7f3832704e20c8c08281c50c06391c0ef8111126b12146e545559aba3f9c1938603063e391c0818271064615545d68a1112ea31649e686a10d9206fc40c45558bfa180c7238555127e2e9408281df022206fc5d98e61171a12246e545558bfa15544b580ff1ece12244ad8e6112f9155609d80fb1eb5040e1388fe71aba0c9c18f83230c06040c5c18be9129a04ec7238bdf279a1a7c35390290ce636a472783c900da0fd45ea41039aba0c8c0818beb0206357419185fd01ee2fbc73084f3978a015c4f141038c060c8c07b810309e6391c5f344f38bfa180c191831f064e040c2798fe71aba09c47238b7f027624d407d81c103be04446d68be11cc2155249ac1030bfa180c18f832707d2391c19192251aba50fc0aa8b7f09e604ec59e8be313c24fe410c8be11cc23a145e183b31cfd13ce723894882073f9c191832704e20c7c2fe8103090224d449d84f31e6a39844a7493b96f639845c244f382763ebc9e684f326ba1a7a49ac32301ee2e1c1938953027611742fe931d1f0e3d34385410386460c9c1388603063e170c08187550e0a1bf4330871726964cb438286750d5203fc84e82db026a24d237fd1370ea909c67f38d5d064e0c7c19186031c8e09c456c8adb12222b7456083f9838224ea138c603063e0c9c37f8e471fce3574191827107f226c44d789a5135a239449dc485205d193e5649345160d0fe62fe83f90c9d208e2df934109f5193e5658ac7038a2b347308ac30902208a1fcc2a9037e0d24364866f037e0fe43278e61162645bc8b443f996220fe4820464f837e193c5758ae9090a24ea138c32704e2237a48bc32b206a50a2138c2a9064e0c8c7f381df1236180c1388e47122d09c60e38327090a3b24138812312392b26247848515d1274e7088db9285125be0ab815524d603bc01780b1073a11fa37fcfe71aba0c9c07b831f0646180c8018ad312462c6409d8ae51642071437f871709f6108c58190d5161e11248b5806d07ed1bfe5698923163204ec5728b21038a19bc3848fc91f0e03cc1b08b0e87d30fa437f4951836a055237fc5fd0c16168c0de45758d6e1ae437f86730dba1d5469e84f31f0d0fa619180f70aea0fa42fe860b0b462ff21f4c57501ee0fa42fe860b21aa168c62b449ba78e45a21f4c9511fce03dc6ae857509360c7c1f48bb917622eac0e2896f0d920d2415489da92df1bf43aa8481172a202c5dd43e98bfa427434f86a7205219cc4a1813b18f2071484e86a70df217f41f44943a46631e4984931e91db0d846324575928623b424d85751fce0c8c30185fd12de274c079810506c23edc23449d3934611a42bb8bf0934742743538673038241024b7c5750936250c476896f12ff42743538673037e41024b7c8ed12a303ec24d494389363f9c18f83230bfa250c4a8896f08d215dc5d9496f88d241242bb81c5171e208c4ec4951a4362e124a1c5fd08d215dc7f3831f176617f423485772092)) (q (ReplayFast.packedGroup 6 0x108443c4d578b5616a405a4d4f9a9e2882179c0df05e5353e2f38d4f23f535563cc88ac9a9f158c50f8d41872e5112510c571144130be18f8f2090fb115443e453f899214fa611c3db0b2530161938bdd810213240c840238916008a163c4c9058d2f2672b81291dad2e3e16481b7036a533c17b4aefa4d60bda53bc31d223e43cca25917090e7177c439416982d2127a4f9c2d126c91d669a7860a81371d6404d85df180a29dc4aec4c51ffd1d665e48759013618445778bdd13e51d668a58759185e12446114759a2962f744ae8d410eb2308a577c5df180a365453b49f3971e2f244ae8aef065e27ca6a0cc2f1792257461185ef038a1cfc9208740995317f43054b179efe36347c68b171ef131d60a287e698db13ac05a4c2d864a131c2ef92fe8d0313ac34040a98152064a615d43f209d2d2e71985e304062d2c85d4c1ba54e20ec608c20317c703cc5d64bdda5be026a5eac3d50a092eb676192a9109d2d2e153884e858b0c9c1624acfa22e09e206dc24b25e5026e06d809b0f4230b204dc09b01b7036c608496984e6054c16892e8839f35040e784e30c5d073e26181ce802f005c4b44771802e1dc24d2c0171349251600b894488b7005c22d495b802e2b3a456c01712b51b1e00b86c68aab005c2aa489f802e3e72401c017100513a600b84e88cff005c33f4391802e0e4244cc01723e521f600b935e8de3005c3784879802e4d6243bc0172705208600b882090bb005c92b484b802e5032419c01728a1204e00b93ec8fe3005ca1847eb802e48f23f3c01727a51f6e00b906e8f8f005c9ef47b5802e3ed23d2c01727cd102600b84088863005c2184799802e4e52217c017085d1e5600b92f68f1b005c87b470b802e363a36dc0171abd1a4e00b86928c5f005c88340b5802e02d2019c0170065167e00b8fc281af01dc06b4511837e0d2206dc0db2296380a06dd14b01b630148ef8321185e14446118c1b0892167a30ec53b1c29167e53b8081185a397c12b8fc51d9a2d2a0e7c0170c26073a29fc01701023b0c71c926f20de064a289c345048a0a9c3ec40db980a036c3958c2c85b3112407f82d92571144691b8c22861b50ac30542c7864e0204937819307924b6a06dcc1114ee0b1c06d86110bb630141918fd91a9a2e3c60d895d07f2308a163cc1101b630145c78a771836176c3088fd917922bbc4ae81bf1f5d036e60880db183630bc6168aef21e6168c9c68c2a81b7304406d8c2c858b020413f40db980a306c6178bc901b630ac2d1879523f614141e484490492133424c925d0e1509262d1860e81b7306c5c78c2f089221dc2b285e104921e5431785e901e61cdc53b86fd0e12036c8f2859f008a1bbc24c849f099a04dc09d860912ba17ec2fe8081032509266178b8f183621dc2ce80db246e1e3206dc5e1089218bc2f487370e7a1ad437e86c523ca011416285c70a2614441bf8d570db6036c865830d061e0cb412442c58e6214fc16382c506ce18723cad2370676308a3c9d4451fc214123c6d14b18451e2618f8b7c8f03095c96482208efb45dc1264777a74e42e23b4c5870a551d8600b845b27d600ca3a8c5d90a77005c65442f589ba47fa087c5a323b903ae25d860481cb169c30540aba2820c02054d3b70329026e2c191a680a7189c0be810d02220394358404f81a248d200bd1c123b6005a010c2bd01e63eca00bc0170f4a1df47ed885d00421e4c3ca804f24e10146192861b03ae0d7a027c5e30f01008e07f901a8043014c028804f1179005e3e391c1002e14ec1808fdb2336217401087db0fd61fc41fc875109921f9a010d1c10f8e0c0442e919b1fb6005c29d80211066227c24880230ec2132443e4023a0361f042f085630ed22262010c48501fe4a6c4258f671159005e7ed8789015601440278021002e026c087876105ea185401182f70eee17441a9409b8f124704054809b03ba013c18080ea8f1302ac30a83251bb21812011c01700461e24107477780a21ddc11b823d1bb51e260558323002e008c32c86048eef01446e682391ba119166ed82371ba113f625f80c483b7128c30640ab83b602aa15bd3551bf102ae055878d0472469415b40ab89fa1e34055805123723bdc8568ee889fb1e34055864503b642b415b8239047a204a158c1310256368a0edc02303b6005c10982b109fa1f1a322c1db05621f1c01187770c8a1e623bbd1a50f1a0144099861e8c8b32ec27ec57d0609076e3c6900f0152026c02781db03c246ac3bb8dab2372191411b8eb083b746943da878d0f8e00840ed84fd024a1e2415b8df90c72501c18247898f1a403c43c44fd80a2013ca128e4a83b71ed43c684fd055204ac09987c7009e38940ed8304856f1e3402882b702563c0c11b8f1c856f01440278e35046e38ea158c023002e0adc3c68051013602ac158820f1ddd19160108fdb1ea90ade028878d0156026c15b87c709fa013c154830503b619143c4937883b702a404d81e1280e076a5d4c57d27c5219e190914490ab018c02f8e208f33013c6ce478d8f32215480788670f1a15f43d24867a726014c1e148558f8e179c1824333857a0cca427c32701020a023e3c04f0042005c7ed811307011e267ed91b089fb1e2427e88670ae240fc42780531ede137c29d8fdb10aa120c2f7873f0df21f1c27b44fda07e470427e4b878b46) (q (ReplayFast.packedGroup 6 0x3e5283fc2a921753fc62188ff0a0e345f41fa41b9816a31b40dc506f8e422a8a836c5990b26169c7ca4e259c4a1662834cc6b090a321a7e9cfd30c15418e253860ea0c316542cb852307b9417e238860ca0b305540da860ca08b16942c94f37a912011c2fb4ef7878e0e542204c23851e0a3479b453b9dee01a429d8c23006524160e389048ddf10a43774b738aca2dca5afc5e10bc62d7a713c4b91c4d24160df890497eb2fd44a981c7130540fe2468a8092a72fd44a94e29826604ac7144459829a12f422c83db096509962918265201d40d6a31946128c940bea4382789ee3166478185929c9b39347b84bf5838206fc5fa5023a73a4fca0a8c02f09720f6c0a8501d8b4a4d6a80bca5b151a2a5454e83f9120d403e1e9859890fb0f4c83d443f80ca10fc868477f8efe21f221fc06b0132029c21f83f09f573eac23c4f419132158279fcf411e7d390e0da847c876f0edc1dd8e4290fb147492a887d00653f2615c8f4f11113eee11c8d9e9f5314747fe43b79c860ecc1db8fa89f5702c482d4fa7885227f2721ce4307620ed47dd4d63830a03220b1c163046e358a7c6d4030d0a4cfa7c0c9b701353dde35894a10b3d3dd626283f49ecb3cb40958e3c9e830edc1d98f3c9e070a8412f4ef78b2a165c035853a9c873eac1dc8fa6856f0adc11b82391e050ade78e823d1ded04960928239056d04966f481251c853cfe79f83b11e91306e79f83a51e812fde04f80af03b909a6134932497e343640ee4b61807200dc002492196c20ee41d88f78901f24844078f7497b3034c2204b6f853a16b229ccf811e6614e47c94b619f1a0ed47bb4b43897a395252ed4a116dd293695985ea9007200c9634a25a1322cd2484c9091ec9273607988d0930301a4032910292635244a418909841a005a479c75501e60b1a33dc20328f518ae2bc8a2489fb0cac81c415d865638440ae81d4804313f4010848b16c243545ab402189fa122c248862b004213f424891c50bc628842f587370d422fc44c0402189fa124424580210c57452c63140218bc6288422584c7049a00840de44fd89fa293451084fd139a2d0c2f787410da21cdc350862b1262144480781bc8c5713f40de862b26462d82315c4fd252a2d5a27ec62b09fa28842f185e90e6e1a8448444fd8c562f6407b8a210bc617a43a086d10e6e1a840de8881107623cc84f85df103213f433d462b97ee2f6451085e30bd21cd435587370d4206f460d8a21133e29743154c1b84b22fde0de8bd91442178c2f487410da21cdc3508c1b24e630e451085e30bd21cdc3508fc91442178c2f487370d422f643a086d11836313a5ecca210bc617a439b86a117ee06f4939883b254e2f94079820329222f62807c0fb047a0b6a801c0f71ca93fde0e3881894d307045344fef8a2a3ff2315c5e3254e18ac11a930a9fcf080c8d74fdb909e013c1624f218af23c827e4d2a71076080c07984c71ec93f0e13f928105013ee6085810910412b8610c8ae098db13b463642098c4608227dbc0fd01fe244a7b7c0750169242648481bc97e322040de47c79ede06fc9478bf08cbf02cc3e346318a2a197a0e5c5e10c6100260478008818f031c0e54fb58af24cba6a5c61b1a951e0618f878087a312ec1e84d4381a6350a6ddc6131b752b0602f8ac08f4b52643d24fb3805e47b23e3c0a70f8d3e7605793c489d3114c27442478bc6091a004c08d001100460cf8010843f08dc10f4f7f877251fa0e5c19f03951fae97e87ea94bb0cac52e4f6f929e071c4be4909a59e2422298c4b70a613d6ea1e860c9d370e5c22587d511a128968b29329265d23c62b2857111e1288651085710aca2892510ca2110163a6a7a6c9b1090626b279ac1c109fd3cc62fd87589e430e5c9dc851526564592726c12b1c9938760db860c9adf178c2f08b729ac7429c6b18d6f1cd52af62f18abc96df174c70e882096174abc5854b5f96de120c5af4ef9805e11549b24ee9864a07341af4ed7813e0772767c48b12d53b265058b5c9bb7376c13c4465820a119275ec5df097e3fa2758c30112b525a60da89689d3715bc2b889f49d2717746a64e85870a0bda73ac3271ca939c606686249cbf4cfc83d8e258b4a0f7213bd0951c49078e2ee8d4d04ee078a72cc7e703b20c8c1af4e578092012c0ca4e4b836e0bda717c03310424cda505ca0b1c5e26d62b889b49bb31d64725860a9417353c2ee85e70ac6282c22588d11c8e119c29584c71fea175428a8dd91e620bdc9c890f29c970a8c17b4a0ba29638bc50d8571256a282a4f3c57113cd38ee2b183970785207e27384b9103d38d643c84ca9c5f353c28a8e2d8ac614aa17fc4e705fd368e261861b202d282e2b28a0a936b15944da4a1b8ae215946d18a1a93cf15944f34e0d805e007c7064e25845a0a6c13c4e1f813e02cc2204e1d82124d8270ac5dd0a2e4e22706c8150ac6380e410852a900308b49c888009bb3037c086804b1bb1376e94e827c9bb3158c2334dd59bfe04b4767465f8a32197a579c16115e5374680e8efa9b77138c3064db9896e18126d1c48314150d760e6835c8a0f0b2412c92a122e249ac2834d9b8bbe11342ec4d95808e0a0223fc5d705da11fa6c7c0f704fd200e26385d3100609326b4c279126609f20abc0e102ad358688f842121e5269608e89a48047008c9388bae9abf) (ReplayFast.packedGroup 6 0x31bc0828988a2932a44082890aa28b0c8c33f4ed782762c621acd0f31ac243a43ac8b6f1dae0d6289bc2cd277d44ae8be83e29027204c894c10b26c10d76192835c87a70f4c937511d8592445c18f84390eb1445e16487f6a213218c918855c9f4317447ec489f913e0e4c7d0510784aa0b12850c3d300651436264832121424a8c28650a1829a42821fec4bd02960ff2871c3d30a464cea868c3250cfd42f61e78415295142ee945904ea07f167c3a843f38992444419286151ffe17446af80811d86506c07083f306bd357e30a832525d610e488f8d5f0c150fce306860b036a0a74317904f09520fca807cf370d8d31d663a88c0a00b47bc2ca825d006514361ea850c9f9f122c2488b06839f16542c993dd217501460e780509e6f00c49254ec9a17230ba72cc211017536eea249403165101fe18f82570bee01fc6a7c4430fd52f5e2ef895c96e70c8c30d8fcf022d1e061ea878085ff00bc0a941d59686313c5a18afd03aa258c5b98c4701762f5c94f8c3705fe30fc57e896315063cdc24d8b9c83ab02ec5a181d50ac600842f390050ade14742d19321013507565a180bb17ae258c5b98c4716aa008494f8c37038a07541958b9d1e6e2a0a5b9cb4315fa2d0c8e28873a64630da2bac2cf0ae9212e309884a865303dc194426784ce3f0a425cdbb2172182a3d1c51d10ed1dee26682488ec3282c5b946e5a4ce3b222bac5250f45054622681508a7f07f4186452d864e14fa1e2c2390789148601292948403148410044438a46403a202c0991cb106960d2840480a7011c02943fd98721d821e2c3fd0dc90e16082857482e303040b840bb817614b45a18d4f217a0e141e282af21e60a742f3884b064a447c2d18c6d005201947e143c5a1e60a7415a80d5078a4c9c86543c58bce16242a683be870b43cc296829d1ac22d0c6a790bd064a0e141e28833039a1c2c89543c5855e43cc14e911f292a31b21c2c0bb0a5a43cc2f38b430b020a7430a8d4f217a447c19282b521b6074c06a80cd0e860f141c288730ef50e160ca818b088617fc1c284a723ce0bda3bdd27d21a10f1688f8325059243fc17b8475078a438a296cb4321e614b42d18c4e8a5b2d0c6a790bd0c2a351c87980c9039a179c2c0877b2172313a05dcb430176313a0e7c2ad096a073a05dd03f0bce2d0c6a790bd0c2a339c15780bb21e6168c296943f217142f65a1914b223e133485e8c469ff7358488f832328de40048b88b8f0fce093c7fd8280890f121c41351039a921832876c2bd057e26ea81fcb43150540ce2d1833a817702ec2fb806518e940be9918c689e6f095ca448f37003e23547dc85d5295d3ee6110893507b931d612b8781292e30bc20d8c7499cf0c94180835a98a7336411b8cec9887524c8be4c3980ce01ac2584b43a32e048a435c3271685203e407886a88ff154423f464b86423b32091c64b205e0c9c67381230bce0e0c11285d51891224e182889292cb04741784225844a09da039c0bd00e5192e091896505fe460425b8a85037a314c07b85e10bd61cdc3508e4711a217ec3254267808e099a17fc4b91c4e139c17f92c722e6183a325c0f321d242743259141173d224e18f88931d9925964b291811885259625b9181187206f44138964941f164c507860e99cf40cc8098ce69d0b174c7dc936099cf40bc8c08ce7055a390e30a875899cf40bc67383250bba0a0430a818306bd368e0ac8e8499cf40cc809914b230218548798d6116de16b45fb835f06462a12621c48b18712d5e8768b6f21e5212e6b092a1028a212c4ad493b9df624ea100c2cb040129de721904e8e634c3417845e98c3643cc6b08dbb1cb242e2287ca772541048e091918116ad0cd62ee8ffe85870b0c187412382460cd48c08021098e17747ff8a848247460461c848b230230e425b85e30bd21cdc09182bd0706143c3988ce7230211246214ce7a05e0cd42ee84bd23023ffc0104b538bba368a413c105104e49942f44335a3022d5c8c08335187212dc2f185eb0e6e1a8409191811172259219ad1c519ce0cd42488b52866b178c25b85eb0e6e1a8409183830ba60cd2673c4b7230217bc39b86a119cd40ce2f391aea05f46045424ffb8c2a0d7c7fd944d0e15339e0de896511022d5a22dd03f14dd08561ea821504aa00cc22d902d19cd2e1e22b90328cfb0a3433e4acf8a2e40bc5c34225a12a0894567502f8a9a3f844444267a05e189404f826695df2bbc88d50ffa12a0c4a6efd2ed062512de2b19209144112be25b84ae9ba7377c11b8dd2a1f73ec41e0809aa1a7024c869905f25d143e68aa84ab0f590a9615289a08ef7028c04c80a5014e45b43bd50f7885e0fda878ca9d09062a322a4c5492369417e82f82f6a1df153c9f250d18b020f1c86850eb80d2019404c80a522391dee777877aa1d302bc3ac50e38b0a43867d8809aa1b3168c99f50d7a91642e2869c0930c15165e15c8f4f0b2d43462c3809b1f4a458c865c3b7013542f626c8962854b0aa4536425b84b60a9285dc3cf016942e62d385a5016907fe0ff830ca16b18549e74ecf89223b3a855c5a32153500ca2950a7838a10a424684fe91cb239476850a3848a0f2483d507f8906178483f50a187aa12ec9fd84b10ba6181c72d46b3838a1aca84fc22f1f1a0e1a84bcc87130e07145fc508f8ac644bc5105081a67a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f60998eb48fbf3ad43a5812d20b637721c3c38726511eb665686048f47176c30891828f1317747ea43f387e63ffc88881d3039a173485c8e5a87230e4434987ac8e2b480c98746d98326091493f449b857e17bc3e0925f09361d02187d09d0d3e422415f8327058a213c12282a7061e494409b81bb17b9040619581008d7f36ac0f0452d80f60a02290c07d07e912de10184b68a273edc4ab80fb15d10f4e47480fb13590dd63cc82ee8297435c2d640ef81de3b0c1938bdd01c2019c9b6808102960b143ec91b1219e345482785211ea9052e0778ec3064e2f74070837500ce02042ee814b23623454937917d062249b4779414b81de3b0c1938bdd01c20dd4033814b2622474a0a5c84f05320c9c0778bdd1d8603841ba936d0bba053487c94fe81df052c07783750bba145c77d437587a6145c91c948b2362441c01940efa6ee0dd419384c90102064c0a5948b0bba145c35f80ef2059052e9bb936d26fe49bc1ba83e51c724db42648fdd1a86052c2894375a6da49bc017801f06ea410c0f080af231214b235fd36d0a2746c47ed44dda79a1a7c81490891b52428c6fe4151955205445de88d70d7e31521c2c14d0f11054655484dd070a2fec0a88b7706562cac0808c5489bb0e145fd815116ee0cac595898909ba32240e286b3068e04ec3648c810d42427407988d5229d13764c4838517f605445bb832b16561c5470881370276320426e91f50db231ba0a8c1511921126e10186d117c50c2e2fd832700ea519ca594101820203cc84e869f0d4242243648513061504062648081064e3b0c0c981bb020105460a8860b0bf22aa447188d7191a315428b923923de35520a8caa90b4e05443d1849b18aa21b493747a39656262438a8dfd02763204554830711ae323462a83d122b91c5659586b70d46427484c8c5501e6453c1019491191905462d3838517f62cac1228151093626248a58c89038a1f7c62a813702761c546404151848a169c184815109372aa4193838511ae323462a851710fa0b143ec85dd247213243cc91b10bb242b47e54151870a2fec595830711ae26248a58c89038a3a94637849b19020544646449b96560e1424d8bfa8db34f3434f9089116604dc09d93af19010e1662a8385177a2aa446b86bf991a3e6464846bd8c2a440a1c2c6bd13122aa464685dd064618545958c9118aa03ac6a68671190232246378ff907091af664691db18a905b607d8881038205b2347c47708fa115c89d465b9e9208e47b543538a9e0a8c8394339981a2bac0828958866f0074a1041b384b2048e869831d22e20974a2187a3066e177428b86050bba0c7416490ff293a4a842d0921705ee17641aa81b31c5e4cc40c68e5723aa048a19bd0d314160c74a2187a328de40f42c08211066e336497f4337a8860c7416490ff05ee4a843d190d328de084481e94430b020ce432d831d0c0a282c16490ff060e0d0416e921706a60d5419b8f391e3e3b0434786bd0c8200fc6c2812d18ea05d46f6433794160b7419b8f631db21b64a198d91025a31d40ba8e06866f282c16e82930d7e0cdc0d5819d1dda3b2c238823506623b4477546bf84220b7435f908d1dde473219cd0d314160c74164944321fe0b7468d8ced05260ce435f908d18a6473219cca0b1a360c1c1a082dd0671434ea37903d21a6177455350d3863a4bfc3d1c5ff28de1e8ca39850e8f471e8ca379443254205dc18e817302f617fc16490ff21a51e8e18e92a128de17ec8ee85ff059252740a9818d003600bc3d185a0a3bb436c92351db864a177430a8fd4a3b30c848a08867029247548e94e2f8bba38ba8ead1812621474e4108382a3970c748db860b223e47045b7809f05420d7c13e91c9830614028e0d1b70eb146ee07f8485245e3e128dcc6111e8d268e07d89a2a36f009488151b5838a04149284fb99e6e3ee2654cca91d99464e8c98a6aa36308341058032a35b1e5418d46d9850e08d48e643a187421b628d5c5d90a52484a36cc6430db20d9c1bf4fa58c32032263ac90703822a721dbc3b722c63e923cfc61518ea440a1c2c2bf02761e7c1c283c9061e091483d4fcda52e3ff23cfc10502761e7c9278da89f33145c12b923908861e54a574ed38c3617747e64ed18922122c5034ec588e23fd21e6d1a526c60f322d7c9f50c8e3b442c385892892168c76991ab235e3e642d78ec4a357191c7688587021e264a768c64713ee3b44510912f23f546961fd8722a33b0f9c3024dab83624a0a6cecd9d1b5538a61548a64979338a45e4519b84a209fa872c0b321c9369e9c281311b4d457e0ca915f0325212642480af215909eea01921504f546668be83dc9ca34fe4912471d9ca207040df8bc685e7104c086879905e50d8e38e85fb06c54436210910ca32f140c0ee5193855226728c7d48322d6045a129c2530401013e13f804f0501461e9c892249f8746047e14ddba12a08b49ff809f1bb5454e8a98382a2ff14644b2517ba77200cc106846692cb1e644b28032a2db08348d7516b8ba648e42cf51698826461a8b2c4bb2511457e0d68848a2bb177428b9239042945662ed86111fb103c616680f086b318548688358889b11342ef92c325b9366e28b8e5a8efb41cc15192248973071c56f4151889a12e428b8d9b02a21df43cc5153809a208280fc137232905b680f816ca29f) (ReplayFast.packedGroup 6 0x37f4122827f07d6398a0bfcb0702fa2d6c6328a8b201a080ca3d8a07144215b40878c6082fb318c5838c65141605f45d2817f0b4631842f085eb0e6e1a8484c82032302317a0bfc17d174a2c1c62f8c3511120f2499f82450a2e1774545889501de366c8f7923912d631643cc813b0bb237f4223902a82fb445c545416f93e212144f64141886a35fa08dc141154e0844248848b153a2a3408d8e468283464c15983051eb9046e26084c303a9028e30a9151056901ce5b78ce68027028c08d913708ce01cc0098e0d2362282c8d389a0802705bc08d800305ba0e7c05180131b1a05047a8416f8236119c03991370092380a009c0a30236119c00182dd073e43046c6912f1ef200dc59282690c6a18dc7af90670cd20a1c10d801306fd028e08d8073014600740188374814701cc23380a3041a45fc29540a382364c6489789e516ae0aca039c11b00060b74033806900b6019403588151b1a3d447c48e9501720a3403980a31ca63e4c0d080dd080d05067e88b2480e7046c98c8141000601a440a8f51051a01946c680b900ce3a540358f892916469c051807311b611d47c78f9109220692051c0a7014a028c04c811b2632052a0a0d48b11a5046e405846703de469c9069073014a05040b782ed023a38bc025820d0236282c4d0416f88ce483478b852a828314ac233920d20e602940f791a722fe012c08d8a0b0ad2054208dce0102623e3a071c1510cc60e6c6ff40c7804e00b44d24073a7c214e2008c49507c9000e00888d71d6a01cc7958f2d1eca04c40d78ddd228e000c06381e1207a4c3c225865f24c1031e46b8eb500e63cac79681311bba3ef40bf8ce11fbd000e0398f2b11ae3ad400185031e5e10d427780e31e2a3d9479681311bba451c06f81af018e35f405c8f23160a2dc49c382890235000e00888d71d6a01cc79580c71afa3d940d78f2d026237740718f15228e037c0ee81e102b605bc1a08e7d1e462dc4001865f1e222f643f890d51e663d547788efd06e5038e46b8eb51eca06bc0398f2b0022038c21a84330f1a01cc79588d71d6a140c79784ef1eca3cb40988ddd228e037c0d780c71afa02e47918b0516e24e1c737811b831212bc7f08e7d034a3ca2071c8d71d6a3d9479681311bba451c06f81af018e35f405c80731e5600440ee815b02de3c8c5b88e7d0cbe1e345ec8f1121aa1b0c7aa8ef080e701cc063c8d71d6a0d946ee9053008e05f431380111eca06bc8048feb16e60772039c0731e4902f6446900e80e70ec46be842311ae3ad40638073014a038c856407391ae3ad4039819f012e192434b872309de212405e90f5035e3d9205ec2ad11ae3ad41a78357012e18fc791807319c207343f380bd052e3ccc3028edd0f6a106c0b98ddd1e5e3ca40a08e7c817b3c8c05e805d11ae3ad400886eb0236069c0d18f2f1c7a39f420c80e70496102458282c9276d067e46b8eb51e4601cc05e805d0022067c0ad922d0c7e1b4c15a90db05060a64375811b034e068c79783cb1c7a39f479480e713c6092a0cfc8d71d6a3c8c03980bd00ba00440cf86f50de61bb415a82830dd6046c0d381a31e5e0f2c71e8e7d27aa3ca20cfc72309de2fc2071cf2300ce01a403594991cfa3c441f88830818f35f406386430e25031e83e908b164a3bf41b28ddd0096031c6628f271eca11cc8c440c79bba037c7b2407388020ffc79987b51e5d004604c809d01c63ad41b78d7d0022056c09687df1bba011c179401180220dbc6be80cd1e2a22cc79581a91e5e0ffc0718eb5033e01cc33b8d451e2207f41b680e9013a027c09687df1bba0b24023825f00ea0432039c36f1afa033478a81a91e5e038c75a88b31e5601cc063436f83523cbc0718eb511663cac27a8aa881c7038c6ee836582623cb2071c09d013e02843858d7d006e00442eb83af11663cac04c8ce101c60dbc36383651e4a025c348837e86df027404f80a10e1635f401b80d1075e02dc77e8b2b16490db6065874a83133cb40c48f6483533c944598f2b03523c9c79691910e9106a623a8f64831304c41258ddd05920622008cf2d002235f4065887c80e70d0c79140119e5a00444598f2b1e4a3d948c88956802322cc7958f2f002213c479640119e5e00445748d7c802301cc7938f2f00223ca41b688b31e560ebc792803d234a462c37b401191663cac1ff83af016e412c4598f2b07fe0ebc05b842d01963ad44598f2b07fe0ebc37b86f320fa06a490580108353033478a80a119c20a2c1428f331e22163c0d4917d07bd06a60668f15050a3c441458f33116628f4795407391663cac79783ff00e62624794836f16ee35f40668f1505160a140d48f331e221bdc3ba908b147b01e451e8f251dfa003a5bbcf2f15d322cc7958aa987fe1c4c3248697035126264598f2b07fe06a437a86ed11663cac1e58f2480e701cc3a4cd7d0196235c75a41a9875e22cc79580b7085901ce4598f2b1e5e0ffc1d780b700ba01cc71e81a91fc501ce4598f2b1e5e0ffc1d780b70142027c04c89891d6a539c01b80731e520dbc55487491cfa437404c8ae91df92cae6fa863695d3039c67084731e5a1b1c0988ddc95530ebc4598f2b016e3bfa039c03711663cac1d7807293133cbc0cf805d11663cac1ff83af016e3f8a1d7c8b31e563cb41d78f2492af11d479348d782663cb2459cf2d01a6)) (q (ReplayFast.packedGroup 6 0x364c9a891b9229a05bc4f789ed0b86472c4e84127937e049c03684f50bb60cac30889d1230627aa093c2f913e213d44d4806d0bb61e3c093835513da131c225824d0216042481e80f313ba3b8415d82bf0ea2274412c8803095d0d5609389a905f227c403680ff085a27bc25e84e706a910b64d484f5265a1c1481e86d1207627721aac9a906aa01b2093c4f5024e4a0a1aace171c2610b44e84127824e13d403685db1c9a2f246d382fb06aa0d3476d412785f226a4036847108ea1f549b089ed02de3812036c8e709ea0be44f88127135240f403689be824f0be44ee89eb13e2026c27a8611024e040c4f691bb13510be627a81c389be4a0a093c8e7040626a42828127229627c2093c127137e4a9c35086c90d4e1be427a81c313ba01b60b6806d09ea026c3c7899313ea27ac3cf90d51b2627444f682c513dd070e0e2834903864a0a093c4f505f2277407d81bf05b61a9c35086730df21b241a49283099a14e409389f08a730bd44f7899320823dcc80f89d08a0b191c27ac9eb013627dc27a89a913260c8c2ee80ef11ce3b4c4f8929f12ba27b227ac4f513e2026c74980f7132513d627789f113ba071c27a81df060a16ba27ac09b01de264a26ecc27182a4a7c4af448794fa03bc60543e7a426054a0cfc48702b903ae07583e7163903ae58d819f16424d240cf8b21091628dc075870106462bec8b28d59289e2c4448d815d0c9e52920cfc0eb0e7a178490e40eb9362067c1f38b1d01d62c6c55c81bd0432427c180800287cf06f4a21848a81d72c840de848b01d6510c58e40eb9416122c51b85e101d62c6a0cfc48b037a28dc57d8d5912364594588861925121b143fc819f15722c6c28b914d236e24fc4d88b1d213e0dd482c8aed0ad2179410c813b1cfe0ec474183e70b260e942ce8544891710d457d44678dfa1c240c94435963606f456e848b163a28dc4d882a901de246c28a92390bba1fe42d194490a0a119c5ea810f229a238c12283c900662c441ba8b211df604ec84d839115720574813843489730aec2ec448b89162c6c25c84dc89cb520c8b586b089bb2bb429981bd0a2e0f7a25cca3716362bec077891b09720dd42458add0ff218446c981bd1622145c1ab815d0c9e4f4225ccb1b15f628dc3fc84b8891728dc3fc848b16362bec25ccf990379122e58d837509162c8456e8533146e520c4d881cb157206f48c08801041a1fe4624879921c62bea257c6112239122e9a48b1a88cf168c8f74435941617bc405849315d903ae19185eb0e6e1bf42ee861515f619c48ed80eb02ba3f3c48d94a5162110ce19286151a8e0d7c0d88d5687a3112c409421587a20852216c13720b91026a498294880f182c88f85a309ce141a200c27329010ffe18f9435290609dc1708eb087e707f48c043df873e1da21cdd2f922f50dd65d9839b06ea4d245dc437587960dd456543cb873620fc5d98a59176e2e6ca4185171c2a438c91c803286eb0dd44eb43af8c22467a1cdcb8d00ae275a1c8c4c512610dd62f38375176a2cdc28a857106ff19ec1c1437597662ee42b68b37176e0dce33d918086df42e430e436d8b3a48921b2c4cd223d0d5e33884c517e624c21a7c611257e0b2482f43478c2a46821a2c4c11c550c669d3911485e720dc3ae42e185922bba163c2c720a2458a163d0b722c508c6118909525790b1609d84dc856b18142e8831283b318042e8831883a307640e890b509c202d2146c0fd01f62ad20e4c1c91eda13fa141c13b25a207146db84cf09a20d1c1a4832d09c909a6a1f8878843717747f441fd8a2e0884105820d291a0f6c0194175808e03840ba810c835b08640014193889223ca068c17f14722bf40de8b090352034488b810f0f022aec55e8b131f8a411c224873701e609a48b740d182fe2c240de8afd1472034407981110102226c58990470bc22c8ca21817f16122bf40de80d114720444040889b1626112419381a901e61db48a58b1b097213fc2db927a81a305fc5668afd037a03440c941a58e562c4a0c9c91d22de1cac5898733034903460bf8afd03521ff40de8a3909920c9c0408ec3032606ec0d680d103fa2b7c1f99213015107f656692851576282c2f7873f0e821be436883490b7613fc0d2d14b163503460408327109e0b148cd80d10f1a0e4485c83cf0c123fc430a81e082ff21cc0fe902f02fe086c0d242698e120b1a10dc1a9222e01fc1018e3326462d720bfc1a9043603cc0bf916e843746f437287c082ff21cc0fe8081064e132415f81a9032604dc0bf820305aa38cc81886a9048a1d042f78a2128921d820bfcec30376132419387bd03ba213c35a82a70d920d24419817e83fb4c8c54641dd89920c9c04086d9058906a68a58db4834b4c8c5d341a18bc229342a0417f95be4c8c5f0417d89823b1a0aecb0702ba05fc5d2817d17be18442ed8a8b140e0aa42af896b1fb230d20bfca8b02fe0b243fb8c6282fb05f40bf419f85f245120bfcc5f02ba05fc30c8e61140e015c607417f96b6281c5ef82a918be05fc583815d1c620af41018345280a1b2c630939f0d5e0b820bfca8b02ba0cac5d2861102fd06261068e2e82ff46dc631417d82ba0be444a914515150576632817d16b6178c5458b0718be17740bf8ba5186a03bc4b5908f28f6470c2f582030e6e1ad40ae8bdf06463ffc25d8c590276) (ReplayFast.packedGroup 6 0x37a40998dbc851b049408c81111b3905f611b8dce824b046404180e9207a429430c8e6102220d4409282110519049608c903d214a020c30c8e6101d204441a8817d069a0b4490682b1024a04ac7dd42d18c8a03d413c417d82fa44ea15cd3f901ea1652146ce510c8905f60169213045e1912003c119022203a4041903d214a05f418e86191cc2176c88f80852932364c91282110a8a0c5c0039226809b092c6a8847c800f175c2ea82d1059e4d941c9864510ba001c026417d81ea483c33040e98c32020c730811901e623448b7408581ee18648818d931f3a1d62041c1190c3240f42ed808301e61a4404288d10cc6144c06682191e7e113c208916306e241448e58f36819b0a3449580ff1219021630c846901d20214156858323021d62042c2b9019a03a430c80f7207a0d7c07b80cb22763fb400d817d01090ae607988d1079a45ba066c0f3019a429415c834b0c3211a481e858308f613c43478619207a00b432a468fa14a1864234858306963f0a278c24b062a17541c1447b8c3211a42c183cd8c620e0a15ccac901d303cc066c8d11201020e81e8e510c3211a408c903d0bb60ae427883cd019a020c9b2847b01d21a62041c049210a40f4852849708ae1a8c1a683230106027434746a3a07a1864351913b06bd1a8e81e90a5092e176c23e8d9d01961402066c3cd207a125c32280cd26ca174c30c84690706160a066c0cd00ca006c22b808308ee0ab463643cd8c3211a42c1903d214a125c1e686af06a20d2c30c85db0d460ab413f86c3287e1a3a361c02d27d203a45c3824b0a2e5412351d03d214a125c1e683510c32176c86d868f170e145c35146afa07a42941a586c306a2125c77c861908d2176c2c18529170e46c486d868f824236721e6d03d092e186423485db0c8a0f3434786d308fa11dc2eb86ae8da740f424b86c50da635dc89e8d9c8da718642348529207a3be42ed80f71ad62e1c8d846c58c32231a347d0a5207a176c3478501869a1402357c5db0c3211a481e869908ae195234cd1ab26c90f3624b8645013a0f34090845701d246aa278c119207a13c430ec41302220e749ce844b1f5513c630e84f08d2f027405091330241187623a92828b8b130410d44f1857242946ce8351079b08e415842b9823240f415c84971bd20f34099812b1b7a367c0d7868f01a6465a24bc65f02210f36852903d0bb637846f48de71bc604cc8c88dbd000a0d3434780cb0a010ae615c85c522c60e749ce80b1079a044482d9400879b37846f48de71bca37ac09584f11b3e0f3412584971b61171601784131bd204cc0958dbd2276367a2a1c3d3184a121460941198232356430c84690f4215dc627412f856e04bc32242e581d249520b7c51d0a9a3f842c94119823205bc6ac8057180d05be30c8e611ab2313208cc2e50d2e05bc08c452d864a4e020c2d0db1dd105be852832502de0d4489a861d02de0ab430c85330eb105be299861908d2160c81e9483064a176c6b5818502de145c01285d929260b4c7e480e927d1061622a8457236214b4019416f8a66186423485831cea40f4a41822f064a176c0b78479030a07347d24185a0b6048407485d90a520a0415b8645030a04bc30f416f8a66186423485831cea520c2ed84eb23960c346b1942e8233015c81e85330c3211a42c192df0ac629c4520821902de1a7c35381190dae17145a98a75090a4ae20b7c0ff0c324274528816f14dd0b9634b91670afa1abc81e92df0ac62a34524821905ca1a7c35386d70a86171408c4543a57212148a58a9c85cb40f42be92df149249cc5464119857a1794355869925620b942a1844702324132357d1670afa1abc81e90a5064a1b0c30e8c4e8d874bf40cb461d8c3250fc87993510c391abe30c85db1fb11a5e6ac86968d47028c04f87588d2f1864299903d064a1a4457e914b01d64d243c492df0876193c9838f4904322aca348d03d1ca111469098f54889f306c1d983ab1e75024e228844f2362024a344d2590ec91a1684e8374828313040a042b18562049233dc0d31b3919de2c685ac8c8b191411e82391b99199614e92248cbf112c3ea419b8336388a32bc90514d223ea31cc0c3017235d20b0d09906e9009e16e806700d201947508f591b323e7c0138af31c35009e7c781611cce01a47ac82eb1846019c9bd802705ba18e46c492df1ea918e67a58f0f276233fc773416180d23d640338ea1004e0b7439d80dd0cae1a2433281611c363e7c9bd90e7051e3b9c0ad86391e1d058616e80671d4201946cc806902c24dec7a24649941617aa25bc5e30d461ce495384b70bd5190e351873920160b52139cc6d250508c62fe83210c1a039495f834f04e608c231fc3230ce10f4e247848902b903f61e980fd01fe237a30ec5a710f1170e2618e748b6f080c0798103a9222d0a049c1031685013e02780928b5f1bfc41d455f8c2a46da1f9d48b07e5031e00d80c68a43132429043878d0a0e1a13dd20d04f50d5630d8354872352841c8454592d225422a0c34b1bbd14e67ee90f68a0f175c82f450592a225ba26fcacf165110b66da9068880b520c4844355813a1012195c1230a0d0be60828449263a3eb20b7c3210f12026a093d14b13e2049c4ee84f5135201b430891bb25be27b2093c127207a13d2093c99309ea049c4ee8619135201b42ed809b2296))) (q (q (ReplayFast.packedGroup 6 0x79c34186870c461b04103833d24a20cfa176c1e111a2012c2ea917702160bb21a5ce250b290cae16682c90712310482742ed83aa3142168c2d501d507860f088d0844b148c28b852501ee043402580470216363c0ef85850449043601992fb021907860f08ffd0a4a0b4428b8fa901ee112c2ef80bd04ee44b43a88047238a042c3588d8f0b1a489413942d99cd23aa46b68ead1d463abc0d182930c5109ce0ea81df060a2fd40018ea7046e280a0f0cebd207a0b447fe85250a46098428b8fa901ee112c2ef8273023e078405e8585225a1d4408586b11cba0edc05d8c2115ea2e5461489a312c107867d480f70896177c05e912d07a207843f38581072a0f0a139c0f704e50b467fe85170a4a3ea407b811d04e70bdca1b827684c303dc22585df275622a412b80e102ea1b1c6c74225860a42542b38f0711c907866b584130d8e3654086418f9ea637020c0c0e3291602940c0880b1e623f720c0c88701c7038c0a09181202618543ac809f21e635845b7911f0bba0d640c7860306be14040c08173030603c48a9418f81c618540a0918120261d6499e90e902be4d2472391810c2a1d6487982a31ac22dbc9f7813d856e267a071c141202646049a48305044a038c16492cb242e0bc46ae9095299e047408f89da81c705041c181412302404c9a48305044a0acc2ee85d30a36146478b813d12ca047408f94232722027c305860f03c217ec2fe84e70712063c723811104e6038c13085e1151e493454c422581ee0e0c112813c84c3098476789011bfd063672f8a84828317740a085d30baa145428c8517031a391c46885fb0d8e04746ec418d828214a428b85150baa4d240c68615223e376423a83c2831b145c0c681bd15560b1e9918a8e831b146c106830522fd05060a0801d041a012c468818d0c2a43cc88f8743099a4d2410185dd10164e4428385d905760b1c51f93ef15220b6454d42c78576282c9f785ef0e6e1cfc35086f905aa03ac27c81bb1baa07a61748d9c831b012c468820d003a17741019349101607a45058305058e4fbc0c642c798921cc49c8860e85631c8407541e98566012c15281e8851b17ec2fe865283d30c147ae81311be506362f787370e821a8436882bb05aa03ac5168ff7131905062ee934902824cdc0c6880b20e60bb4173889e831b4d240a0839306f2115420b8031263206340f4847684e7077c7a98dc11bf637cc1a1895283d34c642ee938907260de482880f708aa105c99b82c92692139c1c48fb3060a23440f485fb268e077c1df840f1ae209847678dd484c33d4ca2d8dfe83d3182c72a886d077e103c378942e831b43cc436820f02bf358488f86150bba0c8c3f3827d06be032c8e441418bba4e243cc80330bb207bc62482f708e2447a026d30f072e050430a90b5244e057c43c804c82fb13b49879203072e0b240be88bd05e219449f48229044e533c26b830504c2357c0c6417d859213ac276930f02fa3124164930f2406185485a922702be21e4935417d85920bac1cb90ef0c1617e4398854b0785057e987839702be058e3a1832a82bf096402690208283175c4f94139991e315c0778aaa824b0c0433f4121a23e43cc2d38c6c81fb329430240ad8742025a042c1ef1265020e0888f551fb235da038c09f219101062478124800f001c30c903d08d201040388083015a399407e81210afa049c04288e9138620ec35386f9229605741e9812588523cd2042c61908d204842be81270aee020c81e80ad1cca03f424481250272130425d848902be16bc7b389bb010a05020afc9c5142220ec21486a70df23cd20a0c9990b5e263a09cc127091240f494492a521da11941d883a51c320b1c707412591c216bc6c988ea8243020c0568e6514120484041903d0d8a272415e81411b2628643c38a128243020c81e8619015a399407e9049024e048424489c90b5e284c8b2899c8243020c0568e65141102b686a8110810727fc04184ef0c3211a481e857d0aee049c21d848f085202b408cc8d101d3187424b40ad822203f470c4083810627f48e289f8810727f44ff80ff0c3211a481e857d024e12244e085af13f628044ca83f309b501c600380711ab214b44fe4071800e01c46ac92df13f101c600380411ab240f44e083250c32176c8cf934b13f5010600389ab000e356430c846900821864234903d00e2125c30e8577136501c6093861908d240f42ed88d1135a03f42448e0b07620e944d98e191c1e15dc20882c7015a1a5c33d40418afa26ca003c0070c3211a42bb857b00ae026a003c119000e43544688e470c0601043138070808340f485280830c32001c225811911a2391c074860321aa398438d804106a20a0454140e9849607a423c40718c32011ca42835e80830464041839f0c323984003903d21aa234432f8469077a0cdc1178e5d08260e541ee80d90e36117402080e900e2258a074c1331af501c60af81331cf101065608ea30c723abc7348eab1d5a35b41fd804106d24614754837d00e204e4a0886d481b3258c11b80d91d6e39ac75c819b231a11d475f40d98266360a003d03d051a092c09280070232044407480830c3239842ed93db04e6084432290db1ba60484016801b01b24e94158817d03d60b4439292cd02c50b4611b8dae84e7429481e8125000e065c30c80f706be0abc15682728563) (ReplayFast.packedGroup 6 0x18442ed805f00c60184912814f1d1a3a5c2358fd31e0617cc74081f103061ddc73b8e731d2208d41a1878a829f02c405e86110bb605e40bd8604817b18442ed806300ba01846c38ac11fa64a0c91284a70be62312058d2830372053c05e80b1036a06c40db8ac1180a3e8a05ec1b9017a053c02f805d00c245640b993f5005e0e246b291eb244905ce2ed806300ba01846c38ac1209e3bcc253802d0bb209dc308830d0a2e22d443087fb2376225a05ec7a30372053c05e93050bee009461791731f7102f60a7805d017a001456083270bb6018c02e86110c0a05cc6b9806300ba365a05ec0bd029e2b040bb83270bb6081a05ec1b9029e0a0420c81d90bee00941eb804b01790a061f085f70336009465d41b9864e176c1d7414f864e176c308919f0502184402f8063029e210445387fb24421ae47a386dd1b52225a0a7c2810c22053c03a80810bb6520c0c18291037209bc8c041b9a9060a4428b85db00b641ec1a5859522fa4c0c2d381b929250a46308805f00c60184982830d1d190a060a78081064e2df44454261905648843f0414f8c22053a0eccb0d07c5053e0bd83270bb6181208ac00711b204543e941259b521c1c727411584c21dcc092861b00ba01841918ebd11420a0435c816d109a095c1488db903b2325c402814f022a041465042918ee6017c031805d115e36a4387867504e50a06130877300be017433982739c9e2012130c12516a623320b6d221100904963a18125000e22bc402825502da228212ac0ff090a1ffa0b6c1250e86001c457880500ba177c61680190ee605b44d188290a1e2132125c8bb244108962a7939082eb1eec3d187ae824b001c46141199f8220f427e870c822f179c08d410d9956328c2da8cae81b712ec7ff40a78d0a03aa027c0f5014a03dc2ef91c504e6013c2048117098e30b408c80a70496036c8af808104d64744a24881f0695036e05380f7022e47142638273185a4bd42ef80a5009e1024225810b021205d408686c704aa363a053c0f7022e47142638273185a4bd42ef80a5009e1024225912927ee036c084810d0d8e441c05340db898e471406d411981ee045c8e284c704e630b497a85df014a013c204844b0232049489493f7033600cc08480db81b64d1ca00412584e6045c61685df014a013c20491c501ee112c9b0810b021205d40fa810c8233045c2ef844b109e03bc4229014822f029407a8119022e00642ef80a504e6013c2048277238a168c335851d11c600cc1728efb0606077c8d941178032013c13b8273238a03d4052844b0bbe007400d82d30bb23ea408b822520a9045e07a827704e60294027801d00360b4c2ef80190896176428b809b05be471421d82fd1241006613980f7003209dc05281248033006408b404f84e6013c30a8c2d2205013e139825701ee112c02784c500fe110c96087ea809f09cc12b80f7062e09cc14091df01ea471421d8277021e00942b3857f014a0c0c07b84c725ea051402785d504423b247f08075162d013e140814904e603dc8e284c725ea3d1c22585df052a1d44130807b2582013a140c2730896440c2fd833084ef191c00380a505f509ce052821b000e3b7a10dc21b014a008407b86150ce2221c05280f70436049401042678fd60bfc18b424d9dae2b4a10dc0f51862015c51341f5a18e0a0207ad2df01ea2344225804b2312037c0fa80a51c8e17ec7bd8303238a077c14841f5800e07d472380a506020d8a0fac8d101ea4b7c29780a51d36112c8e290d50bbe07d400382af04ce41ac2c041f5a5be234407a804b1c8e17ec052844b238a077c7bd83032312037c14840f59c8e17ec052824d1ef6029474d90d511a24b7c10d8e711b1e03d412681d503e9093610d92df21aa391c2fd80a51d3623448e280f7000e0abc312824d0b02099e77b83c2849b520c1ff8fc2843703dc72392df21aa23442fd80a505021894313809d20b60a4410d800706020a4210dcf7b060507d617e8151140606b45ac419b8062029a08bc0292916066a053c525014d02f610981f5014f09541a540a58026036438c4099823a0bda009c099002606648d74013817a3ff404c80130a32112c87e819901b203dc1828117014e093446a85fb043646c405287588437168428280f0822f177c2638e8523c635aa053c099017a3ff46c486308133112c08b8180802702f47fe851b089643f40cc80d901ee026486a88d1022e4b7c00985291bb6099c4ad8272813302f47fe85190a360664178811d043612fc262809922da259204cc0190132029c568843d101d086e225824d01ee02f47fe851b0a3206648b6827712ca086c4c04277817a0bc408e8ffd0a3614640cc80f722da2594888810c840f18443024199817a036407b844b1c8e4b7c35888d11cba17ec2348ffd066e34fc13381990d2a152c170419981ee43f413b82e0817b175416680bd247206620f0d33907c2106c0f040bda5be0b3416582c901b203dc22585df21aa234405e826683c30b2c16680330732147c23f8f408337084c89640d981b20784166819991a205be225918882af01ac85040d9a1aa23440f082c90216012c2ea9177008e389c0ab80f705020a9c8cd91c5006a007c07982ed1c8e001c2fd85f508d20ba41739155117a3f840b79023073e1f1c00381df033222f416e82d901b22f240cd829323ee)) (q (ReplayFast.packedGroup 6 0x36a435a866f0002017444187e92442393c41783850ebd002e031805f0e1236a400486b50002016c2ee8517010e03bc91c800a810f00043f48883244205aa005cf99042a0592004c7bf0f761e9c031805f0e1236a43e186b50cde000402e92211c9e1ebc286874e8003000439b86b5024a23242ee80010e6e19bc05e87d1063e05dc06288bf1b8e1dbc077888a800302c405e83410042288432485ef0bc21d348a5800900020b24005400d916a120c44b400b8162002c0c0811480174e3c7f7928c8013179c72e8714800302c405e8341004219242f0874d0bce017c0308175000208040068009001605ec05880bd0682008407685f9018d002e0588a2100c6018480394f91ead002605880bd0682008432485e105ba018c030800b02b203b42fc80c7200e39140048f12801702c405e834100420b74005808f00be018c02e80611aca3a3473d90070746088c7448e8b1d1e354c345400d816202f41a080210c9217843a6805f00c6018405780b30b5608a46d1817d1d19000605880bd068200849188001001a02bc6d1400d82b248c46ad82f6800348c40ba80b1017a0d0401086490bc21d3416e800d04c6218c000900723d61582000c00b0002023c02f8063158239dc740826b04463a4434182350411003605880bd0682008432485e10e9a0b740438091011a023c02f806301660a642d5860f02fa39dc7488e81001208d4710800d08ea3a620bac0b1017a0d0401086490bc21d340ba817903e248c49d19065285609bc05780b31b462b040bed00706ee15820bcc0b1017a0d0401086490bc21d34510805b00c601840bc85f902fa05640638399200e3d5c4bf85490a9a01248318876818f05640638a7682fb02c405e83410bce017c030817b860a3a1a0bcc0b1017a0d0401086490bc21d3402f806300ba018434080ed1972359474683ed20a20f92076c0b1017a0d040108a210c9217843a6868100c601840ac8c2b01da4fa40178457200e0e5c67a872f1ead05d68a580b1017a0d0401086490bc21d3451085ef0bce17ec2ff93cf20ca05d40ac8c2b20b24fa49c484c7072e145481a41758bfe02c405e8341004219242f0874d00b6017c031805d00c23594746804907d607848954115892222d205ec0b1022a02f43b2879b0162045405e87650bd615bc2b2874d1016049a05ec0b1017a17843a68175288606f20bac0b10bc21d342f180bd02ea43cc2d1882482eb05d405885e10e9a045405e8a0b0bde05e40bd80b10bce016c30a911f2296101c052817c82f702f4423817981621784a21874c82eb017c03092210d721b74818820302f217040ba80bd00be018c453911f099a12820bcc0b10bc21d342f3880b235d05d63a180bc82e748843f641698ff6488442041658e121ad402f806302ca05cc910816882e71c2435a8835244205920b4cda91071059602f806302c9045639b86b5017a04540b48175066a05dc2af85170d6a017c03081730fae0b0c3ee41778e1205dc45584bb111505de02f80631b52013c44e41758c2a0c8c02d88c90ff64884420879f04ae440ca4b817b056905ce35a92210d42202493192a682db20bc1c8883482d31f443e687ab0a2e0e0c39b86a104064a9c3d341658fda36a43f94115822a02f2092c1bd2442211a08ac737022a04943d38737037a02c4505870900b6017c0318615223e17a426680eb093a13643f9886b0ea5049639b81150d6a48840588a0b0e6e1c2402d805f00c604944238615223e13343d785e906ea127426c883910d61d6a092c5dd00b60c7416491712542048c30a90f3223e10e49a785150fa2357c20041158d6a1fec91088410246232205ec7b3022a1cdc35a80bd04c2445c4324115816202f450585ef2296029442f848310ad02f63f087b3101a02c4010805b10c212dc35b82611f32214a058c0b1022a02f43d940b1817a1e9c05880bd00be01740df80fb02ca19cc36788190ef102c605e80b10e9d02f605e8277229605b4058811500be018c02e81250fe61f843a980eb0fda11240e28168824b452c05e861102da02c408a805f00c605cc0ef8111024a22440ae88571b8e071407d866d1b5a40a49b74125824a228c8dd8858824b017c031805d024905ce8a5816d01621d9c3b582550ec505b66c980bc82d720bc1f98884817b1f4c46c80bd02d619b4844816d109a1e04447416b817a045443480b10ee6371c17a88c2817b02c43b9811510d2017c02e88af017a371c461816b01e605cc40d88a082e702c43b9805f00ba09cc05ec05f00c619b48148da902ea1f4a058c0b10fa620140b988af02ee1c3c35d80bd2442213205ec0b1017a20a43e99117027105de02f80631b5205d602788a082e702c405e882902e6219c4264173822a02c443488050fa6017c0309221049640c435a80f304061b245d6888e817b02c440280b10fa602c446c80b1017a213401288cc817b02c408a88690202223a058c115229602f4058830702e9053e07f815c817b4a0c912814f016202f40b98b1f260618442ed805b00be01846c9943f25be060c736817702f2496ca498ff282f342e4204807707b905de030805f163e364c91285db02ee162c9c4934d025a36ca0bbc06100be3a1c92d8ff305d249f447641738c223f4c2c79224829f02f498180b10bb64a0c25481b5094e3bcc85d85d90a2e1f3205ec0b1017a) (ReplayFast.packedGroup 6 0x38416a916b097105ee0c0802082f317ac39b86a12302522c10180e105b603cc202416d8ac628842b885651a822852070c5eb0e6e1a8484c893d01c22e8a080c10302b2452c01180ed17d630fc0808c73009e316c94d8483253e03cc4bb8ec303762d2c5b3911718f904060278baf18e6316c241929f12ee30fc080849b14162d9a026c483009e2812011c0ed009a008c04d8baf064618540b68179040602ec338817e82f3426435487410bd601cc26a416d8ac628842b28d4118f501ce24885ee8047008c02680ed00e60dd40b6929f009e2e8a0b6c93d01de2e62039c0ed00460134191807302da080c30a90990d521d040bc89fb142219c48ed8a05253e23aa0bcc76523c205de405815482db18542ee83232302404c1c185d303fe09e4156875880e703b430a80230646017c60c84f500e6080c05d867123b6303419c929a80e703b484c86a921e61d0460f85a3206e3072011c04d01da3af4039853d0046316a039c0731d7a14f41918b531da64604101816d13aa24f45d1857101c105b684c86a90f8a27ea039cc7d0a620cd2026d14b224e00bc076805f183e01cc893802f064618547ce875902da447c30a860b08420c8c7ce9127068e5134349870b009e05cc02681811e410136893804d02eb0f9c950404d809a2d9c123897682e714d40ea416da24e18541918f9d02d3447c1578c6c80e7449c1918615223e182c6af84211f4201cc85a843310f206d49e080ba80e7447c30a860b0842449c0b6802f00e50566081805f184205a40ac416d8592357a0b5c05f184205a6641816918fd00be01786bc82d3157c4588c4521e60484772843700f247ac1f8415980be308408180ed02b205a463f820b041a05ac7bb8c4482d72fbc50b8c7f02d20aa462e8c4511623e6407781e3176225ec8da8c7882d3460463f416583ba18cc5d6415980be320a081c05f02062a6a0aac5e10a7a06045b44103820603b45398a67152a26644058a97206e1cdc3a08a990d421b448c08819040604b609682da820703b402f810314e5049684785ea8207040c54a4115a13251ec59a41039536049408a810323b629fa092ca210ae21594a218a148207291c481947b0666041410180f302062a2208ac5dd022a2a6c52b8d61030214f432487370d4242641018b4323020e0c1bb83ee822b06cc28740ed80be2bac57c80ed163226bc08a8919146a03bc589411595b60aa408a843509aa184c3b287410da20d240dd8ae2822b071440c86cb0e7240dc589880b162903b658c8af9135e452c0758b130ae2476c48c836509b1017e085805f26922c4a02fc0ed0216045402f861123764d248a58c72822b001c085934917d5042e0858aeb01da303430891bb22963062085c007178904269998a6681db013c539881715290386082929f05b6135484340c788524d4a05ecc4307b902c65a191d514ba0e0a048c0ff245d023e2e4927a811b0a842c79446810f03ac9b882d080c7290ca3d8a3080c3273c2b289ca80bf4d2462d405d82aa054c00d826680b704dc866402f864a18543cf82570c1a30bc03a8317036a42e2006c3050019005e07981dc801b04440ef8bf5031d00265fb8692800302c40048737002e19242f0874d141617bc000802f001a40cc24887c8801b02c40048737002e19242f0874d0002029481980b100121cdc00b8a0b001a17ba017c02f000202c40048737002e19242f0874d0a3a458405880090e6e005c32485e10e9a016c50585ef0002004c819886f090621d202dc0b1002e002439b8a0b123d00be05880090e6e005c32485e10e9a00042d190331f6a1f243db8fc70ef1005e0048737000202c401785e30bd6158c2b2874d0a3a14ac058802f00121cdc2f185eb0aca1d3400b8001021e1f32017c7830162002439b90370e9a005c000810f23c21eaa00bc0090e6e02c400b88090bc61d943c2401780121cdc3568001016202f400b85e3107a17ac10b8563165215943a640178002017c03087d72062080c8c0881c801302343d386b52442005c3d7801700121ad4000802f040646040b4402f8d6a488422e86a105b603cc0b68168802f002438486a1011a005c10182db05aa03cc2e488d500be018c0174017802e02c400487090d422d0c0ea84c724ee021c190800100b623540a68459021604243ca8b830065005e00486a1002e080c16d80f305aa172404688d50f861c2402f8063093d011e1e790bd0b25005e00484c500021a8400b918124ee011c1ea8709010d011e26286a124ee1c247ba804711aa021a017c49f0f85005e02d86a10012023c00085df002e00c4017903e802f1a84004808d0122005ca4887cc802f016c000808f002e0974019805f00c6038406f805d20a6031c739812910a9031e2ef80010b223bea02ec05b0002097401980e1017a0d0405885e700be01745608d670b224b1c1814017857a171c00b800100b6460440e80c70066038418d4017857a171c262805b2922005c40e80c78162282c000805b005a15d42928201200a085c3a6859d0341024604680bd0162002435083410bce0b5c07994910235023e2eb82bb05ae03cc82a408d809e0022043c05f00c6127c453400ba302080c16a82bb0fed002635a800100b60024005887f02e620d47cc889680170024384805f00c636a40058087114e00043c086b502d1021e031805f0e12)))) (q (q (q (ReplayFast.packedGroup 6 0xe0203cc0090a2e17746c585d880a31d0c0048b4301964204828818c80131854a1f8008804f06448ba81948013009c00483250bce185402884c90c0a1ea418090d080a33964051807900a2185406e80e11442108c30684cd1f06311a06ec0790846014400486151e8e28843a180e10bde1cdc39f86f901ba4c7427b40dd98e6119c0ae407980a2002430a80a3144201e40dd81d301c243cc30684cd0ee2032445b8c470aaa1f62064c44509f102ee3f380b78c1a108430540a38012185405b80a3019240743f340b7804e179c180800903a60c9430a835b055a02dc05d912d0992037405a40e1809e36d206ec0a11fae42e42e686090832411203cc009014601e42f390f30142355c20f858121f5028e1928da080f31f9c0ee800880a3002402880091cb2028c03c833a814718540c240798c2a075c19280e1096a10c46a54027a296002419280271b42009c004911f00f2073487981d30ee235842f387b51aae1f642c080bb08820f1c06e4079804e00248798d61064a185489a80e104d1009e01380730e7e1be488f84cd001243cc6b083250e86185472c81b3153a01e406480e109920c9486d80a30db601dc859838880f3179c0dd93ef09f1009e6168009801205cc0ba914b21e6169c01386150e864354a1f901706463684090842f00f105d60ba80730e6e009c0ea82030d42068e57e9099173905d68a581730bce05d42d1851d0ab651220bac0271ade034400c85e7150628e452d90d522de10b480d417382e635848798b6f0c2a1d648a58bf706be0c8c55241738c2a50fc30a860b0b52002455283231b42355c3f3835502ea05561cb83be804f009c065c5e712b601740918300804f447c275949909da1f9c18e861506be1d0c7ce8c6d019643cc013817312b6179c1f393968013002487940dd9e6e3d3c87d40b7911a20ca004c00902aa11b488f4009816e002419194150c2a038406e81a30b5a107c87041a3834600242d281b703aa074444687e683a30024191861506bd06de2d280090346037430a832301c23b5405a80799dca01e42c783f083471854a1f40e1853a0d7a06ec41522960024191861507d20d7a013c6150f4a0d1c07087f08013452c51c80b70012026c2b58a49153a51ec10181d5066603cc483929f1cca2a32004d4151416447c8a5802701ba05540ba86030012068c723938e834731d47754175a23e1854004835e82ab505486540dd9cb243cc8a58c931ac202dca0a809b01ba00c41ce8fb081bb03744ad81230592150206ed0f3053a452c64980b7282a1854781875904ca165c87d4027a296282ca0a809b0f96123401340b7816e168c06e8aa4816f0cec05b40dda9460c8c05b84e10c2a07441af81e30fcd02de05b809b0bce185430585a31442124c2f7873f0df208047588a210bde1cdc350929322de313c5eb8aa4816f505404d87430c2a0d0488f90f32886133405b817520b2055459682f70a7e124c06e41558c2a1d0ca0a8175013602dc88f9443216a0d040aa4175a886447c30a8407171e05d47fd41558136124c26690592212037650582dd1f3e399c750937b1eb203741e5828f09b2431205bc0730e7e1be488f84cd288643cc50582dd216a1d0c1a0926b08ea06dc950910909263e7c750937b1eb2009c0d1864d07960a3c6ab86c109ee02dc21281548403247402080ea83c7138c88f41e1a13238cc59c41dd8c2a03220eccafd1c662d520bec17d146106e69539099166105860b080ea836b392c3064125824a269a043c6a1010e1bf433781b5124a2ccc4138aac836b426455a890d156e0a0c8f241838306145416490010bba48e4456417f8a2e05fa0d8cbe1036a2b645f28bd114ca03bc88b8b7f057e06c45f380730e6e1a847fc82d4836b2f845e88a6501de06845f381b1831e452c0ae41a197c200848c08203167a27842b8947b15b1063e27791a7031e2f0c2be8be0831f05744a48ad90e220f4c0e0811103be372a092cae1155d006e518801b23aa01f498a84c923b6423c0258423015217f44c68a2d024a0aa439e862d04e104960398125031e423c2f585e3145104960398a430bc604920c7c0730bce00748ea84c9211e080c02585ef0bd651ec1b0914b16c618ac5af41838416094a0bfc31f0bba095c49a82211f324aac8cc417da132294a0bdc5a30a2a0b2450790fc80e705ec8e2817b014a19242f08073153e01cc0be817b014a510c5504073941601ca0beca0b0bde05ec0be818121aa029422d417d82f6029408b417ba296282c2f7938f030236d20a9c7e301c62b5202ec615063a447c810874304b23e742768153227201720bcc5dd12750006000894c82ef000431041598002437a0aac001221500560008014820706d49414101800e0bea070d44d068d01368dd8c5a804703b408181590202452c0118c011686080c847947b03022d42011c04d063e008c07780e1101626047cc80211d9a425417040e181da03bc8a588711832256494f84e5181901368a5802301da013407780e11832256494f804f181901360768023229630045a1820302aa05dc0bc86a90e821d942f6804d142105e69538a2482ef19240b6c7370d4242645cc41558bc605542bc879302f5038607085fb02f64604101908f02f251ec0bb40e181c2178c0bb40e182da17742f587370d42400c301898102f6145c8c082030416) (ReplayFast.packedGroup 6 0x97418890710065005600a914b002e009c19080e10012179c08d82b30bba522c8978f8d04b6010c286918300c605240a280751a9e42fc8e94075899214848ea807d262a395c1e7853924c1018e070850d0012179c08d832100c60a348ea40638012179c08d80e1008b145c0f940438012005400b80270bce046c5a1820301c244bc2b18062804f0c84070815b0012179c0128257021e006c460827f20ee160450f82fd1ea2363474f800280370c84032807500f62df40a4814506dd005e0218327002a006c05180270352005a013c0e1049235ba00bc01501c2005c05184bd1872009c00d85ed0e6e1a8402280a70c1e169c0ec820304fe01d427440a78b1e183a022c0e1097a30e400484b126e6051c2e9860d0b26166485c824501c6078402292928147139c00b4045840603cc1854043803605ca013c015002e1cac070401b802e005407085170036009c1ea906d2301009e00b801501c2145c00d8b4320da0f642ee80271e0a3fd2013cd77041e0b4c2ec84a509560a34306401b81c2145c07792391686082c27383fc802f179c8a58009002a038400b801b01a203bc5a1819b05fa08ac101800309be009c021908f0bdd010e39a86ab00862b140928ab315fe50a44d540438e6e1a840dc402794362d7c2f587370d4205842418b9721322bda00dc5e70012046c8a5801501c2145c00d80270ac601142f5926300850116070914b0bce178c5af8b6321564c62021c7370d42058424180dc804f005489780e08037423c00a80e10bde009c00d912e804f1cdc350801501c2145c8a5926302c1006e2f787410da21cd43558009002a006c0d080dd14aa291451985e30666409441e84fd008619f200dc5ef0e6e1a8400a80e10a2e006c1c18203022a28d200dc73f0df21cdc38486fd0d420054070851708921d548c0820320da05f41e4842b1b52133409b801501c2005c8c08f95267e13242ee851720da310c079914b0012179c17e82b3003611f42698f5d0b763e2a00dd12525e5005e00a80e10166169c00b801b004e177499f8889017a4c5485f9180804f002400a80e10b4e005c08b801b8166094471c9060802f005407085a7015e452c0048e1f0992005c2fe801b01024914013401b89920054070914b0036145c99f8889070607c420787031aee02a200dd14b153a452c00a800921e228e452d8a6b151a4a6c1718a48802f005407280e0802b028c00485e7002a445c08d80a30c964f7416480090bce005c5a1817b20e6312200bc51706420b24975949b0992476402380b500ee410c9da40158146005c28b838302be028c00b80ef04ca522c28b80730e6e1a84101906d07aa005415d879905aa006a00ac15f002e01cc39b914b0bce080c051851701de41b41ea80a70d42058424183c92916177439f86f90e121bf42ec8447225e005484c801b030222b42c381f1289100562308463008a03bc0ad8a2b14ae0b5407c8051093e060416084d1027e2944333837b0029029e28b80730e6e1a8452a8a33011f498c84c401782be002403987410da21cdc00b81b1151a2e9c3508b092132304484e401782be005c51c914b01d6120c05180730e6e119c0d2401782be01cc39b86b50d42452c047820302f22a741e58017014d05e6004914b02be023c10184c9253603cc0b983270102457c427408f80e61cdc350816100e61cdc35090991416296c16a83270102023a0afd14b014601cc39b86a102be080c0d1820300e61cdc350817d2916145c2ee800900e6080c2f3873d0d1a282c106820b02f226ac56b82a90486085c0c2886b128a0ff430382cd0a75061626f912f030706042c3417980e61cdc35082d5057622b20afc15f16864c8c57e405189ee01448ad415f80e61cdc3508af7172e42641018b43186d028e05180090bce057c06881831125057e06880730e6e1a84077815f168505d603987370d422d0c101817c82e7002408b40f184060b5484c82db057603cc17980f103122e720afc203037a42645cf414ba916426416d82d51f360aec0bf41218342279ca3d8927168226f408285e10d11038e56f8abb204a2b32070c0090041037651980b7a8f6291203cc4c31fad014621386ee80573e9c09340138a9e43ca004d14b0026002402883350bce00ac18091228057014415782ad0c2a182c30680b7001201e4009943f18da052c3b880670056019403588150f62065c790853707d247c41f8880e80f3004c2f38eb08027014419180090c2a004c164843903064702009c6150012014403c8b430416004c186943f110e057a009c07921e635840048051066a1d0c30a948b0b4e004ca1f8e3480f318543a1800923b64164028863f0bce0604088807901e2522ca2180cb8b0e0e6a03cc615287e00240c080510bba01e421f815e80f307fc918850680a3014403c90d501470b1c0de408da53e2cca03cc0790012510c2f3948b0a2e452c071876880f30024a21948b00a2476c2ee87430bce185403c831d223e182c2a29227062e175c0468121274246048608587086e0fc203cc0092302510c03c85e30bc2292a03cc6150c1a002403c87430bba145ca218e2d1fea111c83683c90bce133405183df0045028e924849880f30144004948b00f2028c2cf804b1cc9028e004851700a2476c0bc80792886522c2f38121013e02742958587085e0efc23985e70602)) (q (ReplayFast.packedGroup 6 0x2b9c03381270d42427419780ff12aa46e45ff40a780ce026c308812714de1b241548511262e25542e18c0280f7019c03d827700f6026c53d85170136019c2ed844b11a21d1c1c1407b80f62904051807b00ce14cc0938e510e5a0acc2b482191e3e3c74390914b14e901ee04d807b01de029c0128c08814f026c03d80ef024e2d1405382a9122e2e22053c0a3178101ee033809b024e028c30885db014e01ec56a88510362251c5e68bc10a2e3e6491c8b7b042a0be4011407b80ce026c30885330bb60aa448b807b2296489494180a9015e24dc9298374815f38ac18f91c105423e740ed831680f7026c1548917158601ec0de40a9982a35245c540a780ce18442ed8ab1168e24a40538b4905ea008c17c8b2f1c5613045a240a7968e2ac4494810501362cec1548811203207145a286c924a21a845978f99037a257c5a688b91829028e003806680db4c1c075406780ce02340364075a8f616dc199406d80da29ec04d806d00ce309c0538b4d181203bc4af80750145029e0de8a2128f60ccc604820301e603bca48895f00ea3052051c0a5182901b604d806d0a2e028c03380730e6e1a840288fcd0705028e0338087145d02368e2805080db01b45208067010f013c028406d80da049c03391e10e821b4427e85710a2e0e0c101947b145e01ec561406d89ea019c03685170ae2021c1bf8ad4810f0024033407ba9163e64573406d80122cea033caf500ce01b44b0406780ce026c618807b18520bd461082c5238a305a03dc09b1862145c2ee8067060e056c43d8a7d00f6302c91c821480f701ec5e78a7d1862026c0338c2102760b143598c1701b22d3a033cb9500ce29f203dca7d181630c443d802f172a026c2ee861506462bd403d896101b619c461082f9182d01ee04d91db181501b6243809a80cf21ec04d8c311f32302a031c06300a231ac08080510c8e31aa031ca0900ce018c0d8406780a2001c6354063986e31a4546805118d62c2488b9159174e0cbc4b64061910201068d4804080a30344031914b00a2018403380751439019e031914b00a20184033806d00eb4a7c0de406d80a20384510914b001203ac0cf8181178d019e2f380e100e61d0436887370d4220640e280eb020a0b6c0c08fe680c7014407080730e821b448a58009036201840ae90191419018600a8051037a25c402880e100c600242f380610592312484a8ecd195217f4151934e80c300548a5805101c2060495685e700e61cdc350926722863f9c84c405180c600548a5800900c201440ae81b1141225b4633856d0bc22452028c0610012452c03385e7002a018c02882fd00da24bc4c2894f11de072c0d68941120e08bc0fc87f680db4a7c0828b6d14324a64642405180ce018400a914b00da01441ba929f1281014603987410da21cfc37c87370e121bf4350873500c200248a58067002a018c84c909d279a080c08380f9130a25f44a788ef03aa17842418205039240e440c872b033a0cb44bb844923ca01443cb84cf06d605da036c0090bce445c08d4067a29603ac004801500c2018c4d98b091d662b7c83f8b2280c301848a585e70a2e018c0c1852a80c3179c8a580090a2e018c00a806705fa460484f8003040601b403d808700c201d415f8e2d24bd021e2f382fd00060484092407b86ea1a94719808d12490186004914b002a018c033806d2302080c2f3807b213238cc15f86a124be1b24478806120324d9a03dc517247200248a5801500c6019c03691810406522c2ee80eb136a17bc39b873f0e821be4368807b15660854043407b89fa4a140e288de80db46041018b5f143617ac39b86a102c2120c0d080dd00da2c2c7a68ab503962b1a036d47b0295019e03380150012522c167817f2296018c2f38517057201b2033c5170a56158c03d80630466179c8a580090a2e00541c1820305fa000c05182b300ea048403380b7104e23747ae40a38a2e0e0c99f948b0bba00548a58f9902fe07f418f84cb0c0a181c03ec31724d64fca03dc0150012095c03182330bce452c28b806d8706080c295856300da0acc17e85ef00061cdc350807528f60b6c05b81052186238203aca3b145208644c6406d8a2e0e0c10185630562019e5af85eb0e6e1a84a3d82db016e041447c4063802a452c2f380d10a2a018c036806700ea0e0c29582030ac651ec5b180cd25a501d603a80d100c601b4004801500ce436428a85dd00f611ac03987370d42179c8c0820325c2312203dc5a3237e183c2fe8401228101d6068806300da00542d180670a2a222433585dd026a48e4471807500e6355445691810e6e0f6c8f7839908aa0cac35080f080eb018c2d188e301a2145491c806d00ce452c2ee8dbb0efe158c15d92630bce0b54a3d86a916c6473a036c5a31f69019e2f380d100c6452c0758009002a468c033806d260201d45578ad50bc61dec8084075838a1dec064406da296179c8d180d100c643641228015001224444869025121e043c47b406781d60024039873f0e821be4368806708521dec27b406781d6244c0a9901900d9018e0de914b002a0344070818109ba452c249800901c201cc39f86f914420054031849300e61cdc048897080c7067c94f92870361010e03e84c9028a05240a6806706424c5472b83f520861f6c85c93dd039e17544ed40178992052403383211a9e) (ReplayFast.packedGroup 6 0x348a042c533000200fc6658cd5078a16f42da8cd319b2153466d406b80d608f411c8cca80d7004c666823719bd01a601f80130bba176c2c094271a0a16ec69940018026177430085db00021604a1390951a0a01a466c8279047a2672034c0130bba18040f780ba80030004047808b007e15442ab8d330b6a34ea000c08f011600fc0008d271a5a153c2da8d2e8003022c01f80010a9e44140354001811e14cc01f85dd0b9a176c2ac8589073e000404a8d25007a0e9c37086e90c8218f404b8069193a021466d40958b6a023a000c01328fa176c69a8d1f05160004686830105d6345c0d38cb4811f022c299803f002618046828d010aa2153c0618cfd1a0e0ea404780a304f2500c67b82eb19f232cc14b81a7000233ea047c0130bba443c0428cfb006a02b464c408b8026022c01f8d010772019c2b185b11a0e155c1e0408b8ac600fc2d985bd1a6a155c69383ad00d70f04033403f811600fc2b183c3072e01aa045c0a7007d01aea2b803e80d308f4962403f807e14cc035809b017a0e7c0348cd319ae022c66880b3002633342ed90b1199604ac667830105d632c2034c0bd073e026c01f8533002600ec0478cfd1a5a344c11e80c10512016431a863b20ce1a74a358ce50a9e34bc0b880b719e634ac034829f0d2642bc661408f807600fc04d80bd017e0e7c29980130786023c67d823d0182016431a86df20ce51ac671854f071e3492047c39f0a66004c1b380c919f2025411b8cf719be153c683813319820344066808e81a30a5c0098001034e04c46598ca301be444a04ac03b073e14cc00980d10c6a1b7c833838b012a102c66f854f1a0d03461cf801300b204cc0478cc1019b04c40298ca281930d9c01d839f0a6608f406080590c6a1b7c1c640bf873e14cc0098d371a0634a401d823d0182348402c83670c6a1b7c833838b081634e42a78ceb012b079c04a40bd813617742ed80bd0b1234da05ec06707660eac68e409b807e026c2ee85db28ed026e69b83970136019a01fc5f9007e183205bc1ab081a0562047c013018202e464c403f80d6004c04594791a46341466c80c1047a023c2368503073e016431b86410cd200fc64d840f1a620da41be85ff0c0217e469b845f00a61eb2047c01328f234140358cd9047a030468d808b1992023c31d869d215d023e02c8133011d01ae03585dd0bb6509c0358e3b016d01ae05b85ff0c0217e42ef806b077a34dc05e87ad1eaa037c0958cb6817b02dc03583bd26f901ae05b806b078502ee6b4821080d7176c2ee806b0b02223405b80130b9a18042fc8301060a02ec175835f0ac2034c0d78d568177173c32840b7a8ea019c04d808e814f17742ed91fa80d7342400985dd0bb633dc01e80a71a2216242c083bd073e14cc6858d0f00d6000c85880b38c6a1b7c902406b8bfe18042fc806b026203f2053c0130b7233da04dc3bb0766348a047cd21076a34da045c03d00763342035c04b221d004e05b808f014e174400982ef06a202cc08f82dd00d614cc2ee85cd0bb6173c05d8477221a16241cf80bd0136022c0998cbc8117022c0998cbe8117079c11b821f011602fc83a8cc28137331c6758d1919ae02fc149809a817b177444687e7042102ee05b806b0bba176ca2a40b7811e029c2e8801305de0d44059806b0bfe17342fc85db0bbe44c42ae84750a164c3c0578d368167004c05385d105ed004e047806b0026029c04780b306a20bac05b8cc9025232da05bc5db014e02cc175806b0bba173c32891fa816701ac053808f0bfe17742e686010bf2176c2ef8d11102a282c74e91fb18d60e5c99080ff01fa04441ae86f1078102be2ee85cd0bb6158c89891fa814f023c3d480a3055a05a2047c0a30c022604867806b0bf218349e7862f02aa023a051c5db0bba177c0288aa6811f176c2ee858923f6028a035c5dd0bb616042fc943f014e023c057806b0bf202ea057c5dd0bb62a9a053c5dd0bb6509c051c3051a21026e0f3823722ae1972047c5df00a101ae2ee85cd00d201ac2cc88ca80cf452c051806700f717ec7234067811e01ec57880672436026a047c08f00f6019c05780a7207a2f2a053c0a7013502be033809b229a023c03380b300f602ba059c0b30406028c047807b00ce026ca02819914f102ce09390990d421b247fb806700f630948a6809a8147026c051808f00f6019c0538af1182630742a180ff1ece02be5c884af14f102a60798164814f453403340a39b26019a047c06701463b7a03dc0a3011e2984051808f00f6452c5e3407b814601ec0478067013614cc2578b7b15aa2f048ac89471346042c0a18bcc811f019c09380a3014e023c36480a922b220648a5871c8153023c39486c9014e019c09382a90ad2028c1598819037648943dc8a7b0b3a16fc2118511262e23f453a80d71095023e053807b0a661a840478a7b145e026c0548a7101fe1f3a054c09b0a2e28bc03386110ce20e0c11882032759023e053807b00ce14cc257808f0152026c91c806722b2244c56187e50cde18442ed8357037e144c82081bd042a03b2054c07b014e019c04d8533095e023c28b81bc811f019c8ac809b024e023c28b895f065e2e4a047c06722b21bf404d86110bb648e40478b93105a085401183570dc62e2c3ab914b0795023e04d86a1011d029e033807b0a6629bc2578b89014e))) (q (q (ReplayFast.packedGroup 6 0xfc64740d1954e12f402f4097863e025a040caa7191e1e04628405b97760afc6438c8f18a202044c389a3038203ec00582d709760f54353867300b6059a040cc51191e2a9c5dd82bf190e02040278c6b0f0e226c00540c98c262a9c03fc08f18a101f60278aa680372a9c467810f0036445c3cf815104f62dd417e81ad144500fe03e813717f203245938c51154e1cac07b804f001631ac01f807f177500fe040803f04064264818869f0d4e1a8412290290dae1b2413e8f8703260a9c98d407f80fe095c066c0431a9d01f606484ef154e009c3958c50804f261c593804f18d6041407b800b004e095c6a4807d0fed032664380a9954e03dc0548c50818f26dc1df8066818b0bd4005400180024b7200bc001002d01e600080788187000406d40bf80023742041c001010502f600084008177000410a40b780023f5a059c001233902c60008ec4815f00046aa40ad80024dd2054c0011a99029e000846e814700042a3409b800221da04bc00101890256000941c811f00047ec408b80023bea042c001230501ae0008b0080c3000489f405f80023ffa02cc0011fe901360008604808300042ec4027930e425c59393c91775008e47a8374803f007400f8526802b12ec0054013870e42a2005c013000e002c279839f0045002e00a8b13001628d40778af88043123c0334015a2960054009834100be0084549810900b100860098611001603bc8dc8c3d237630ca00acc730026184454a804f0099004e0208a99004201840138013138a26bc03580228027008401380610026005459f91e10e6e1a8400980210016299c07780251686080c0454015804215c40138061001600540588203010a178ca3d859b146a085c10c80ef09be2c52042c00b148e03bc5a8402780c2004c509811b16ce00848f087410da21cd435587370d6a178c0098beb004e2ebc0e58118804f002c013802080c3002c0098061004201cc39b86a1010a2fac5899117175e4264101803f187d02160058061004a0212045c01315b642645c04085801603bc57c80211686080c0b6807280c3008403987410da21cdc35080130236299c4cc88191ff204b451a4041810e00860108c44807f02a41874021801631fc0778a9a801f00c412e8e5e8017452c010800b007e003c56d894b1702008c0308bef010a063c02093cc810b00fc011806117de2fac308885b17da299c5e9851706ad018601f8adb00a212342b787c117d6299c079839117a5003e010800f12320714011808508522c6494184cd09f626bc3a2871e801f002c010800f0042008c49c88ea80b3123c063400f838a008c2148085001e01646d284ff05521c5c35089d51426266484e93cd01e628141c889fa80b310a424091a70ac601640e2901905521b34367862d0df2208a02cca0504ee2662007cc7f17622a6c622800f038a49441548a168043002c01f8be901d625d41ba832f1421002e0058c73114a2a4c61e8f9918ed002e010800b004601843fa8b13037a2be47cc8a348017008402c803f156e2cfc5b289c520321b243508b6b16ce002c5234075a11e01d2042c429091a07b2035c0510ade01d2034c07500a1008602c803f123224b4034897b0042000c475857106e501a64bc861112ee46dc481405980020164164806918f248949418085152501a602c806900d607140458c83222e2a6a045c001004610a4164803f244a4a0c26684fb0e3e1b441a48109010b4654a5782e1095e154c200406b92f2445c4814069807e2fb488b8a6680b30144052802300e61cfc37c803f14ce2a4c8538902807f001c009c009002500e600083448027004c54d403591c6055a009c16b00ae285a007c0f3020a0e4462e40038006158c16e80211b76287a001c00328f6080c0ea833301e63994028400380a2013c51c4001800200fc00985dd0bb601a4299808500d6000c6788cdf28fa41e48338635001e0e7c2b985891a09003e00985dd0bbe197402c8ccd006a00e490981131945000e2ed806b010a01a42998001007e004c2ee8601001e08449098d69003a0794a3e800319d20a1ca34908d20ce1a6c31a82ab0682022c1cf85730b1234ca001c01328fa18042ee82111ad2079400e92130a6617fc2fc85df0b7a023c0018341012a016401c8113193e1eb408683c50a9a329a04ac6350c76419c34e946905560a1466e4003811e176c00986010bba08446b481e5003a484c299808b0c6a419ca3483050005023e2ee85db073e16247bf408b8bbe016401c8113271501ae000806b011617742ef823908a2327c0988cea8117021400985dd000201a401f85db1a0233c466f8cf7047634142c48cfb0a66004c2ed839719fa0e9c373905706020b748bc4085802602140f886590096022c65181311a05022e045808503e219640258035218201a4000803f048208e46748c9519c6327c67680970742339409885b50a9a34e2045c085218200fc2ff83f70bba27fa042c0690002004c0078085015e3412042c013001e33340008cdf03ce00ec01f947d1a02176c03580690a6617742c4839f0cba18d4833821d28da15347b48cfc801f01a42ed800100d60214299803f00261774a3e800f19d216f42da8ced19de16242a6839f19ca197431a86df074e338a007c0690bb600040358085007614cc01f85dd28d6419c31a90b1073e15cc2c48d33001e) (ReplayFast.packedGroup 6 0x1214048871701fe004c0058003004a13e43538019099a1b5c3ab803e8017009c07f80131ece427435386d72572111c005807300f20032005c0150a2e03448c0800b07ea09bc83d402780260574054802700b6006c00c80350102268c08d402781de004a012c0ff05b6080c8c08018802703e407d803901ca145c0098025011a0884a4680c9004d009600980c501ba002403d802501c2047c07f81c724a1009603d801301ca002402f804f0176036a009c03901f6002401280db0026023402180468027039401c80fb222e043c2af80ed05fa004c08381ad00f9009603d80e5064e02b406e8009004a527c046407b808603c2027c61505f2013a03cc01500bd017618f82c9207a005c950917100ba017c88f90f30c2a3d6c06180bd282e154c04c405da2e2093c0918e4280b338bc109404b802e01640b1804a80b301cc0218079020a035c08087cf01261a8436480fd0a21012e03f80790096452c02180d70152025c04980fd24a5012e0258079008601748a59443009e041c09080a900fe20ec15e85af0bca1a7c2e58101021a4ada027c023223d012e03c81050087029400d80a500963994021404b9c8e033403d84c700960e0c28a80e88097013c02580df02dd013e06680a50c620e0c295804f022e161c03d844b1fde022c02c4117819a18c430183830e0603d616781f10625033607a90d501ca02960038edf00f7033408b881700f615dc05290d5238a4b7c8b4843b018e3f24542407b822e01ec2344117814a435407240cd9c8e02942628a82816b077c3e3861f022d011e16280f0808b008c3064043809e039200bc02501f20404072832104b2145c02292eb062a0c4c9ee8047070602d40218077002d011619082590a2e0e0c02283110199011619082590a2e0e0c26486530089048622480a8804b009400d406580ca3dba08fc0e1055201f2012c0250031009e8d883828017034400a8f710016009c016940a80cf0ecc033405780ae019a085c48900cd03ce214806681c71254827400b8966002a068c3d50015032e252800a81930f6c00540c38946002a05dc4bd001502be229800a80eb0a8433b406983861afa009c013213d00d6a458f98801306f401a85a3020e038c03c80f300363e6403a815b0a2e48e405d810b0242034406580692302274c10580c91c2a00240574035824203440718079037a03cc00d8f990196145c91c80751b3600d408580c30e1e1aec708811e8187038c03c81bd01e6006c7cc80751b3622241e4810b001636a402780c28243038c03c81bd01e6006c7cc80cb0a2e48e403a815b0b8a03ac05d8335001613141fc80c280eb01d403c80e301df03bc00d411f9c2a032208dc72b0015046600f8040822f23bc4d98a191346276208ac78723760afc5c2405980b20b4a011c4e70015000e0018022801b000c006410d800641ba085c003049904260018bf4820f000c0a8410580064522080c003154d03f600182a481f7000c62840f98006210a079c003100d03c60018c3a81db000c5ac40e580062a1a071c003160503860018bda81bb000c62540db8006259a06cc0031305035e001890a81a3000c57240cb80062b4a064c003157d030e0018b0e8153000c548409780062a8a049c00314d902360018ba0810f000c52f408180062eaa03fc003149d01f60018a0280f3000c51f40758006248a034c0031371016e00189728073000c62b4019800600e45fe8019177e0174001801b00722ff400c8bbf12b6452c02888db144e0c0402b8ffb0282019a00cc00300722ff402d80191555016e001803917fa18540de8051131631c4068800300e600e45fe80c318ad006e001801a8073000c0de806900720b24039911b026e01444c5914b1916071402d8c711a7a19cc36780748073000c03480791916184c62b8039155501e600181bd00a2262c02d8b7918e222e435086c900eb4064513407380062aaa034c00300e601a4645407380062efc0de80511316071402d8c711f5e3a9400581372402139c96a405b8006016a034c003177e471400182f50016184c0de805113160be4638405b84362aaa028c139000701cc001400f8fde2e5a004d48b21c6032a001c08700b6000c2f385710012014408d918121aa080c03a80690c861b2c5318a4311fe05d480c844d001e2a04381881a80eb014486a8a30806b00d4444405b80a2013c02890d51509000e028800321aa27fa001c0510006016c86a908f1686080c4e692d28007000c246806700a2435407a899480e74b7c028405b80a2013c4c6403f8e4e002a001c05121aa01444d5803f03aa080c02d800300e61cdc35082db01e627f43c891c70126265202dc009007e23bc4d9800300e61cdc350805b13b203ec84e405b943227fc26085e7012e046a01fc08d1336286400180730e6e1a840778b43040605840128a1c8007002402d80030f3a00fc8c78050807f000c245803f138d016e001898f131a00fe03a80508007179c50c89c90236000c3098078805f09e418c827e804f12b4005401b807e02a400d802f01022a9c0138c8e807f02a402d8b26803700fc00d8bba807f032459382bf007e002c643878700fa31aa00dc01b191d00be553807f119e00bc647407f80fe030c628407f964e2eec1918615001601fc4c38c510ce20be4635407f8c2a01fa068c2f9001500fe06884bd2402)) (q (ReplayFast.packedGroup 6 0x1cc004804b1b3a387400f805f009e000c0c58023025e00b400581c7003a0092016c18b064e5164032401d800e452c039803900660084022949100ee011c85c801c8047006c02982e90092047405880588003008c00380090062367430f801f00be014c0c58471000100a6003914b002201cc02580231b3a387400f804f007e42e40de4023800e3674063847500a5007e049801701ce3c2402940118036017c027801100ea014c8a5803b000e002400f40118036014c8a5803b000e0024008801f803e07a4020401f88e2475a008c0090baa0bdc029914b009611d400880510a2e1d6403880c68023005c004914b00a6008c02780270052007c0088fbf012900a6013804f0b16014c021914b002e00242ea82f704ea01bc23a803b000e0b748b780671b8a36b46de8dbf1b86100c89081eb00aa424a00bc0090072012c164860d011606d402f804f05ee174c0518075257a192c93440078012012c0218111002e017401480070116192c80e8075009d001e0038029002e009c0258043022200b454180bb009a061c017402d806e001c8a58043002e009c54e804b005900de0038017004e28e2017c0d107e9001e0218017004e044403f8afd0086044402580b70176005c013807f2296018c0038c46805b001c03140298086005c01384510096017493e811124ea002429380bf01164d341869083002e009c5524017808649f4088914b0012012c0148019018e01ec21d808f0106005c09e4019803200e2014c039008649f40258029018e00347e48050805300e4021811124ea452c02580710876023c041808504be4604a248582801300e4027854f00960a8c3ac822503f607dc016802906a6014c8a58043006e008c0358c6d24ea038c004802700b600ec03c802f011a24046d68dbf1b860c2452d405b8072013c112802900a60a8c6368023006e00b403580e3008649d405380c7007f034c067818a806f012ca1f4003a29602240018087031500c600180608003452c0678049088201fc000401d809602447c28036802302045b7400ba296266a004c03900b6160c0168029003a20841c1914b007e016c0508031073a031c0258009005a00740f88029013a10ec04b800b00220344a0b91ac80230284018805b073a031c01f80970016520c00e801100a6032c00040978c0603d201fc039014200c402d839d018e02740168031003a00a402d803d0b06208404d80af01c6010c089804b229600fc04f80d5019e10ec0c58079016607d41c181f11e321d6202dc03d044e007401880290f3200b444c82f7008211c4029403f81a600e40638031003347c40274005800a012c01f80c7001b15340274005801a00140638019083a107c02d4007800e045204ac0070169000e3328002805f001c01740938206000a046c0070cad022e1a7800280d3000c00380688113001c4244087800e4452040c00721c901fe8ac800280fb001c714407b800e250a03cc007065101ce003936880cf001c3e34061800e455202fd35100050176824800280b74b5c0014053a506000a028c8c70005013e9128002809718440014047800e06c2022c00713bd00ee00381de806f001c4f440358aee000a019c57d000500960038a6a802b001c4c8400d8006469c001800d000a006c2bd8025007a00cc17580350536005411640359ed604ac72440338006001c00d803d0af615f478d8f4922020acc01a8095026604ac02180f71d76390493e927500a63f9406f82e90066466c08c4035818e11cc8eb4025801a001401282370006001c2be804308a20114780884900690096001857d0ac6003401289b31f2e1ca41b685be804b001c00d803b03ce011c33c862320ce18dc7be80891ec1003606080250472003401d81e7047e3df2006c043004a00140018111001a11442be83c6801b056c11c80c1006a014c6bc80371c7e0032022c0030222185c5d484c308a21424785812b1c6e11d4063403f88d2000a01ec00705f6006a01acf0b02663aba012c043078e000c0128035007e0304002857b008a3cf477a803d1efa18dc3208f49022204cc0ad8ebb2232014c6c04045a30e000a01fc0030036090411e8f0d1dea15ec785822f05d604ac71b4035a4ea0012012c005004e1142002c003006a00e42bd803f004a00146f340258efa000a002c0451bee030401f8e19006a08e401286370c8200140258df0800b43043898004804b000c00381c31efa00945b08dab25e1012e31a90911e85011600180070072006c70c85f12202012a01fc007008a00fc8758003007237dc00d8e190be2012e2aa8024808b000c01a8039008a375c2bd80c100763df431a86372122188c0238de7212a3b8c6f84047807637ba022c23d1bad00fe0038003006a00e42be82b3232637da01cd1a7000500d670c80671c11009e9a48002804b04cc0988dc88037191c0014019873a010c93e4017821600840ae4015808649d2009c14f01d5003605c8f7c800f001c001400ba5de10ea004d14b010a10ea001c0430012452c0138003002603bc00b80ff00260144043909d0d4e1b5c08d932d012d000e00d8027000603640058375001a0be4022400d8c2a0032005c04b001a256c02e83008007004c01380ff090a000c00c831d12b6447c00584cd002a4cb437d90291f0e04dc05540198222077c0848dca801718540304003804e) (q (ReplayFast.packedGroup 3 0x403480d3011206ec008800300fe002c00780050056009c4ff400f81fe27e2005c011000206ec8a5808900d2034c001807f002e0024025800b002603fc0238015056e3e14101800e802b03fc010802700c5002e00880010376452c044806901a6000c03f80070012015c013800b00c6452c2428c46801737e411c8de88007001c0048039000603fc002800b0c8a084482880330032031a005c00b01e6009c4ce4003a29600e40ae8047132e01f41a486cf00a61be4266826d09f100060088029003a010c003914b00e6012c6ce80011c3a007c02f804f0006062c011802d002a265c8dd800a803b00a400880072296) (ReplayFast.packedGroup 2 0x3d009600e40038001006a017400180051b3a01a40698f80800b006c000803905d2013c02984710145000e000800d00710006021800100d2034c8a580890022002400180eb000a002c007864f090a009c584400fa296196c036802715f9002e0088001208601a2002c04b1356023c4c64003a296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30774 : (runProg 6 (evenMask 217) (s30774,get4 s30774 0) p30774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have good : Claims4 f s30774 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4296 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R (R Z5144 u38 38) u53 53) u84 84),Z859,Z859⟩,⟨(R u7 Z1987 7),(R Z5655 u38 38),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),(R Z7135 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z293,(R Z4516 u38 38),Z293,Z293⟩,⟨(R Z1128 u118 118),(R (R Z5261 u22 22) u38 38),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2253,Z5830,Z2253,Z2253⟩,⟨Z3498,Z7326,Z3498,Z3498⟩⟩,⟨⟨Z457,(R Z4927 u22 22),Z457,Z457⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5369 u38 38) u53 53) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2484,Z6514,Z2484,Z2484⟩,⟨Z3712,Z7517,Z3712,Z3712⟩⟩,⟨⟨Z691,(R Z5038 u53 53),Z691,Z691⟩,⟨Z1765,Z5513,Z1765,Z1765⟩,⟨(R (R Z2714 u84 84) u120 120),Z6966,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4130 u84 84),(R Z7753 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u3 3),(R (R (R Z5179 u50 50) u53 53) u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2023 71),Z5685,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,Z7182,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),Z4583,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5294 u22 22) u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2321 u61 61),Z6122,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3564,(R Z7393 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4948 u53 53) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1536 126),(R Z5401 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R (R Z6614 u98 98) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,Z7587,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5071 u22 22) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,(R Z5540 u38 38),Z1819,Z1819⟩,⟨(R (R Z2851 u53 53) u63 63),Z7041,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,⟨(R Z4172 u84 84),(R Z7798 u98 98),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4399 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u4 Z989 4),(R Z5210 u22 22),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2080 u120 120),(R Z5727 u38 38),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4666,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u57 Z1244 57),(R Z5327 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2388 126),Z6306,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3610,Z7421,Z3610,Z3610⟩⟩,⟨⟨Z621,(R Z4973 u50 50),Z621,Z621⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨Z2635,Z6886,Z2635,Z2635⟩,⟨Z3864,(R Z7614 u108 108),Z3864,Z3864⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5091 u38 38) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z5587 u38 38),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u57 Z2940 57),(R Z7072 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4447 u50 50),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z5235 u22 22),Z1072,Z1072⟩,⟨(R (R Z2157 u46 46) u58 58),Z5769,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3439,Z7280,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z418 65),(R Z4906 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5347 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 Z2435 127),(R Z6410 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3644,Z7474,Z3644,Z3644⟩⟩,⟨⟨Z657,Z5000,Z657,Z657⟩,⟨(R Z1657 u95 95),(R Z5469 u53 53),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R Z2665 u123 123),Z6918,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z4082,(R Z7699 u95 95),Z4082,Z4082⟩⟩,⟨⟨(R Z809 u76 76),(R Z5117 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1921,(R Z5611 u50 50),Z1921,Z1921⟩,⟨(R u57 Z3020 57),(R Z7099 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4315,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z5151 u50 50) u84 84),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u7 Z1995 7),(R (R Z5659 u38 38) u53 53),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7147 u98 98),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4535 u38 38),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5269 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2257 12),Z5845,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3505,(R Z7335 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z473,(R (R Z4933 u22 22) u53 53),Z473,Z473⟩,⟨Z1461,(R (R Z5376 u50 50) u90 90),Z1461,Z1461⟩,⟨(R Z2501 u108 108),(R (R Z6538 u28 28) u98 98),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3735,(R Z7533 u95 95),Z3735,Z3735⟩⟩,⟨⟨Z696,Z5049,Z696,Z696⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5521 u38 38),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6986,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4138 u84 84),(R Z7757 u28 28),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4363,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R Z5193 u22 22) u90 90),Z961,Z961⟩,⟨(R u56 Z2047 56),Z5691,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3328,(R Z7193 u95 95),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),Z4631,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1200 56),(R Z5305 u22 22),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2336,Z6146,Z2336,Z2336⟩,⟨Z3570,(R Z7402 u95 95),Z3570,Z3570⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z4954,(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R Z1547 u90 90),(R (R Z5408 u53 53) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2590,(R Z6638 u108 108),Z2590,Z2590⟩,⟨Z3827,(R Z7591 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5076 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u4 Z1825 4),Z5546,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u127 Z2868 127),Z7047,(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨(R (R Z4192 u22 22) u90 90),(R Z7810 u98 98),(R (R Z4192 u22 22) u90 90),(R (R Z4192 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4408 u53 53),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5216 u22 22) u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u57 Z2089 57),(R Z5733 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3380,Z7243,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4679 u50 50) u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R Z5332 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2394 126),Z6342,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3615,(R Z7440 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z631,Z4981,Z631,Z631⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5447,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6890,Z2642,Z2642⟩,⟨Z3881,(R Z7623 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z778,(R (R Z5096 u50 50) u84 84),Z778,Z778⟩,⟨Z1871,(R Z5592 u50 50),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7077,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4463,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5240 u22 22),Z1103,Z1103⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z5775 u50 50) u53 53),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3446,Z7293,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z427 65),(R Z4911 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R Z5353 u90 90),Z1370,Z1370⟩,⟨(R u107 Z2440 107),Z6430,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3651,(R Z7479 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5013,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5483,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2673 56),Z6926,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z4094,Z7721,Z4094,Z4094⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5123 u53 53) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1954,Z5625,Z1954,Z1954⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7103 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4271 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5165 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R Z5666 u50 50),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7158,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4559,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R Z5275 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2261 12),(R Z5864 u53 53),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3519,Z7347,Z3519,Z3519⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4939 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1490,(R Z5390 u90 90),Z1490,Z1490⟩,⟨(R u57 Z2521 57),(R Z6562 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3750,(R Z7568 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z702,(R (R Z5060 u22 22) u84 84),Z702,Z702⟩,⟨(R (R Z1791 u3 3) u43 43),Z5527,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2764,(R Z7007 u95 95),Z2764,Z2764⟩,⟨(R (R Z4148 u38 38) u84 84),(R Z7766 u28 28),(R (R Z4148 u38 38) u84 84),(R (R Z4148 u38 38) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4380 u38 38),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5197 u22 22) u38 38) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2058,(R Z5703 u53 53),Z2058,Z2058⟩,⟨Z3339,Z7200,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z331 71),Z4644,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z5315 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2345 u125 125),Z6178,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3579,(R Z7407 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4962 u53 53),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1559,(R Z5420 u38 38),Z1559,Z1559⟩,⟨(R (R Z2612 u98 98) u118 118),Z6666,(R (R Z2612 u98 98) u118 118),(R (R Z2612 u98 98) u118 118)⟩,⟨Z3835,(R Z7595 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5081 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u4 Z1831 4),Z5564,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 Z2884 56),Z7055,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R Z4200 u22 22),Z7825,(R Z4200 u22 22),(R Z4200 u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z5223 u22 22),Z1053,Z1053⟩,⟨(R u121 Z2119 121),(R (R Z5741 u38 38) u50 50),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,(R (R Z7253 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z368 71),(R Z4695 u53 53),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R (R Z5336 u53 53) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2405,(R Z6370 u98 98),Z2405,Z2405⟩,⟨Z3619,(R Z7451 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z646,(R Z4987 u53 53),Z646,Z646⟩,⟨Z1649,(R Z5456 u38 38),Z1649,Z1649⟩,⟨Z2649,Z6894,Z2649,Z2649⟩,⟨(R Z4058 u90 90),(R Z7650 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨Z794,(R Z5103 u84 84),Z794,Z794⟩,⟨Z1902,(R Z5598 u38 38),Z1902,Z1902⟩,⟨(R u121 Z2953 121),Z7084,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4239 u22 22) u53 53)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4484,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1113,(R Z5248 u22 22),Z1113,Z1113⟩,⟨(R u107 Z2228 107),(R Z5784 u53 53),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3454,(R Z7298 u95 95),Z3454,Z3454⟩⟩,⟨⟨Z436,(R Z4916 u84 84),Z436,Z436⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5358 u90 90),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2459,Z6450,Z2459,Z2459⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z681,(R Z5017 u53 53),Z681,Z681⟩,⟨(R u65 Z1700 65),Z5492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2684 56),(R Z6936 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z4114,(R (R (R Z7737 u28 28) u95 95) u108 108),Z4114,Z4114⟩⟩,⟨⟨(R u65 Z843 65),(R Z5131 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5632 u50 50),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z3115,Z7113,Z3115,Z3115⟩,(R Z4282 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4342,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5172 u50 50) u84 84),Z926,Z926⟩,⟨(R u71 Z2018 71),Z5680,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3303 126),(R Z7163 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4570,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R Z5288 u22 22) u53 53),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6058,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,Z7377,Z3546,Z3546⟩⟩,⟨⟨Z493,(R Z4944 u90 90),Z493,Z493⟩,⟨(R Z1498 u125 125),(R Z5395 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2541 121),(R (R Z6586 u95 95) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3760,Z7582,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5065 u22 22) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1805 107),(R Z5534 u38 38),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7032 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R (R Z4166 u50 50) u84 84),(R Z7782 u95 95),(R (R Z4166 u50 50) u84 84),(R (R Z4166 u50 50) u84 84)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4391,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2071,(R (R Z5713 u38 38) u53 53),Z2071,Z2071⟩,⟨Z3353,(R Z7211 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4654,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5320 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2380 126),Z6246,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,Z7417,Z3595,Z3595⟩⟩,⟨⟨Z603,(R Z4968 u38 38),Z603,Z603⟩,⟨(R Z1575 u63 63),(R Z5425 u50 50),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2623,(R Z6698 u108 108),Z2623,Z2623⟩,⟨Z3860,(R Z7603 u95 95),Z3860,Z3860⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z5086 u84 84) u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1837 4),Z5570,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7064 u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,⟨(R Z4208 u22 22),(R Z7839 u108 108),(R Z4208 u22 22),(R Z4208 u22 22)⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4439,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1060,(R Z5228 u22 22),Z1060,Z1060⟩,⟨(R u121 Z2126 121),Z5761,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7266 u98 98),Z3425,Z3425⟩⟩,⟨⟨Z387,(R Z4715 u53 53),Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5342 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6394,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3635,(R Z7459 u95 95),Z3635,Z3635⟩⟩,⟨⟨Z651,Z4994,Z651,Z651⟩,⟨(R Z1653 u95 95),(R Z5462 u38 38),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R Z2660 u123 123),Z6898,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z4066,(R Z7683 u108 108),Z4066,Z4066⟩⟩,⟨⟨Z804,(R (R Z5109 u50 50) u84 84),Z804,Z804⟩,⟨Z1911,(R (R Z5604 u38 38) u53 53),Z1911,Z1911⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7091 u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨Z289,Z4494,Z289,Z289⟩,⟨(R Z1124 u118 118),(R Z5253 u22 22),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5821,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3488,(R Z7316 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z450,(R Z4922 u22 22),Z450,Z450⟩,⟨Z1427,(R (R Z5365 u38 38) u90 90),Z1427,Z1427⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6498 u95 95),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3696,Z7499,Z3696,Z3696⟩⟩,⟨⟨Z686,(R Z5032 u53 53),Z686,Z686⟩,⟨(R Z1706 u98 98),(R Z5504 u53 53),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2695,Z6954,Z2695,Z2695⟩,⟨(R (R Z4123 u22 22) u84 84),(R (R Z7746 u28 28) u98 98),(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5138 u38 38) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,(R Z5641 u50 50),Z1977,Z1977⟩,⟨(R u126 Z3200 126),(R Z7124 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4288 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4299 u53 53) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5146 u38 38) u84 84),Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z5656 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),(R Z7139 u95 95),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z294,(R Z4523 u38 38),Z294,Z294⟩,⟨Z1129,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1129,Z1129⟩,⟨Z2254,(R Z5833 u53 53),Z2254,Z2254⟩,⟨Z3500,Z7327,Z3500,Z3500⟩⟩,⟨⟨Z458,(R Z4929 u22 22),Z458,Z458⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5371 u38 38) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2489,(R Z6518 u108 108),Z2489,Z2489⟩,⟨Z3713,(R Z7518 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z692,Z5040,Z692,Z692⟩,⟨Z1768,Z5514,Z1768,Z1768⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6967 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R Z4131 u84 84),(R Z7754 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z943 u3 3),(R (R Z5181 u50 50) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2030,(R Z5687 u50 50),Z2030,Z2030⟩,⟨Z3321,Z7189,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),Z4623,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5296 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2325,Z6126,Z2325,Z2325⟩,⟨Z3566,Z7398,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z547 12),(R Z4950 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1541 126),(R (R Z5403 u50 50) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2550 121),(R Z6622 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3789,(R (R Z7588 u28 28) u95 95),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5073 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,Z5543,Z1820,Z1820⟩,⟨(R u127 Z2862 127),Z7042,(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R (R Z4176 u53 53) u84 84),(R (R Z7799 u98 98) u108 108),(R (R Z4176 u53 53) u84 84),(R (R Z4176 u53 53) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4400 u50 50),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z992 u28 28),(R (R Z5211 u22 22) u38 38),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2081 u120 120),(R (R Z5728 u38 38) u53 53),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3375,(R Z7223 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4667,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u57 Z1248 57),(R Z5328 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2390 126),Z6322,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3611,Z7428,Z3611,Z3611⟩⟩,⟨⟨Z625,(R Z4975 u53 53),Z625,Z625⟩,⟨Z1614,(R Z5439 u53 53),Z1614,Z1614⟩,⟨Z2637,Z6887,Z2637,Z2637⟩,⟨Z3866,Z7618,Z3866,Z3866⟩⟩,⟨⟨Z773,(R Z5092 u84 84),Z773,Z773⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5588,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u57 Z2941 57),(R Z7073 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4451,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,(R (R Z5236 u22 22) u38 38),Z1073,Z1073⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5770 u53 53),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3441,Z7282,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z421 65),(R Z4907 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5348 u53 53) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 Z2437 127),(R Z6418 u98 98),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3645,(R Z7475 u108 108),Z3645,Z3645⟩⟩,⟨⟨Z663,(R (R Z5006 u38 38) u50 50),Z663,Z663⟩,⟨Z1658,Z5471,Z1658,Z1658⟩,⟨Z2666,Z6919,Z2666,Z2666⟩,⟨Z4083,(R Z7703 u95 95),Z4083,Z4083⟩⟩,⟨⟨(R Z810 u76 76),(R Z5119 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1922,Z5612,Z1922,Z1922⟩,⟨(R u57 Z3022 57),Z7100,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4316,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5152 u84 84),Z897,Z897⟩,⟨(R u7 Z1996 7),(R Z5661 u38 38),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R (R Z7148 u98 98) u108 108),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4539 u38 38) u53 53),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5270 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2258 12),(R Z5848 u53 53),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3506,Z7336,Z3506,Z3506⟩⟩,⟨⟨Z484,(R Z4935 u22 22),Z484,Z484⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5377 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2503 u108 108),(R Z6542 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3737,(R Z7557 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z699,(R Z5052 u53 53),Z699,Z699⟩,⟨(R Z1788 u3 3),Z5522,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2757,(R Z6995 u28 28),Z2757,Z2757⟩,⟨(R Z4139 u84 84),(R (R Z7759 u28 28) u108 108),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4371,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z5194 u22 22) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u56 Z2050 56),(R Z5693 u50 50),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3333,Z7196,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z328 71),(R Z4635 u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u22 22),(R (R Z5308 u22 22) u53 53),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2339,Z6150,Z2339,Z2339⟩,⟨Z3572,(R Z7403 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4956,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1554,(R Z5410 u90 90),Z1554,Z1554⟩,⟨(R (R Z2607 u98 98) u118 118),Z6642,(R (R Z2607 u98 98) u118 118),(R (R Z2607 u98 98) u118 118)⟩,⟨Z3829,(R Z7592 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u4 Z1827 4),Z5549,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u127 Z2869 127),(R Z7049 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨(R Z4195 u22 22),(R (R Z7813 u98 98) u108 108),(R Z4195 u22 22),(R Z4195 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4414,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5217 u22 22),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5736 u38 38),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3382,(R Z7244 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4680 u50 50) u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5333 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2396,Z6350,Z2396,Z2396⟩,⟨Z3616,Z7442,Z3616,Z3616⟩⟩,⟨⟨Z632,Z4983,Z632,Z632⟩,⟨Z1643,(R Z5448 u50 50),Z1643,Z1643⟩,⟨Z2643,(R Z6891 u28 28),Z2643,Z2643⟩,⟨(R Z3903 u84 84),(R Z7628 u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z782,(R Z5097 u84 84),Z782,Z782⟩,⟨(R (R Z1894 u38 38) u53 53),Z5593,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7078 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4472 u38 38),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z5241 u22 22) u50 50),Z1105,Z1105⟩,⟨(R Z2187 u98 98),(R Z5777 u50 50),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3447,Z7294,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z428 65),(R Z4913 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5355 u90 90),Z1375,Z1375⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6434 u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3661,(R Z7484 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5014,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1669 1),(R Z5484 u53 53),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2674,(R Z6928 u108 108),Z2674,Z2674⟩,⟨Z4095,(R Z7723 u108 108),Z4095,Z4095⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5127 u38 38) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,(R Z5626 u50 50),Z1959,Z1959⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7104,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4330,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5166 u50 50) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z5667,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7159 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4562,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5285 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2262 12),Z6030,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3521,(R Z7356 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4940 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5391 u50 50) u90 90),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u57 Z2522 57),(R Z6574 u95 95),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3754,Z7572,Z3754,Z3754⟩⟩,⟨⟨Z703,(R (R Z5061 u22 22) u84 84),Z703,Z703⟩,⟨(R u107 Z1793 107),(R Z5528 u53 53),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7016,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4150 u84 84),(R Z7768 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5198 u22 22) u90 90),Z969,Z969⟩,⟨Z2061,(R Z5709 u38 38),Z2061,Z2061⟩,⟨Z3341,Z7202,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z332 71),(R Z4650 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5316 u38 38) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),Z6190,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3589,Z7412,Z3589,Z3589⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4964,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1564,Z5421,Z1564,Z1564⟩,⟨Z2613,Z6682,Z2613,Z2613⟩,⟨Z3854,(R Z7596 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u4 Z1833 4),(R Z5566 u50 50),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 Z2885 56),Z7056,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R Z4203 u22 22),(R Z7828 u108 108),(R Z4203 u22 22),(R Z4203 u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4427 u38 38),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R (R Z5224 u22 22) u38 38),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5743 u38 38) u53 53),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3388,(R Z7255 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z369 71),(R Z4696 u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u90 90),(R Z5338 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2423 u43 43),Z6374,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3620,(R Z7452 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z647,Z4989,Z647,Z647⟩,⟨Z1650,(R Z5457 u38 38),Z1650,Z1650⟩,⟨Z2652,Z6895,Z2652,Z2652⟩,⟨(R Z4059 u90 90),(R Z7654 u95 95),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨Z798,(R Z5105 u84 84),Z798,Z798⟩,⟨Z1903,(R Z5600 u38 38),Z1903,Z1903⟩,⟨(R u121 Z2961 121),(R Z7086 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4486,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1114,(R Z5250 u22 22),Z1114,Z1114⟩,⟨(R u107 Z2230 107),(R Z5817 u50 50),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3456,Z7301,Z3456,Z3456⟩⟩,⟨⟨Z440,(R (R Z4917 u53 53) u84 84),Z440,Z440⟩,⟨(R Z1391 u123 123),(R (R Z5359 u53 53) u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2461,Z6466,Z2461,Z2461⟩,⟨Z3689,Z7495,Z3689,Z3689⟩⟩,⟨⟨Z682,Z5019,Z682,Z682⟩,⟨(R u65 Z1701 65),(R Z5494 u50 50),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2685 56),Z6940,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z4115,(R (R Z7739 u28 28) u95 95),Z4115,Z4115⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5132 u50 50) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u118 118),(R Z5634 u53 53),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7118 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4344,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u3 3),(R Z5173 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2019 71),(R Z5681 u50 50),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3306 126),(R Z7168 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4571,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5290 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6094,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,Z7383,Z3547,Z3547⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4945 u90 90),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5397 u50 50) u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u121 Z2542 121),(R Z6594 u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3762,Z7583,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5066 u22 22) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1808 107),(R Z5535 u38 38),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2771 u125 125),Z7037,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R (R Z4167 u50 50) u84 84),(R (R Z7783 u95 95) u108 108),(R (R Z4167 u50 50) u84 84),(R (R Z4167 u50 50) u84 84)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4392,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5203 u22 22) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2077 u120 120),(R Z5715 u38 38),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3357,Z7216,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z337 7),Z4655,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5321 u50 50) u90 90),Z1235,Z1235⟩,⟨(R u126 Z2382 126),Z6270,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,Z7418,Z3596,Z3596⟩⟩,⟨⟨Z609,Z4969,Z609,Z609⟩,⟨(R Z1577 u63 63),Z5431,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2630,Z6710,Z2630,Z2630⟩,⟨Z3861,(R Z7605 u98 98),Z3861,Z3861⟩⟩,⟨⟨Z758,(R Z5088 u84 84),Z758,Z758⟩,⟨(R u4 Z1838 4),(R Z5575 u50 50),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7068,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,⟨(R (R Z4211 u22 22) u38 38),(R Z7844 u108 108),(R (R Z4211 u22 22) u38 38),(R (R Z4211 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨Z194,Z4440,Z194,Z194⟩,⟨Z1064,(R (R Z5229 u22 22) u50 50),Z1064,Z1064⟩,⟨(R u121 Z2128 121),(R Z5762 u50 50),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,(R Z7274 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5344 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2428 107),Z6398,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3639,(R Z7462 u98 98),Z3639,Z3639⟩⟩,⟨⟨Z652,Z4995,Z652,Z652⟩,⟨(R Z1654 u95 95),Z5466,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R Z2661 u123 123),Z6899,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z4067,(R Z7691 u28 28),Z4067,Z4067⟩⟩,⟨⟨(R Z805 u76 76),(R Z5113 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1914,(R Z5606 u38 38),Z1914,Z1914⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7096,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨Z290,Z4508,Z290,Z290⟩,⟨(R Z1125 u118 118),(R (R Z5254 u22 22) u53 53),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z5823 u50 50),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3489,Z7320,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z452 12),(R Z4924 u22 22),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5366 u38 38) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6502 u98 98),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3707,Z7506,Z3707,Z3707⟩⟩,⟨⟨Z687,Z5034,Z687,Z687⟩,⟨Z1714,Z5509,Z1714,Z1714⟩,⟨Z2700,(R Z6955 u108 108),Z2700,Z2700⟩,⟨(R (R Z4124 u22 22) u84 84),(R Z7748 u28 28),(R (R Z4124 u22 22) u84 84),(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5140 u38 38) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),Z5645,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3202 126),(R (R Z7128 u28 28) u95 95),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4291 u50 50) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4307 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z866,(R Z5149 u84 84),Z866,Z866⟩,⟨(R u7 Z1992 7),(R (R Z5657 u38 38) u50 50),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7141 u95 95) u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z295,(R (R Z4531 u38 38) u50 50),Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R (R Z5264 u22 22) u38 38) u53 53),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2255 12),(R Z5838 u50 50),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3501,(R Z7328 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z459,(R Z4930 u22 22),Z459,Z459⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5374 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2495,Z6526,Z2495,Z2495⟩,⟨Z3715,Z7520,Z3715,Z3715⟩⟩,⟨⟨Z693,(R Z5042 u50 50),Z693,Z693⟩,⟨Z1771,(R Z5515 u50 50),Z1771,Z1771⟩,⟨(R Z2716 u84 84),Z6969,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z4135 u84 84),(R (R Z7755 u28 28) u108 108),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4355 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,(R (R Z5183 u53 53) u84 84),Z954,Z954⟩,⟨Z2035,Z5688,Z2035,Z2035⟩,⟨Z3322,Z7191,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z325 71),Z4624,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1177 u95 95),(R (R (R Z5299 u22 22) u50 50) u53 53),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2332,(R Z6130 u28 28),Z2332,Z2332⟩,⟨Z3568,Z7400,Z3568,Z3568⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4952,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R u126 Z1542 126),(R (R (R Z5404 u50 50) u53 53) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2551 121),(R Z6626 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3823,(R (R Z7589 u28 28) u98 98),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5074 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u4 Z1822 4),Z5544,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u127 Z2865 127),(R Z7043 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z4182 u84 84),(R Z7801 u98 98),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4403,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5212 u22 22),Z1023,Z1023⟩,⟨(R Z2082 u120 120),(R Z5730 u38 38),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3376,Z7232,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),(R Z4675 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1253 57),(R (R Z5329 u38 38) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2391 126),Z6326,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,(R Z7434 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z628,Z4977,Z628,Z628⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5443 u38 38),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2638,Z6888,Z2638,Z2638⟩,⟨Z3868,(R Z7619 u108 108),Z3868,Z3868⟩⟩,⟨⟨Z774,(R Z5094 u84 84),Z774,Z774⟩,⟨(R (R Z1869 u68 68) u108 108),Z5590,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u57 Z2945 57),Z7075,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4455 u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R Z5237 u22 22),Z1074,Z1074⟩,⟨(R (R Z2162 u46 46) u58 58),Z5772,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3443,(R Z7283 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z422 65),(R Z4908 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R Z5350 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2438 107),Z6422,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3647,Z7476,Z3647,Z3647⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5008 u38 38) u53 53),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨(R u56 Z2671 56),Z6920,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z4084,Z7716,Z4084,Z4084⟩⟩,⟨⟨Z811,(R Z5120 u84 84),Z811,Z811⟩,⟨Z1923,(R Z5613 u53 53),Z1923,Z1923⟩,⟨(R u57 Z3033 57),Z7101,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4319,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R Z5153 u53 53) u84 84),Z909,Z909⟩,⟨(R u7 Z1997 7),Z5664,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z7152,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4540 u38 38) u53 53),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R (R Z5271 u22 22) u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,(R Z5855 u50 50),Z2259,Z2259⟩,⟨Z3512,Z7337,Z3512,Z3512⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4937 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5378 u53 53) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2506 u108 108),(R Z6550 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3739,Z7559,Z3739,Z3739⟩⟩,⟨⟨Z700,(R (R (R Z5057 u22 22) u84 84) u90 90),Z700,Z700⟩,⟨(R (R Z1789 u3 3) u43 43),Z5525,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2758,(R Z6999 u28 28),Z2758,Z2758⟩,⟨(R Z4142 u84 84),(R Z7761 u28 28),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z5195 u22 22) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2052 u38 38),(R (R Z5694 u50 50) u53 53),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3335,Z7197,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z329 71),Z4642,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5313 u90 90),Z1210,Z1210⟩,⟨(R Z2342 u125 125),Z6162,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3574,Z7405,Z3574,Z3574⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4958,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1555,(R (R Z5413 u53 53) u90 90),Z1555,Z1555⟩,⟨(R Z2610 u98 98),Z6646,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3830,(R (R Z7593 u28 28) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5078 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u4 Z1828 4),Z5559,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2874 u120 120),Z7053,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4196 u22 22),(R Z7819 u108 108),(R Z4196 u22 22),(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4415,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1049 u53 53),(R (R Z5218 u22 22) u53 53),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2115 121),(R (R Z5738 u38 38) u50 50),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,(R (R Z7248 u28 28) u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),(R Z4687 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5334 u50 50) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6358,Z2401,Z2401⟩,⟨Z3617,(R Z7447 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z635,Z4984,Z635,Z635⟩,⟨Z1644,(R Z5450 u53 53),Z1644,Z1644⟩,⟨Z2645,(R Z6892 u95 95),Z2645,Z2645⟩,⟨Z3955,Z7637,Z3955,Z3955⟩⟩,⟨⟨Z787,(R (R Z5098 u53 53) u84 84),Z787,Z787⟩,⟨(R Z1897 u53 53),(R Z5594 u53 53),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2951 121),Z7082,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨Z247,Z4474,Z247,Z247⟩,⟨Z1107,(R Z5245 u22 22),Z1107,Z1107⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5779 u53 53),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3451,Z7295,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z430 65),(R Z4914 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R Z5356 u90 90),Z1381,Z1381⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6442,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3663,Z7486,Z3663,Z3663⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5015 u50 50),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5488 u50 50),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2675,Z6932,Z2675,Z2675⟩,⟨Z4103,Z7732,Z4103,Z4103⟩⟩,⟨⟨(R u1 Z830 1),(R Z5128 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1965,(R Z5628 u53 53),Z1965,Z1965⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7105,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4332,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5167 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z5668 u53 53),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7160,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4564,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R Z5286 u22 22) u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨Z3522,(R Z7360 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4941 u38 38) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5392 u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u121 Z2535 121),(R Z6578 u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R Z7578 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z704,(R (R (R Z5062 u22 22) u38 38) u84 84),Z704,Z704⟩,⟨(R u107 Z1796 107),Z5530,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7022,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4158 u84 84),(R (R Z7770 u95 95) u98 98),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨Z35,Z4383,Z35,Z35⟩,⟨Z971,(R (R Z5200 u22 22) u90 90),Z971,Z971⟩,⟨Z2067,(R Z5710 u38 38),Z2067,Z2067⟩,⟨Z3351,Z7204,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z333 71),(R Z4651 u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5317 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),Z6214,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3591,(R Z7413 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4966,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1565,Z5423,Z1565,Z1565⟩,⟨Z2619,Z6686,Z2619,Z2619⟩,⟨Z3858,(R Z7599 u95 95),Z3858,Z3858⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5083 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u4 Z1834 4),Z5567,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 Z2888 56),(R Z7058 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R Z4206 u22 22),(R Z7833 u108 108),(R Z4206 u22 22),(R Z4206 u22 22)⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4430,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1056,(R Z5225 u22 22),Z1056,Z1056⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5745 u38 38),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3390,(R Z7259 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z370 71),Z4703,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5340 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2424 u43 43) u63 63),Z6382,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3632,(R Z7455 u95 95),Z3632,Z3632⟩⟩,⟨⟨Z649,(R Z4991 u38 38),Z649,Z649⟩,⟨Z1651,(R (R Z5458 u38 38) u50 50),Z1651,Z1651⟩,⟨Z2655,Z6896,Z2655,Z2655⟩,⟨(R Z4060 u90 90),(R Z7674 u108 108),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨Z799,(R Z5107 u84 84),Z799,Z799⟩,⟨Z1905,(R Z5601 u38 38),Z1905,Z1905⟩,⟨(R u121 Z2962 121),Z7089,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨Z287,Z4487,Z287,Z287⟩,⟨Z1116,(R Z5251 u22 22),Z1116,Z1116⟩,⟨(R u107 Z2233 107),Z5818,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3458,(R Z7303 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z441 12),(R Z4919 u84 84),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5361 u90 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2463,Z6470,Z2463,Z2463⟩,⟨Z3690,Z7496,Z3690,Z3690⟩⟩,⟨⟨Z683,Z5029,Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5497 u50 50),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2686,Z6941,Z2686,Z2686⟩,⟨Z4116,(R (R Z7741 u28 28) u98 98),Z4116,Z4116⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5134 u53 53) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5636,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7122,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4347 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u3 3),(R (R Z5174 u53 53) u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2021 71),Z5682,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,Z7173,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z320 71),(R Z4575 u53 53),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5292 u22 22) u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6098,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,(R Z7384 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4946 u50 50) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1530 126),(R Z5398 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2544 121),(R Z6602 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3763,(R Z7584 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,(R (R Z5536 u38 38) u50 50),Z1814,Z1814⟩,⟨Z2825,Z7038,Z2825,Z2825⟩,⟨(R (R Z4168 u50 50) u84 84),(R Z7784 u95 95),(R (R Z4168 u50 50) u84 84),(R (R Z4168 u50 50) u84 84)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4394,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z5204 u22 22) u53 53) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2078,(R Z5725 u38 38),Z2078,Z2078⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z338 7),(R Z4658 u53 53),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5322 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2384 126),Z6294,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3608,(R Z7419 u108 108),Z3608,Z3608⟩⟩,⟨⟨Z615,Z4971,Z615,Z615⟩,⟨(R Z1578 u63 63),Z5433,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2632,Z6884,Z2632,Z2632⟩,⟨Z3862,(R Z7607 u98 98),Z3862,Z3862⟩⟩,⟨⟨Z768,(R Z5089 u84 84),Z768,Z768⟩,⟨Z1850,Z5579,Z1850,Z1850⟩,⟨(R u56 Z2897 56),Z7069,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4442,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,(R (R Z5231 u22 22) u53 53),Z1067,Z1067⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨Z3428,Z7278,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4904 u22 22) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5345 u90 90),Z1341,Z1341⟩,⟨(R u127 Z2430 127),Z6402,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3641,Z7468,Z3641,Z3641⟩⟩,⟨⟨Z653,(R Z4996 u50 50),Z653,Z653⟩,⟨(R Z1655 u95 95),(R Z5467 u50 50),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R Z2663 u123 123),Z6900,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z4068,(R (R Z7693 u28 28) u108 108),Z4068,Z4068⟩⟩,⟨⟨(R Z806 u76 76),(R Z5115 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1919,Z5609,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨Z291,(R Z4514 u38 38),Z291,Z291⟩,⟨(R Z1126 u118 118),(R Z5256 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z5824 u50 50) u53 53),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3491,(R Z7322 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z453 12),(R Z4925 u22 22),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5367 u38 38) u50 50) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2479 u64 64),Z6506,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3708,(R Z7512 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z689,(R Z5036 u50 50),Z689,Z689⟩,⟨(R Z1734 u38 38),(R Z5510 u38 38),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2706,(R Z6961 u28 28),Z2706,Z2706⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7749 u28 28),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5141 u38 38) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R Z5648 u53 53),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),(R Z7131 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4292 u50 50) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4308 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u22 22),(R Z5150 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u7 Z1993 7),(R Z5658 u38 38),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3245 127),(R Z7143 u95 95),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4532 u38 38) u50 50),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R (R Z5266 u22 22) u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,(R Z5841 u50 50),Z2256,Z2256⟩,⟨Z3503,(R Z7333 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z460,(R (R Z4931 u22 22) u50 50),Z460,Z460⟩,⟨Z1447,(R Z5375 u90 90),Z1447,Z1447⟩,⟨Z2500,Z6530,Z2500,Z2500⟩,⟨Z3733,(R Z7529 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z695,(R Z5045 u50 50),Z695,Z695⟩,⟨Z1777,Z5519,Z1777,Z1777⟩,⟨(R (R Z2717 u84 84) u120 120),Z6976,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4136 u84 84),(R Z7756 u28 28),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4356 u53 53),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5188 u53 53) u84 84),Z958,Z958⟩,⟨(R u56 Z2038 56),(R Z5689 u53 53),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3326,(R Z7192 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),(R Z4627 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5301 u22 22) u50 50),Z1182,Z1182⟩,⟨Z2334,Z6142,Z2334,Z2334⟩,⟨Z3569,(R Z7401 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u12 Z550 12),Z4953,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1546 126),(R (R Z5406 u50 50) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2556,Z6634,Z2556,Z2556⟩,⟨Z3824,(R Z7590 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5075 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,(R Z5545 u50 50),Z1823,Z1823⟩,⟨(R u127 Z2866 127),(R Z7044 u95 95),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R (R Z4191 u22 22) u90 90),(R (R Z7808 u98 98) u108 108),(R (R Z4191 u22 22) u90 90),(R (R Z4191 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4407 u53 53),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R Z5214 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2083,(R (R Z5732 u38 38) u50 50),Z2083,Z2083⟩,⟨Z3378,Z7242,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z343 7),(R Z4676 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1254 57),(R Z5330 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2393 126),(R Z6334 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3614,Z7438,Z3614,Z3614⟩⟩,⟨⟨Z629,Z4979,Z629,Z629⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5444,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2640,Z6889,Z2640,Z2640⟩,⟨Z3875,Z7620,Z3875,Z3875⟩⟩,⟨⟨(R u12 Z777 12),(R Z5095 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),Z5591,(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u57 Z2946 57),Z7076,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4226 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4462,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R Z5239 u22 22),Z1075,Z1075⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5774 u50 50),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3445,(R Z7288 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z424 65),(R Z4909 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R (R Z5352 u38 38) u90 90),Z1369,Z1369⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6426,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3649,Z7478,Z3649,Z3649⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5010 u38 38),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5482 u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2672 56),(R Z6922 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z4091,(R Z7719 u108 108),Z4091,Z4091⟩⟩,⟨⟨(R u1 Z814 1),(R Z5122 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1952,Z5615,Z1952,Z1952⟩,⟨Z3071,Z7102,Z3071,Z3071⟩,(R (R Z4270 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4322,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5155 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z5665,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R Z7154 u108 108),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4547 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R (R Z5273 u22 22) u53 53),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2260 12),(R (R Z5858 u50 50) u53 53),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3517,Z7338,Z3517,Z3517⟩⟩,⟨⟨(R Z488 u76 76),(R Z4938 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5380 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R (R Z6554 u28 28) u108 108),Z2507,Z2507⟩,⟨Z3741,(R Z7562 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z701,(R (R Z5058 u22 22) u84 84),Z701,Z701⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5526 u50 50),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2761,(R Z7003 u95 95),Z2761,Z2761⟩,⟨(R Z4144 u84 84),(R (R Z7764 u28 28) u108 108),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4379 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z5196 u22 22) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2057,(R Z5696 u50 50),Z2057,Z2057⟩,⟨Z3337,(R Z7198 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z330 71),Z4643,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5314 u90 90),Z1222,Z1222⟩,⟨(R Z2344 u125 125),Z6166,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3575,Z7406,Z3575,Z3575⟩⟩,⟨⟨(R u12 Z559 12),(R Z4960 u50 50),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1556,Z5419,Z1556,Z1556⟩,⟨(R (R Z2611 u98 98) u118 118),Z6650,(R (R Z2611 u98 98) u118 118),(R (R Z2611 u98 98) u118 118)⟩,⟨Z3833,(R Z7594 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5080 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,(R Z5560 u50 50),Z1829,Z1829⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7054,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨(R Z4199 u22 22),(R Z7823 u108 108),(R Z4199 u22 22),(R Z4199 u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z5220 u22 22),Z1051,Z1051⟩,⟨(R u121 Z2117 121),(R (R (R Z5739 u38 38) u50 50) u53 53),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,(R Z7251 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z364 71),(R Z4688 u50 50),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5335 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2403,(R Z6362 u28 28),Z2403,Z2403⟩,⟨Z3618,(R (R Z7449 u28 28) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z644,(R Z4985 u50 50),Z644,Z644⟩,⟨Z1646,Z5452,Z1646,Z1646⟩,⟨Z2646,(R Z6893 u98 98),Z2646,Z2646⟩,⟨(R Z4055 u22 22),(R Z7646 u28 28),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩,⟨⟨Z788,(R Z5100 u84 84),Z788,Z788⟩,⟨Z1900,Z5596,Z1900,Z1900⟩,⟨(R u121 Z2952 121),Z7083,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4475,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1108,(R (R Z5247 u22 22) u38 38),Z1108,Z1108⟩,⟨(R u107 Z2226 107),Z5781,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3452,(R Z7297 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4915 u50 50) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z5357 u50 50) u90 90),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2454,Z6446,Z2454,Z2454⟩,⟨Z3665,Z7490,Z3665,Z3665⟩⟩,⟨⟨Z679,Z5016,Z679,Z679⟩,⟨(R u65 Z1698 65),Z5489,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2683 56),Z6933,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R Z4107 u53 53),(R (R Z7735 u28 28) u95 95),(R Z4107 u53 53),(R Z4107 u53 53)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5130 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5630,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7112,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4340,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5170 u84 84),Z917,Z917⟩,⟨(R u71 Z2016 71),Z5670,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3302 126),Z7162,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4567 u50 50),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1149 7),(R Z5287 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z6054,Z2310,Z2310⟩,⟨Z3524,(R Z7364 u95 95),Z3524,Z3524⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4942 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5393 u53 53) u90 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u121 Z2538 121),(R Z6582 u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3759,Z7581,Z3759,Z3759⟩⟩,⟨⟨Z705,(R (R Z5063 u22 22) u84 84),Z705,Z705⟩,⟨(R u107 Z1799 107),(R Z5532 u38 38),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7023 u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4162 u84 84),(R (R Z7778 u95 95) u108 108),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4384,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5201 u22 22) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2069,(R (R Z5711 u38 38) u50 50),Z2069,Z2069⟩,⟨Z3352,Z7210,Z3352,Z3352⟩⟩,⟨⟨Z334,(R Z4652 u50 50),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5319 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2377 126),Z6226,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,(R Z7415 u98 98),Z3593,Z3593⟩⟩,⟨⟨Z599,Z4967,Z599,Z599⟩,⟨Z1574,Z5424,Z1574,Z1574⟩,⟨Z2620,(R Z6694 u108 108),Z2620,Z2620⟩,⟨Z3859,(R (R Z7601 u95 95) u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u4 Z1836 4),(R Z5568 u53 53),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7062,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨(R Z4207 u22 22),(R Z7837 u108 108),(R Z4207 u22 22),(R Z4207 u22 22)⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4431,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1058,(R Z5227 u22 22),Z1058,Z1058⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5748 u38 38) u53 53),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3424,(R (R Z7261 u95 95) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z386 u68 68),Z4704,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5341 u38 38) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6386 u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3633,(R (R Z7457 u95 95) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z650,Z4992,Z650,Z650⟩,⟨Z1652,(R (R Z5460 u38 38) u53 53),Z1652,Z1652⟩,⟨Z2658,(R Z6897 u108 108),Z2658,Z2658⟩,⟨Z4064,Z7676,Z4064,Z4064⟩⟩,⟨⟨Z800,(R Z5108 u84 84),Z800,Z800⟩,⟨Z1909,(R (R Z5602 u38 38) u50 50),Z1909,Z1909⟩,⟨(R u121 Z2963 121),Z7090,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨Z288,(R Z4491 u50 50),Z288,Z288⟩,⟨Z1119,(R (R Z5252 u22 22) u50 50),Z1119,Z1119⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5819 u53 53),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3472,Z7314,Z3472,Z3472⟩⟩,⟨⟨Z447,(R (R Z4921 u22 22) u90 90),Z447,Z447⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z5363 u38 38) u90 90),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6494 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3691,(R Z7497 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z685,(R Z5030 u50 50),Z685,Z685⟩,⟨(R u65 Z1704 65),Z5501,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,Z6953,Z2694,Z2694⟩,⟨(R (R Z4122 u22 22) u84 84),(R (R Z7743 u28 28) u98 98),(R (R Z4122 u22 22) u84 84),(R (R Z4122 u22 22) u84 84)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5136 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z5639 u50 50) u53 53),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R Z3123 u108 108),Z7123,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4348 u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u3 3),(R (R Z5178 u50 50) u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u71 Z2022 71),(R Z5683 u53 53),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z7179 u95 95),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z321 71),Z4582,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5293 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6118,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3563,Z7385,Z3563,Z3563⟩⟩,⟨⟨(R u107 Z538 107),(R Z4947 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1535 126),(R (R Z5399 u53 53) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),(R Z6610 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3764,Z7586,Z3764,Z3764⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,(R (R Z5538 u38 38) u53 53),Z1818,Z1818⟩,⟨(R u56 Z2831 56),Z7040,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z4170 u84 84),(R (R Z7792 u95 95) u108 108),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4396,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z986 4),(R (R Z5206 u22 22) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2079 u120 120),(R (R Z5726 u38 38) u50 50),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3372,Z7221,Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4659 u53 53),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u57 Z1242 57),(R Z5325 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),Z6298,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,Z7420,Z3609,Z3609⟩⟩,⟨⟨Z620,Z4972,Z620,Z620⟩,⟨(R Z1579 u63 63),Z5435,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2634,Z6885,Z2634,Z2634⟩,⟨Z3863,(R (R Z7608 u98 98) u108 108),Z3863,Z3863⟩⟩,⟨⟨(R u12 Z770 12),(R Z5090 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5582 u53 53),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7070,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4443,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5233 u22 22),Z1070,Z1070⟩,⟨Z2151,(R Z5768 u50 50),Z2151,Z2151⟩,⟨Z3434,(R Z7279 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4905 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5346 u50 50) u90 90),Z1358,Z1358⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6406,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3642,(R Z7470 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z654,(R Z4998 u53 53),Z654,Z654⟩,⟨(R Z1656 u95 95),Z5468,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R Z2664 u123 123),Z6911,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨(R Z4079 u38 38),(R Z7695 u28 28),(R Z4079 u38 38),(R Z4079 u38 38)⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5116 u38 38) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1920,Z5610,Z1920,Z1920⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7098 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z292,(R Z4515 u38 38),Z292,Z292⟩,⟨(R Z1127 u118 118),(R (R Z5260 u22 22) u38 38),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5826 u50 50),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3495,(R Z7324 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4926 u22 22) u38 38),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5368 u38 38) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6510,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3710,Z7516,Z3710,Z3710⟩⟩,⟨⟨Z690,Z5037,Z690,Z690⟩,⟨(R (R Z1735 u38 38) u50 50),Z5511,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2713 u120 120),Z6965,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7752 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5142 u38 38) u50 50) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z5653 u38 38),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3205 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4295 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30774 ok30774)
