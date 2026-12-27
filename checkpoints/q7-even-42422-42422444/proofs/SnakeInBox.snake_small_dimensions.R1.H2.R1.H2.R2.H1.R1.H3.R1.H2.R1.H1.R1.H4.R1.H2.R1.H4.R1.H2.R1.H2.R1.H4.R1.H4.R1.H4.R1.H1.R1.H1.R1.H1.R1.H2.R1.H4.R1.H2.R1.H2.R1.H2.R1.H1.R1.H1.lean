import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s21206 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412670166292385923136) (lf 155653) (lf 155653)) (node (lf 7449468967) (lf 972878684514615316) (lf 7449468967) (lf 7449468967)) (lf 1117015867454554264) (lf 3326235)) (node (node (lf 5435957261) (lf 1130517864806744072) (lf 5435957261) (lf 5435957261)) (node (lf 1116998273120780440) (lf 8781587032269226901566) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15101305041) (lf 3482023)) (node (node (lf 12416393365) (lf 1130511268944838682) (lf 12416393365) (lf 12416393365)) (lf 8412670172895966150788) (lf 17114718383) (lf 1867876)) (node (node (lf 15235063971) (lf 138002669437008) (lf 15235063971) (lf 15235063971)) (lf 123709085556881) (lf 2105589) (lf 112162400469046))) (node (node (node (lf 1409392645) (lf 8486484170782192386124) (lf 1409392645) (lf 1409392645)) (node (lf 1369121227842879504) (lf 972878684917268506) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9224371956933029675162) (lf 3424565)) (node (node (lf 1812111379) (lf 134702523580428) (lf 1812111379) (lf 1812111379)) (lf 864796144030826654) (lf 1603340847750594596) (lf 3416479)) (node (node (lf 1269909) (lf 1103500666968145956) (lf 1269909) (lf 1269909)) (lf 120410416455883) (lf 1666396739890462770) (lf 136353669906516)) (node (node (lf 125355399856260) (lf 1103503967650562116) (lf 125355399856260) (lf 125355399856260)) (lf 51132995625029) (lf 2105599) (lf 9150539923744552026166))) (node (node (node (lf 1677860873) (lf 9371981933915436531796) (lf 1677860873) (lf 1677860873)) (node (lf 20669939748) (lf 882806693175001126) (lf 20669939748) (lf 20669939748)) (lf 14832804045) (lf 3457357)) (node (node (lf 10268876947) (lf 1103478675661520916) (lf 10268876947) (lf 10268876947)) (lf 12953526449) (lf 16040911015) (lf 7822239225953552613400)) (node (node (lf 4228112411) (lf 1130525563401519142) (lf 4228112411) (lf 4228112411)) (lf 121510062301381) (lf 2007253) (lf 8412535047308448284716)) (node (node (lf 1342097980676988962) (lf 5460866824533992112136) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9003002017000365523092) (lf 3514795) (lf 119860458373196))) (node (node (node (lf 918828891648401540) (lf 1130488177992351752) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015642742935) (lf 882809992917844030) (lf 105015642742935) (lf 105015642742935)) (lf 14967070927) (lf 3408225)) (node (node (lf 12282159251) (lf 138001058545686) (lf 12282159251) (lf 12282159251)) (lf 5704884293) (lf 1630362445313294378) (lf 9371972893730832941080)) (node (node (lf 1581215) (lf 1130507971886301232) (lf 1581215) (lf 1581215)) (lf 14966989007) (lf 2023607) (lf 7822338316140471222316)) (node (node (lf 95119232770189) (lf 7010429357724455305228) (lf 95119232770189) (lf 95119232770189)) (lf 53332287332377) (lf 3293455) (lf 125359358771296)))) (node (node (node (node (lf 1204357) (lf 9150566950839874437184) (lf 1204357) (lf 1204357)) (node (lf 12819243183) (lf 828753600967917590) (lf 12819243183) (lf 12819243183)) (lf 51133398278219) (lf 3227943)) (node (node (lf 9731940489) (lf 1103512759717183496) (lf 9731940489) (lf 9731940489)) (lf 1548461) (lf 9445746397716005191888) (lf 3252619)) (node (node (lf 12416393353) (lf 1130525562596212762) (lf 12416393353) (lf 12416393353)) (lf 1892559) (lf 1958065) (lf 112163071557696)) (node (node (lf 12013887651) (lf 138003608961118) (lf 12013887651) (lf 12013887651)) (lf 1728595) (lf 2007229) (lf 125356540198966))) (node (node (node (lf 4630814725) (lf 9150593979034708475980) (lf 4630814725) (lf 4630814725)) (node (lf 12953460911) (lf 8781623041275036631066) (lf 12953460911) (lf 12953460911)) (lf 6241869909) (lf 3211583)) (node (node (lf 10403094675) (lf 1103496267310956556) (lf 10403094675) (lf 10403094675)) (lf 9371810785588483047582) (lf 15369789605) (lf 3359103)) (node (node (lf 10403094669) (lf 1130534359360454692) (lf 10403094669) (lf 10403094669)) (lf 119860593516738) (lf 2056439) (lf 139652607492186)) (node (node (lf 1324087980348203042) (lf 1103500669518282826) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 48933972254741) (lf 17249018081) (lf 8486511180285328752694))) (node (node (node (lf 9664798852) (lf 9372063002007264231514) (lf 9664798852) (lf 9664798852)) (node (lf 34638307680295) (lf 999900283486847014) (lf 34638307680295) (lf 34638307680295)) (lf 69825498701915) (lf 3391829)) (node (node (lf 117108257235077) (lf 1130507970007253012) (lf 117108257235077) (lf 117108257235077)) (lf 1597507) (lf 1892581) (lf 116558433779736)) (node (node (lf 6375858207) (lf 138001058709546) (lf 6375858207) (lf 6375858207)) (lf 990906280989769868) (lf 8121147447) (lf 119858310889516)) (node (node (lf 11544125602) (lf 855785093397463048) (lf 11544125602) (lf 11544125602)) (lf 1827033) (lf 3227913) (lf 136353133035596))) (node (node (node (lf 647199) (lf 1130494775062216712) (lf 647199) (lf 647199)) (node (lf 9076653869361651925142) (lf 999903583229689918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114587343) (lf 3424613)) (node (node (lf 13745439023113) (lf 1130517865746268182) (lf 13745439023113) (lf 13745439023113)) (lf 55531042021381) (lf 892973) (lf 112161729380396)) (node (node (lf 1843353) (lf 1103500667773452336) (lf 1843353) (lf 1843353)) (lf 1827023) (lf 206716307161176) (lf 9150503889449974857772)) (node (node (lf 846773498580123788) (lf 7969660049559096819724) (lf 846773498580123788) (lf 846773498580123788)) (lf 8120967257) (lf 3227925) (lf 136354743648356)))) (node (node (node (node (lf 1597587) (lf 9150620994035402981440) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 936849887629803542) (lf 16040452267) (lf 16040452267)) (lf 52232909840411) (lf 3244331)) (node (node (lf 1187977) (lf 1130485979237498892) (lf 1187977) (lf 1187977)) (lf 11732696719620923834398) (lf 15504023779) (lf 3449251)) (node (node (lf 155033153003538) (lf 1103478676735262756) (lf 155033153003538) (lf 155033153003538)) (lf 5973254153) (lf 1712305) (lf 125357211287616)) (node (node (lf 6778298403) (lf 1130517868430622782) (lf 6778298403) (lf 6778298403)) (lf 14698586323) (lf 69826438225983) (lf 8412580088802280210486))) (node (node (node (lf 13221568645) (lf 8486484175180238897236) (lf 13221568645) (lf 13221568645)) (node (lf 12953460881) (lf 855785095276511268) (lf 12953460881) (lf 12953460881)) (lf 6241820749) (lf 3350935)) (node (node (lf 12013723795) (lf 1130525561656688652) (lf 12013723795) (lf 12013723795)) (lf 21475369022) (lf 61029808365607) (lf 3539327)) (node (node (lf 1810581) (lf 138001058676774) (lf 1810581) (lf 1810581)) (lf 42336231399437) (lf 2056403) (lf 136354743648356)) (node (node (lf 127005875298467) (lf 1103500669920936016) (lf 127005875298467) (lf 127005875298467)) (lf 12544200349672429617172) (lf 3187075) (lf 116561118134336))) (node (node (node (lf 1206988890464952324) (lf 9372063005305799114848) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 65425170161687) (lf 972878685991010346) (lf 65425170161687) (lf 65425170161687)) (lf 12913288357932668928030) (lf 3391835)) (node (node (lf 10256632915856673923090) (lf 1130525562193559572) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 13624713411) (lf 16644882660) (lf 139648178307096)) (node (node (lf 1826975) (lf 1103496269324222506) (lf 1826975) (lf 1826975)) (lf 5436465227) (lf 17114800375) (lf 136350985551916)) (node (node (lf 26941055131661) (lf 8781623031379431981064) (lf 26941055131661) (lf 26941055131661)) (lf 1777815) (lf 3195149) (lf 125358553464916))) (node (node (node (lf 1695889) (lf 134702523547656) (lf 1695889) (lf 1695889)) (node (lf 106115288719513) (lf 999906881764573252) (lf 106115288719513) (lf 106115288719513)) (lf 53332690051161) (lf 3457383)) (node (node (lf 10268893333) (lf 1130534358420930582) (lf 10268893333) (lf 10268893333)) (lf 125908377247941) (lf 1957999) (lf 139649520484396)) (node (node (lf 1008911880251703440) (lf 1103512762401538096) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 5436465229) (lf 9445854497302812229816) (lf 9150539918246993887276)) (node (node (lf 3288719403) (lf 828753600296828940) (lf 3288719403) (lf 3288719403)) (lf 15101272277) (lf 3277079) (lf 139654620758136)))) (node (node (node (node (lf 872488965) (lf 8486457149184428113996) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 8191210135125922136086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 121510733373595) (lf 3211569)) (node (node (lf 1712273) (lf 1103473177566429196) (lf 1712273) (lf 1712273)) (lf 140200686117039) (lf 15504007331) (lf 3187075)) (node (node (lf 10671579283) (lf 1130507971080994852) (lf 10671579283) (lf 10671579283)) (lf 6107537483) (lf 974899) (lf 136353133035596)) (node (node (lf 125905692565637) (lf 1130534361105285182) (lf 125905692565637) (lf 125905692565637)) (lf 1728707) (lf 140203773386943) (lf 9150503894947532996662))) (node (node (node (lf 11074183301) (lf 9150593983432754987092) (lf 11074183301) (lf 11074183301)) (node (lf 417811) (lf 8781623046772594769956) (lf 417811) (lf 417811)) (lf 1810651) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 1103466581033435156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575609) (lf 16040911075) (lf 139648178307096)) (node (node (lf 14832279693) (lf 1103496269055787046) (lf 14832279693) (lf 14832279693)) (lf 100344827939109294114897932) (lf 1728691) (lf 100067101294636)) (node (node (lf 126456052375714) (lf 1103503968992739416) (lf 126456052375714) (lf 126456052375714)) (lf 119311307415701) (lf 3260675) (lf 126456722931776))) (node (node (node (lf 13758505101) (lf 1103463281693196296) (lf 13758505101) (lf 13758505101)) (node (lf 105015777091735) (lf 972878686393663536) (lf 105015777091735) (lf 105015777091735)) (lf 15101321423) (lf 3277151)) (node (node (lf 1252030385236402194) (lf 1130496975025029142) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 14161633475) (lf 7449894955) (lf 8412634115505134338072)) (node (node (lf 12819095703) (lf 1130525563669954602) (lf 12819095703) (lf 12819095703)) (lf 7449731147) (lf 2089207) (lf 8043645201829859950636)) (node (node (lf 59926672416805) (lf 6124985642184786214924) (lf 59926672416805) (lf 59926672416805)) (lf 1108007568621060246) (lf 3162383) (lf 123159932829786))) (node (node (node (lf 113261375897744) (lf 1103489669972656136) (lf 113261375897744) (lf 113261375897744)) (node (lf 105565532897432) (lf 1071971072872398928) (lf 105565532897432) (lf 105565532897432)) (lf 1585320401457315920) (lf 3260783)) (node (node (lf 12416393367) (lf 1130500273828397082) (lf 12416393367) (lf 12416393367)) (lf 1026937276964839618) (lf 17114718439) (lf 1671244)) (node (node (lf 2886000675) (lf 134703329247300) (lf 2886000675) (lf 2886000675)) (lf 123709085573325) (lf 25502253148) (lf 9150611975841031946284)) (node (node (lf 3154468903) (lf 7453340366678639755276) (lf 3154468903) (lf 3154468903)) (lf 15101272217) (lf 3195163) (lf 8412634137495366893632))))) (node (node (node (node (node (lf 286725) (lf 9150539929242110165056) (lf 286725) (lf 286725)) (node (lf 7449600047) (lf 7010456384819777716246) (lf 7449600047) (lf 7449600047)) (lf 1794139) (lf 3227941)) (node (node (lf 3288473609) (lf 1103500665089097736) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261784) (lf 7969930296323065118788) (lf 136352328261784) (lf 136352328261784)) (lf 15101272273) (lf 3359091)) (node (node (lf 14563877013) (lf 1130514567479771162) (lf 14563877013) (lf 14563877013)) (lf 1026937276964839556) (lf 1144045712428351662) (lf 1884262)) (node (node (lf 11476983971) (lf 134704671424600) (lf 11476983971) (lf 11476983971)) (lf 14027432081) (lf 2105565) (lf 116560447045686))) (node (node (node (lf 2483134469) (lf 9150566957436944203852) (lf 2483134469) (lf 2483134469)) (node (lf 11215908654132681342992) (lf 999900282681540634) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9224362949183415074970) (lf 3473717)) (node (node (lf 5570207763) (lf 138001058463756) (lf 5570207763) (lf 5570207763)) (lf 1144019871287656622) (lf 13134568224772871192612) (lf 3441021)) (node (node (lf 1269901) (lf 1103503965503078436) (lf 1269901) (lf 1269901)) (lf 981897982156300482) (lf 2023669) (lf 139652204838996)) (node (node (lf 1026915284114751620) (lf 1103512763743715396) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 51132995624981) (lf 17249067233) (lf 9150566945342316298294))) (node (node (node (lf 1188963496839159812) (lf 9372062998708729348180) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 20669939732) (lf 909828290939273254) (lf 20669939732) (lf 20669939732)) (lf 1810645) (lf 3490125)) (node (node (lf 117108257235091) (lf 1130500273425743892) (lf 117108257235091) (lf 117108257235091)) (lf 17248559289) (lf 2023655) (lf 8043600154838469885976)) (node (node (lf 6375596059) (lf 1130534359494672422) (lf 6375596059) (lf 6375596059)) (lf 114912724033677) (lf 2023543) (lf 9371765739143089799212)) (node (node (lf 95669055742114) (lf 828752500516749320) (lf 95669055742114) (lf 95669055742114)) (lf 9003002018649834291348) (lf 3383707) (lf 123158993305676))) (node (node (node (lf 253969) (lf 1103472077786349576) (lf 253969) (lf 253969)) (node (lf 135802505322647) (lf 909831590682116158) (lf 135802505322647) (lf 135802505322647)) (lf 17114587355) (lf 3490145)) (node (node (lf 12282224791) (lf 1130507970141470742) (lf 12282224791) (lf 12282224791)) (lf 6778626117) (lf 1630363544824922154) (lf 100067101294636)) (node (node (lf 1843359) (lf 1103489672657010736) (lf 1843359) (lf 1843359)) (lf 1695947) (lf 2039929) (lf 8043699245025388494892)) (node (node (lf 97318390243469) (lf 7231790286609372577804) (lf 97318390243469) (lf 97318390243469)) (lf 8120901717) (lf 3326223) (lf 126458870415456)))) (node (node (node (node (lf 1335429) (lf 8412724209487914467392) (lf 1335429) (lf 1335429)) (node (lf 16040468655) (lf 7969759134248457289750) (lf 16040468655) (lf 16040468655)) (lf 51133398212635) (lf 3260711)) (node (node (lf 1187981) (lf 1130534357481406472) (lf 1187981) (lf 1187981)) (lf 1564735) (lf 6913040483) (lf 3375481)) (node (node (lf 14563877001) (lf 1130534358689366042) (lf 14563877001) (lf 14563877001)) (lf 15436726466) (lf 16040730801) (lf 116561118134336)) (node (node (lf 15235113123) (lf 134706147819630) (lf 15235113123) (lf 15235113123)) (lf 6107603027) (lf 1810621) (lf 126456051843126))) (node (node (node (lf 9463472261) (lf 9150611993433217990732) (lf 9463472261) (lf 9463472261)) (node (lf 106114751766673) (lf 828753601907441700) (lf 106114751766673) (lf 106114751766673)) (lf 6241869901) (lf 3244351)) (node (node (lf 12013707411) (lf 1130517865075179532) (lf 12013707411) (lf 12013707411)) (lf 1144019320927797406) (lf 15369543845) (lf 3383707)) (node (node (lf 12684845197) (lf 1130496976098770982) (lf 12684845197) (lf 12684845197)) (lf 1679437) (lf 2023651) (lf 125359358771296)) (node (node (lf 1324114368627269666) (lf 1130522267282505802) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 12544200349672429731908) (lf 17249018049) (lf 9150593966940080570422))) (node (node (node (lf 10201669764) (lf 9150612004428334268512) (lf 10201669764) (lf 10201669764)) (node (lf 34638307680279) (lf 1071957877524906022) (lf 34638307680279) (lf 34638307680279)) (lf 69825364451407) (lf 3473749)) (node (node (lf 14295408773) (lf 1103489670777962516) (lf 14295408773) (lf 14295408773)) (lf 5033730115) (lf 16711999717) (lf 123155503644696)) (node (node (lf 1302683) (lf 1130507971483648042) (lf 1302683) (lf 1302683)) (lf 990904631520952460) (lf 8523800679) (lf 123156845821996)) (node (node (lf 11678343330) (lf 936849886690279432) (lf 11678343330) (lf 11678343330)) (lf 16577716441) (lf 3260681) (lf 139651667968076))) (node (node (node (lf 1216014783430770704) (lf 1130496974085505032) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9076626847213796245654) (lf 1071961177267748926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114587295) (lf 3457381)) (node (node (lf 48929945346069) (lf 1103500666028621846) (lf 48929945346069) (lf 48929945346069)) (lf 117111747289283) (lf 7315693645) (lf 116559775957036)) (node (node (lf 1581201) (lf 1130522265537675312) (lf 1581201) (lf 1581201)) (lf 1958095) (lf 25233924184) (lf 9371864818334892130348)) (node (node (lf 846771849111306380) (lf 8191020978444014092300) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510288921) (lf 3162391) (lf 139653278580836)))) (node (node (node (node (lf 1597603) (lf 8043735291414593568844) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 972878684648833046) (lf 12819226791) (lf 12819226791)) (lf 50033349713947) (lf 3260715)) (node (node (lf 11879456905) (lf 1130488178260787212) (lf 11879456905) (lf 11879456905)) (lf 11732696719070564040734) (lf 15369789635) (lf 3473785)) (node (node (lf 1270064574955216914) (lf 1130500274499485732) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 5973352457) (lf 140753461969072) (lf 116561923440716)) (node (node (lf 6778363941) (lf 1103500668712976446) (lf 6778363941) (lf 6778363941)) (lf 14295916739) (lf 1720444884563640414) (lf 7822338321638029361206))) (node (node (node (lf 10000375941) (lf 9150566961834990714964) (lf 10000375941) (lf 10000375941)) (node (lf 864788446912544912) (lf 972878685588357156) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101305051) (lf 3408193)) (node (node (lf 14161207443) (lf 1103512759985618956) (lf 14161207443) (lf 14161207443)) (lf 21475369008) (lf 65428391780391) (lf 1245208)) (node (node (lf 1548429) (lf 1130507971215212582) (lf 1548429) (lf 1548429)) (lf 44535388872717) (lf 2056371) (lf 139653278580836)) (node (node (lf 127005875364007) (lf 1130525566220091472) (lf 127005875364007) (lf 127005875364007)) (lf 119311307530389) (lf 3195139) (lf 119859653066816))) (node (node (node (lf 1207006482650996740) (lf 9371981942711529554020) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11437512784544503578646) (lf 1071957877793341482) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12913288357382577569822) (lf 3440987)) (node (node (lf 1252017190694215698) (lf 1130534358286712852) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1663171) (lf 7449976907) (lf 8265006119719660945432)) (node (node (lf 10671579287) (lf 1130517867088445482) (lf 10671579287) (lf 10671579287)) (lf 6376005711) (lf 2040055) (lf 139649520484396)) (node (node (lf 59926672416811) (lf 5534689831825006821388) (lf 59926672416811) (lf 59926672416811)) (lf 1728663) (lf 3244301) (lf 126458065109076))) (node (node (node (lf 1433759) (lf 138001058430984) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 1071964475802632260) (lf 136902151184567) (lf 136902151184567)) (lf 53332690018385) (lf 3359083)) (node (node (lf 84122774184073) (lf 1130493676758532122) (lf 84122774184073) (lf 84122774184073)) (lf 117111747289221) (lf 8523735143) (lf 1490998)) (node (node (lf 1335331) (lf 1130534360165761072) (lf 1335331) (lf 1335331)) (lf 6510223437) (lf 2089211) (lf 9371900847131911159852)) (node (node (lf 3288719399) (lf 828755799320117260) (lf 3288719399) (lf 3288719399)) (lf 16711885013) (lf 3293463) (lf 7822338327135587500096)))) (node (node (node (node (lf 1409359877) (lf 9150539935839179931724) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 8781623039076013375510) (lf 1450033) (lf 1450033)) (lf 122610245066955) (lf 3244337)) (node (node (lf 14027202705) (lf 1130494775330652172) (lf 14027202705) (lf 14027202705)) (lf 140200686117023) (lf 1035953273856082082) (lf 3219847)) (node (node (lf 14698143899) (lf 1103489671851704356) (lf 14698143899) (lf 14698143899)) (lf 6107553867) (lf 811091) (lf 139651667968076)) (node (node (lf 94569074278532) (lf 1103492972534120516) (lf 94569074278532) (lf 94569074278532)) (lf 1728659) (lf 9445881521099734106334) (lf 8265096208204882935862))) (node (node (node (lf 13221666949) (lf 9371954912317672259668) (lf 13221666949) (lf 13221666949)) (node (lf 12282388643) (lf 828755801064947750) (lf 12282388643) (lf 12282388643)) (lf 15101305045) (lf 3457353)) (node (node (lf 1220629) (lf 1103472078591655956) (lf 1220629) (lf 1220629)) (lf 141300197744825) (lf 1892579) (lf 7822194189957278826520)) (node (node (lf 990895282450497676) (lf 1130517866820010022) (lf 990895282450497676) (lf 990895282450497676)) (lf 114912724082885) (lf 9224480056518695862450) (lf 7822239236948668891180)) (node (node (lf 126456052433063) (lf 1103512765085892696) (lf 126456052433063) (lf 126456052433063)) (lf 9003002018649834406084) (lf 3293443) (lf 136352327729216))) (node (node (node (lf 11610988677) (lf 1130484879457419272) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 999900284157935664) (lf 101717107859607) (lf 101717107859607)) (lf 17114603743) (lf 3293535)) (node (node (lf 100615582834835) (lf 1103478675795738646) (lf 100615582834835) (lf 100615582834835)) (lf 15235375299) (lf 7449698347) (lf 8412670144302153367576)) (node (node (lf 14966579351) (lf 1130534359763107882) (lf 14966579351) (lf 14966579351)) (lf 7449862223) (lf 17114783927) (lf 8412580083304722071596)) (node (node (lf 97318390292645) (lf 6272559594774731063308) (lf 97318390292645) (lf 97318390292645)) (lf 1777753) (lf 3211535) (lf 125358956118106))) (node (node (node (lf 1187857) (lf 1130511267736879112) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 999917876880851032) (lf 136352328261814) (lf 136352328261814)) (lf 1585320401323098192) (lf 3285391)) (node (node (lf 14563877015) (lf 134702523695130) (lf 14563877015) (lf 14563877015)) (lf 954875284410613892) (lf 16040911055) (lf 1736788)) (node (node (lf 11208532131) (lf 134703731900490) (lf 11208532131) (lf 11208532131)) (lf 14027448525) (lf 2105595) (lf 9150620983040286703660)) (node (node (lf 4228243499) (lf 8781623033578455236620) (lf 4228243499) (lf 4228243499)) (lf 16711884953) (lf 3244315) (lf 9150503900445091135552))))) (node (node (node (node (node (lf 286739) (lf 8265123235300205346880) (lf 286739) (lf 286739)) (node (lf 11879702699) (lf 8191048005539336503318) (lf 11879702699) (lf 11879702699)) (lf 52233044189259) (lf 3162407)) (node (node (lf 5435957257) (lf 1130522262853320712) (lf 5435957257) (lf 5435957257)) (lf 12953559213) (lf 17248821465) (lf 3391859)) (node (node (lf 119307280490633) (lf 1130517866014703642) (lf 119307280490633) (lf 119307280490633)) (lf 1695939) (lf 2105583) (lf 2031736)) (node (node (lf 12013854883) (lf 138003206307928) (lf 12013854883) (lf 12013854883)) (lf 15101206673) (lf 2105533) (lf 119858981978166))) (node (node (node (lf 4630618117) (lf 9371927886321861476428) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474381430800) (lf 1071957876719599642) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1810525) (lf 3522869)) (node (node (lf 1812127763) (lf 1130507969470382092) (lf 1812127763) (lf 1812127763)) (lf 1144019871287656606) (lf 1603340847750348836) (lf 3473789)) (node (node (lf 1548443) (lf 1130525563267301412) (lf 1548443) (lf 1548443)) (lf 113263389532354) (lf 2007251) (lf 125358956118106)) (node (node (lf 125355869642884) (lf 1103496271471706186) (lf 125355869642884) (lf 125355869642884)) (lf 46734814781461) (lf 17249067201) (lf 9371927874227233570870))) (node (node (node (lf 83572548509828) (lf 9150593986731289870426) (lf 83572548509828) (lf 83572548509828)) (node (lf 20669825044) (lf 936849888703545382) (lf 20669825044) (lf 20669825044)) (lf 1810637) (lf 3178833)) (node (node (lf 14295408787) (lf 134702523645972) (lf 14295408787) (lf 14295408787)) (lf 17248559281) (lf 1892519) (lf 8264961083723387158552)) (node (node (lf 4228112407) (lf 1130500274902138922) (lf 4228112407) (lf 4228112407)) (lf 121510062301325) (lf 8523817079) (lf 112161729380396)) (node (node (lf 95669055742114) (lf 828753600028393480) (lf 95669055742114) (lf 95669055742114)) (lf 14967054547) (lf 3178761) (lf 125358016593996))) (node (node (node (lf 647185) (lf 1130493675550572552) (lf 647185) (lf 647185)) (node (lf 7010591510958326464662) (lf 936853188446388286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967070879) (lf 3514795)) (node (node (lf 819742003801809042) (lf 1130514567211335702) (lf 819742003801809042) (lf 819742003801809042)) (lf 6778691653) (lf 893029) (lf 1409068)) (node (node (lf 1253521) (lf 1130514568956166192) (lf 1253521) (lf 1253521)) (lf 14966972619) (lf 206716307161176) (lf 8265060173910305767468)) (node (node (lf 846773498580123812) (lf 7453151215494289850380) (lf 846773498580123812) (lf 846773498580123812)) (lf 5973385241) (lf 3178773) (lf 136354475212896)))) (node (node (node (node (lf 1597573) (lf 8486511185782886891584) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 7969786155846221561878) (lf 11745452199) (lf 11745452199)) (lf 52232909905995) (lf 3309863)) (node (node (lf 11879456909) (lf 1103463281961631756) (lf 11879456909) (lf 11879456909)) (lf 69823350956087) (lf 827491) (lf 3408249)) (node (node (lf 14564139161) (lf 1103473179177041956) (lf 14564139161) (lf 14564139161)) (lf 5973352517) (lf 2105553) (lf 119859653066816)) (node (node (lf 8338730055520019054755) (lf 138004682702958) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12470404363979179180050) (lf 1153058959936684220) (lf 136351656640566))) (node (node (node (lf 10000343173) (lf 9371972922318135263308) (lf 10000343173) (lf 10000343173)) (node (lf 12953460909) (lf 828755800930730020) (lf 12953460909) (lf 12953460909)) (lf 6510321749) (lf 3277119)) (node (node (lf 14161191059) (lf 1103500665357533196) (lf 14161191059) (lf 14161191059)) (lf 1581121) (lf 1099004218327990436) (lf 3408255)) (node (node (lf 1220749) (lf 1130500274633703462) (lf 1220749) (lf 1220749)) (lf 44535388921925) (lf 2023603) (lf 136354475212896)) (node (node (lf 1324114369164197927) (lf 1130525565817438282) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 12544200349672429731860) (lf 2105569) (lf 9371981917422762115126))) (node (node (node (lf 10201727113) (lf 9371972933313251541088) (lf 10201727113) (lf 10201727113)) (node (lf 34638307581975) (lf 828759099868315690) (lf 34638307581975) (lf 34638307581975)) (lf 12913153249393756454942) (lf 3490133)) (node (node (lf 954846693886673028) (lf 1130514567077117972) (lf 954846693886673028) (lf 954846693886673028)) (lf 5570601027) (lf 2040039) (lf 125354526933016)) (node (node (lf 1302679) (lf 1103489672254357546) (lf 1302679) (lf 1302679)) (lf 990906280989720716) (lf 8523800631) (lf 125355869110316)) (node (node (lf 1417261) (lf 972878683709308936) (lf 1417261) (lf 1417261)) (lf 14967054487) (lf 3293449) (lf 119860995244116))) (node (node (node (lf 1302673) (lf 1103478674856214536) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651826838) (lf 936856486981271620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9371954918371161129118) (lf 3506533)) (node (node (lf 48929945346057) (lf 1103503964563554326) (lf 48929945346057) (lf 48929945346057)) (lf 125907840311491) (lf 7315693613) (lf 123156845821996)) (node (node (lf 1843345) (lf 1103503966308384816) (lf 1843345) (lf 1843345)) (lf 16040845519) (lf 141303956054201) (lf 8043735273822407524396)) (node (node (lf 846773498580074636) (lf 8781316788803793485836) (lf 846773498580074636) (lf 846773498580074636)) (lf 66526963769369) (lf 3211543) (lf 136354877866086)))) (node (node (node (node (lf 106663500726404) (lf 8265096220299510841420) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040452263) (lf 999900282413105174) (lf 16040452263) (lf 16040452263)) (lf 12765570287955625001034) (lf 3309867)) (node (node (lf 14026940553) (lf 1103472078054785036) (lf 14026940553) (lf 14026940553)) (lf 106115691372703) (lf 15369789603) (lf 3506553)) (node (node (lf 155037179559963) (lf 134702523777060) (lf 155037179559963) (lf 155037179559963)) (lf 180325813190724) (lf 974947) (lf 123158993305676)) (node (node (lf 10773348923200854310916) (lf 1130522266477199422) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14295916691) (lf 1720444884563640382) (lf 8265060179407863906358))) (node (node (node (lf 11074117765) (lf 9371927890719907987540) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 999900283352629284) (lf 1466419) (lf 1466419)) (lf 14832853205) (lf 3440961)) (node (node (lf 12013756563) (lf 1130534357749841932) (lf 12013756563) (lf 12013756563)) (lf 106115691421873) (lf 1612353545167495266) (lf 105563317338136)) (node (node (lf 1810573) (lf 1103489671985922086) (lf 1810573) (lf 1810573)) (lf 100344827939109294114947140) (lf 1859795) (lf 139653412798566)) (node (node (lf 100067236438178) (lf 1103512764549021776) (lf 100067236438178) (lf 100067236438178)) (lf 121510599237829) (lf 3227907) (lf 123158187999296))) (node (node (node (lf 9887797121270329483268) (lf 1103458883646619656) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101717107957911) (lf 7969849217236121141290) (lf 101717107957911) (lf 101717107957911)) (lf 15101321435) (lf 3162463)) (node (node (lf 1252030384833749010) (lf 1130488178931875862) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 1728707) (lf 7449976875) (lf 8412580072309605793816)) (node (node (lf 12819095707) (lf 1103500667370799146) (lf 12819095707) (lf 12819095707)) (lf 7449747535) (lf 16712130743) (lf 7527136367765052981292)) (node (node (lf 24741897609229) (lf 5682263784414951669772) (lf 24741897609229) (lf 24741897609229)) (lf 2023647) (lf 3260685) (lf 136353669906516))) (node (node (node (lf 1695903) (lf 1103486371437723656) (lf 1695903) (lf 1695903)) (node (lf 136901614297241) (lf 972888582535184458) (lf 136901614297241) (lf 136901614297241)) (lf 12986944728738600517712) (lf 3391851)) (node (node (lf 101715094462613) (lf 1130494776270176282) (lf 101715094462613) (lf 101715094462613)) (lf 125907840311429) (lf 8523735119) (lf 112162400469046)) (node (node (lf 2617548835) (lf 134702926594110) (lf 2617548835) (lf 2617548835)) (lf 6510223377) (lf 2056411) (lf 9371927868729675431980)) (node (node (lf 4228259887) (lf 828759097855049740) (lf 4228259887) (lf 4228259887)) (lf 14564368537) (lf 3326231) (lf 8043699256020504772672)))) (node (node (node (node (lf 2483101701) (lf 9371900864724097204300) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 828753601236353050) (lf 35737416605713) (lf 35737416605713)) (lf 122610245001371) (lf 3309873)) (node (node (lf 1204243) (lf 1130496974353940492) (lf 1204243) (lf 1204243)) (lf 140200551833775) (lf 1876069) (lf 3375485)) (node (node (lf 14698111123) (lf 1130514568150859812) (lf 14698111123) (lf 14698111123)) (lf 12175256455500821782594) (lf 811059) (lf 123159530176596)) (node (node (lf 125355869642914) (lf 1103496271069052996) (lf 125355869642914) (lf 125355869642914)) (lf 14698569875) (lf 9445881521099734106302) (lf 8412670160794827784246))) (node (node (node (lf 13221798021) (lf 9150611997831264501844) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 828759099599880230) (lf 12282388627) (lf 12282388627)) (lf 15101305037) (lf 3342667)) (node (node (lf 5704458261) (lf 1103473178103300116) (lf 5704458261) (lf 5704458261)) (lf 12953575601) (lf 15504007335) (lf 9150359763266782461976)) (node (node (lf 1302559) (lf 1103500667102363686) (lf 1302559) (lf 1302559)) (lf 114912724082829) (lf 2040053) (lf 8043600165833586163756)) (node (node (lf 1035927981531652258) (lf 1130534362850115672) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9003002018649834406036) (lf 3318163) (lf 139650862661696))) (node (node (node (lf 13758472325) (lf 1103464381204840456) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 7969849220534656024624) (lf 135802102669479) (lf 135802102669479)) (lf 15101321375) (lf 3318163)) (node (node (lf 10268893331) (lf 1130500273559961622) (lf 10268893331) (lf 10268893331)) (lf 1613893) (lf 6644391979) (lf 9150539907251877609496)) (node (node (lf 14966841503) (lf 134702523875376) (lf 14966841503) (lf 14966841503)) (lf 14027448523) (lf 2023655) (lf 8486367059599694495788)) (node (node (lf 103915728511147) (lf 6493920523659648335884) (lf 103915728511147) (lf 103915728511147)) (lf 6510288981) (lf 3244303) (lf 136354072559706))) (node (node (node (lf 1140957193) (lf 1130514566271811592) (lf 1140957193) (lf 1140957193)) (node (lf 1116998273120780440) (lf 1071975470918910040) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15101321425) (lf 3309935)) (node (node (lf 119309428007063) (lf 138001058578458) (lf 119309428007063) (lf 119309428007063)) (lf 1026932878448541828) (lf 16040911023) (lf 1785946)) (node (node (lf 11476967587) (lf 138002266783818) (lf 11476967587) (lf 11476967587)) (lf 15101206735) (lf 2056413) (lf 9371981911925203976236)) (node (node (lf 7449468971) (lf 828753600833699860) (lf 7449468971) (lf 7449468971)) (lf 136903762026649) (lf 3277083) (lf 8043735284817523802176))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8412697187890150195264) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11879702695) (lf 7969732112650693017622) (lf 11879702695) (lf 11879702695)) (lf 52233044189211) (lf 3211559)) (node (node (lf 5436219409) (lf 1130525561388253192) (lf 5436219409) (lf 5436219409)) (lf 1581245) (lf 17248821457) (lf 3506547)) (node (node (lf 119309428007061) (lf 1130522264061280282) (lf 119309428007061) (lf 119309428007061)) (lf 1892547) (lf 1958097) (lf 2080894)) (node (node (lf 15235080355) (lf 134705074077790) (lf 15235080355) (lf 15235080355)) (lf 1008921229322190992) (lf 2007261) (lf 123157516910646))) (node (node (node (lf 4630683653) (lf 8412724216084984234060) (lf 4630683653) (lf 4630683653)) (node (lf 11879702701) (lf 8191210137324945391642) (lf 11879702701) (lf 11879702701)) (lf 6510321755) (lf 3359031)) (node (node (lf 10134659219) (lf 1130514566540247052) (lf 10134659219) (lf 10134659219)) (lf 1144019871287591070) (lf 15369789637) (lf 3506557)) (node (node (lf 1810587) (lf 1103512761596231716) (lf 1810587) (lf 1810587)) (lf 119860593524939) (lf 2007219) (lf 136354072559706)) (node (node (lf 1368103) (lf 1130517869235929162) (lf 1368103) (lf 1368103)) (lf 51133264076869) (lf 2105593) (lf 8412724203990356328502))) (node (node (node (lf 83572548509828) (lf 9371954915616207143002) (lf 83572548509828) (lf 83572548509828)) (node (lf 1499191) (lf 972878685722574886) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3277139)) (node (node (lf 14295441557) (lf 138001058529300) (lf 14295441557) (lf 14295441557)) (lf 9445602264933595545776) (lf 16040911015) (lf 8412535036313332006936)) (node (node (lf 6375596055) (lf 134702523826218) (lf 6375596055) (lf 6375596055)) (lf 990906280989769924) (lf 8121147495) (lf 116559775957036)) (node (node (lf 11678351531) (lf 6494019600652427411464) (lf 11678351531) (lf 11678351531)) (lf 1777875) (lf 3211529) (lf 126457528238156))) (node (node (node (lf 385055) (lf 1103473177297993736) (lf 385055) (lf 385055)) (node (lf 9076653869361651925158) (lf 972881985465417790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140202699612319) (lf 3391845)) (node (node (lf 1253401) (lf 1103496267982045206) (lf 1253401) (lf 1253401)) (lf 55531042086981) (lf 893005) (lf 105564659515436)) (node (node (lf 1581209) (lf 1130517867491098672) (lf 1581209) (lf 1581209)) (lf 16040714443) (lf 25233924214) (lf 8412634126500250615852)) (node (node (lf 792728653582860428) (lf 7674512144379207122956) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426865689) (lf 3195157) (lf 139653010145376)))) (node (node (node (node (lf 1335443) (lf 9150593972437638709312) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 855785094336987158) (lf 12819226795) (lf 12819226795)) (lf 52232909905947) (lf 3195179)) (node (node (lf 14026940557) (lf 1130484879725854732) (lf 14026940557) (lf 14026940557)) (lf 11732417495893667069982) (lf 843875) (lf 3424633)) (node (node (lf 7969822186296669536392) (lf 1130496975964553252) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 5436383241) (lf 2105521) (lf 123158187999296)) (node (node (lf 1351717) (lf 1130514569895690302) (lf 1351717) (lf 1351717)) (lf 1745107) (lf 2089087) (lf 139650191573046))) (node (node (node (lf 11074084997) (lf 8265123246295321624660) (lf 11074084997) (lf 11074084997)) (node (lf 11879686289) (lf 828759099465662500) (lf 11879686289) (lf 11879686289)) (lf 6510321741) (lf 3309887)) (node (node (lf 10403111059) (lf 1103503963892465676) (lf 10403111059) (lf 10403111059)) (lf 175926223028272) (lf 1892455) (lf 3441023)) (node (node (lf 1548437) (lf 134702523793446) (lf 1548437) (lf 1548437)) (lf 44535388921869) (lf 2056419) (lf 139653010145376)) (node (node (lf 10847144912193109418018) (lf 1130534361910591562) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 12544182333624451366932) (lf 2105537) (lf 112163071557696))) (node (node (node (lf 1155085) (lf 9150621011627589025888) (lf 1155085) (lf 1155085)) (node (lf 65425170161703) (lf 855785095679164458) (lf 65425170161703) (lf 65425170161703)) (lf 105785658228184424664121374) (lf 3539285)) (node (node (lf 1237015) (lf 1103500665894404116) (lf 1237015) (lf 1237015)) (lf 1614019) (lf 2040037) (lf 136349643374616)) (node (node (lf 1564831) (lf 1130514568553513002) (lf 1564831) (lf 1564831)) (lf 1695823) (lf 7986798647) (lf 126455380754476)) (node (node (lf 26941055131685) (lf 999900281473581064) (lf 26941055131685) (lf 26941055131685)) (lf 2023641) (lf 3178765) (lf 123159530176596))) (node (node (node (lf 1433745) (lf 1130500272620437512) (lf 1433745) (lf 1433745)) (node (lf 9076653868811560468630) (lf 972885284000301124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843297) (lf 3539301)) (node (node (lf 48929945329673) (lf 1130525562327777302) (lf 48929945329673) (lf 48929945329673)) (lf 125908377182403) (lf 7315497005) (lf 136350985551916)) (node (node (lf 1843393) (lf 1130525564072607792) (lf 1843393) (lf 1843393)) (lf 1712209) (lf 16711884985) (lf 8265096202707324796972)) (node (node (lf 1433647) (lf 828752500785184780) (lf 1433647) (lf 1433647)) (lf 8120901657) (lf 3227927) (lf 139653412798566)))) (node (node (node (node (lf 1089541) (lf 8412670172889455689804) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 1071957876451164182) (lf 16040583343) (lf 16040583343)) (lf 12765570287955625000986) (lf 3178801)) (node (node (lf 1450129) (lf 1130493675819008012) (lf 1450129) (lf 1450129)) (lf 140200686117047) (lf 15504007363) (lf 3539321)) (node (node (lf 1270064574955216914) (lf 138001058660388) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1663051) (lf 974931) (lf 125358016593996)) (node (node (lf 125905692565667) (lf 1130525565012131902) (lf 125905692565667) (lf 125905692565667)) (lf 1794259) (lf 1720444884563509310) (lf 8412634131997808754742))) (node (node (node (lf 13221601413) (lf 8412724220483030745172) (lf 13221601413) (lf 13221601413)) (node (lf 450611) (lf 7969849213937586257956) (lf 450611) (lf 450611)) (lf 14832853197) (lf 3522881)) (node (node (lf 14161240211) (lf 1103464382010146836) (lf 14161240211) (lf 14161240211)) (lf 106115691389105) (lf 1612353545167495206) (lf 136349643374616)) (node (node (lf 12684796045) (lf 1130514568285077542) (lf 12684796045) (lf 12684796045)) (lf 100344827939107644646129676) (lf 1859763) (lf 139654620758136)) (node (node (lf 126455515504802) (lf 1130534362313244752) (lf 126455515504802) (lf 126455515504802)) (lf 121510599237781) (lf 3252619) (lf 125357211287616))) (node (node (node (lf 11611021453) (lf 1130480481410842632) (lf 11611021453) (lf 11611021453)) (node (lf 105015777091751) (lf 855785096081817648) (lf 105015777091751) (lf 105015777091751)) (lf 140202833862875) (lf 3244383)) (node (node (lf 1252030385236410391) (lf 1130494776001740822) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1859779) (lf 7315480619) (lf 7822338305145354944536)) (node (node (lf 14966579355) (lf 1130522265135022122) (lf 14966579355) (lf 14966579355)) (lf 6375989323) (lf 17114783975) (lf 7822284272944942678060)) (node (node (lf 26941055082509) (lf 6051198665889813790732) (lf 26941055082509) (lf 26941055082509)) (lf 1826967) (lf 3293453) (lf 139652204838996))) (node (node (node (lf 1695919) (lf 1130507969201946632) (lf 1695919) (lf 1695919)) (node (lf 136902151184537) (lf 999910180299456586) (lf 136902151184537) (lf 136902151184537)) (lf 1585320401457348696) (lf 3441003)) (node (node (lf 10268893321) (lf 1130496975293464602) (lf 10268893321) (lf 10268893321)) (lf 125908377182341) (lf 13503584176538181550126) (lf 125356540198966)) (node (node (lf 2885984291) (lf 138001461477438) (lf 2885984291) (lf 2885984291)) (lf 12396644407632502292496) (lf 893021) (lf 9150593961442522431532)) (node (node (lf 7449485359) (lf 855785093665898508) (lf 7449485359) (lf 7449485359)) (lf 16711950553) (lf 3162395) (lf 8265060184905422045248)))) (node (node (node (node (lf 4630585349) (lf 8265123241897275113548) (lf 4630585349) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 855785094605422618) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9224371956933029675210) (lf 3391797)) (node (node (lf 1543675923) (lf 1130500272888872972) (lf 1543675923) (lf 1543675923)) (lf 140200551833759) (lf 1603340847750594628) (lf 3391869)) (node (node (lf 119857371898002) (lf 1103496268921569316) (lf 119857371898002) (lf 119857371898002)) (lf 113813212455107) (lf 679987) (lf 125358553464916)) (node (node (lf 1026915284114751620) (lf 1103500669115629636) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1744981) (lf 9445881521099733975230) (lf 8486457137089800208438))) (node (node (node (lf 1122313) (lf 9371972926716181774420) (lf 1122313) (lf 1122313)) (node (lf 100067571941522) (lf 855785095410728998) (lf 100067571941522) (lf 100067571941522)) (lf 1843421) (lf 3391821)) (node (node (lf 10182981044251920580612) (lf 1130496974890811412) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12953559225) (lf 1958119) (lf 7527091320773662916632)) (node (node (lf 2080595991) (lf 1130522264866586662) (lf 2080595991) (lf 2080595991)) (lf 112713566560397) (lf 2007269) (lf 8264961094718503436332)) (node (node (lf 1400875) (lf 1130534363252768862) (lf 1400875) (lf 1400875)) (lf 9002984002601856041108) (lf 3416479) (lf 116561923440716))) (node (node (node (lf 13758734477) (lf 1130485978969063432) (lf 13758734477) (lf 13758734477)) (node (lf 105015642841239) (lf 8781623053369664536624) (lf 105015642841239) (lf 105015642841239)) (lf 140202833862863) (lf 3342687)) (node (node (lf 12282175639) (lf 134702523662358) (lf 12282175639) (lf 12282175639)) (lf 55531042021443) (lf 1630363545496207434) (lf 9150593950447406153752)) (node (node (lf 1302681) (lf 138001058758704) (lf 1302681) (lf 1302681)) (lf 1712335) (lf 16577781943) (lf 9150449846254446313516)) (node (node (lf 97318390292621) (lf 828743704692031500) (lf 97318390292621) (lf 97318390292621)) (lf 66526963769429) (lf 3260687) (lf 139652607492186))) (node (node (node (lf 3288473613) (lf 1103496267042521096) (lf 3288473613) (lf 3288473613)) (node (lf 136351858475160) (lf 1071978769453793374) (lf 136351858475160) (lf 136351858475160)) (lf 15101305049) (lf 3342703)) (node (node (lf 10268876937) (lf 1130507970409906202) (lf 10268876937) (lf 10268876937)) (lf 1026937276495052932) (lf 17114718415) (lf 1835104)) (node (node (lf 12013838499) (lf 134704134553680) (lf 12013838499) (lf 12013838499)) (lf 15101206733) (lf 2056381) (lf 9372062976718496792620)) (node (node (lf 4228243495) (lf 936849887495585812) (lf 4228243495) (lf 4228243495)) (lf 136904298930329) (lf 3293467) (lf 8265096213702441074752))))))
set_option maxRecDepth 524288 in
private def p21206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15cc5a182b900ee083c1518247174a257c5a7805f02460c9c5d38b9d0106136c4354ba79206239443e80a5010618725d2c5750ae60d541ac835b171e2e364d38aa31359257e2ba8adb0ae60ae415182471686083c0fb895f10fa253c041806b16d22c625b0c6890c11257e2b982b90546091c5a1820f163a07dc5d2812309b623644af8b8d16c12e960fb8b9f00d617742db85ef0c122e9446c895f16c204845d14ba583ee2c625d1c8d9117e21ac5d0c0e901a12e7e041807f10ad2e7603585dd0b6e182458c88d912be2d82487c1d703a2243a5cdc14f012201145bd800915f1172634485c8972715d456d887c964b2c744518b250af615d42b988d71726051c5b18940964b01ec5924b939146235c5c98b05173607dc2b982b90546091c30e4b9b8aea0d645cccadb126d2c96041807f10d22c9444d4b93813a02945c94b97810e01aa5cac099090605c25c9cb3311e92e4603a82aa971f15d456d4b6196c218725c6cb1f00f6020c03f886b164a227244bc1cf112d2b4e0168ad29717006c0214b898ae614cc294814f168609ac1554b878d361742589cb1304412e161238b18952f14842bc8a970d052e0e1eb89b297030f5c4584b6996d218225bfc5d90d32173a5bec07f03ae08825bdc57f0afa00ac016813a96570d745954b798bba01aa5bbc17903552cae2ba8b2a96df003c0e54981841e072a451c981169e2c7c5b788a31291257e04e80a5166623da48bcadb1205228e4af8b0513022dbc5a782130ae6053c15382ab048e098448b88a296eb010c00080d096e700bc024491791c207440fe8917027e029403f81fd16e601e41a7861c96e715ec04c8512922f0ab447e8af90012003c0cd891700fe008c028821f0c33174434d861892bf2dbc4af4b7186ba01e25b7c21316852d9e5b3806a96db1a242f74b6b8bde2da634485dc96cf177c56880d09303084c4c0817b16cb13140db461d80d617742db85ef01b116f62de861c96c72a8c2894b5f96be24240a388d496bf04fc0a188ee96b3021c04188809303084c5ac8b050ae6053c15382ab055a095c130808b00f2048c5af894911c2257c47e81fd027e0d3c58a808706be26025b0c8f7027e23625afc95f122e073c4a44b5d8d3217aa5adc02b00912c46021806b162217125acc18303952c6e12382ad16b12c165828b4712e52c165828b1b0afe086c0f2820f168626325aac1f30ae601ac58a85dd055a16dc1518609048e06a2582c14f16092cb65968604960f04fc0684b05960e091c5aa8b1b03c625cc5ad888b010607844ad81f10ae62c141538213025a250c4698b19003618142d885c500862634074825911e12d6e5aa8035157226325acc21f15ae06a25abc6990c092d5658d8b53968e2d3a5a8c69b0bf12d3e2bf81e903da083c5a54b4d83da2d2e0be81ca969317e434d85da968f053c2b98209057a0a9a58dcb1b13192ca659485e096372c6c5a14b4580da08ca5a1c573029e0ae41534b41814a2cfe0358b3d8bba2cee2db8b398bde034a599c15515f12c6e2b98b3316352cde05380e496672c7c4ad86e5041225cc0e7892903a222d4039824704b223c401a819b001e2be40968b32966b17c433d860a9667242c052813f11a62ae444580e90036020c598c0d100862cbe2f58b2d8d3217122f3c69b0bcd2cae19e8326965306a4593c5bd0c192c960848b2380560112356c6ad0ceb1a8433a4b218c1a01ac2de85e0962f15d458b4b1f841e071a0d2caa3137d06760ce800b03492c762b9825916370ae41514b1982f206a258bc0af023d2c5610f8b1380d6185c588c6990bb12c3e2ba8357161b2b6c4d74b0b80da01bc1554b0982f606d2583c57305462c1615c898c960705ec0db4b0181262bfe018804895fb15142e1859495f700c4552469d8d3a15e257cc575023d2a362a28a8c95ef14c429482a586160da41ec42a3854a01cc1514af38ae6085c2818075054d17062d084f90b39061e2a083f30ae106160c281870a7515a61d6864d0ad2170434a45c38d52170c5794af581be09aa2dfc5790b7e1a7a2cbc5450b2d187e350861e95e71a2c2b24af18aaa14f42d582730ae116fe2df866108ed2bbe0bf801495db15342cb46278d56189a575c4750c921a843304ae98a820e3c1fa8443018e0ef2573c4430b192b961c1851295c7025c11946218d221882570c231045201e256fc2870b19070e10781c295bb0b4c2434adb86c60b4c1944ad984422b5e30286990c2d2b562ae830a95a7024407f804695a319ec2f84acf86c62b361858acb8976130e261853a8cd312940c0c5790cd21a44351417f82fe060429d4ac98aba0d8c1854ac7910e2b161b28328958715bc560c10d08012ace04c8ab2957f0db403c4abd887a0d2255dc52b0a6a0f621bbc35106ed2ae60488ab78212011255ac0911567042c0234ab18206100232ac6990ca92abe21e834c955b024c024448786c60c8a240c48709021632555c87d0822221a550c2d115412aa61af8aa7859e0c2a552c09500912a8e0a8847d06c211b2550c33b06ba0c8a54fc579055e1a7c3508632953b1114144858c953714c42928287153311142c64a978d561a7254ac18303852a4e2b384a115231a34333c6a10ccd2a3e21e858c882f109c20b4a8d8ace1654545c68b15131aac3544a8787d215aa542c5490ad10e561c983950029) (ReplayFast.packedGroup 6 0x93c0f7806b0bbe19ec3168b29129e16dc4c7821304122e1649b85b112c916de2bd85b7040e144a2dbc4110b6e26ba594c57b040a144a348cb850555093e20889a7010a074c4d78b0f028601042b9824f129e07f403585dd0bbe1a2433d86090c5a1a4461782ab048e2c6449b825712f91a4620889af03fa050c2c88293048e1a442dbc14303fa2fda127c1d3082226bc5878143008215cc5e681cb126e003c0b9817d04022474035801d0bb2177434c86890b8a182402181a901ce091c07282ab186609344c741d38aea2b6c28385b7135a102c20989b3010a0d4459481ef0416085410b821112de25044cb8959028201ac2ee86890c122c4c58c81d309ba093a5bac079045e015c0f64ad795ae2c622dbc5070b6d2ce6041807d113d16de5948217185e2ca410a820b03de101c2078411028615d42db8adb134e259449b808506a605e40358b210bb2177434c86890c2e182411081a909d2123c12745b79652084420885b696572d1c4b24b298ae60dac5cd4657839e1b92229cb4712dd0456594806a8083052c08a808300fa021402088f911262414595850b184901065cc807500e605445c78b7508a601044d684db137d01062298c05171e053c2ba85730fbe01042c88c2a808304f45cc8c05029a01cc03a811516ea30dc2fd86890bde23c4052804101a5114e0398075173204545ba8bcd12b6053c4a5815112b216440a688d9014a3014032813d08a6195c34480411671301608a8083010a2e3c60289a70a222592602c411022a02140a889b3010614444b74115973201d40398575022a2b6c5ba8c24822b2e6409e807500e630840a78151182a301403585db0d3617e408a4c3791e230d605281168bc7178c0354c21973204f403a80730aea05340a78151182a301403585db0d3617e456d8c21186723bc20888e4986326fc2088b0c982b30540fd81fd16ea266260acbcd12962dd46014c0580ea01cc2ba8b75161e301460a4b0d8aea2c32617c575132e2b6c208898e985b16dc20889589857136c4c74c298b22114a613c0e901a530965cc8bcd0296308e5d6890a980707ec6014c21814a0442128c1cf0ea5092e128824b152d307e0e7894a983b17640354b99829a2e6248bc57506ae245a60dc50911f1305e60b8201040624ca60bc94303fe266260acadb1359304e0e6822097f31644208845297ef15d42b985910fbe0a4c208840f080e136426a8937049f093c1248a96973305445cc813d00e6235c4778c1317ee305c46c81cb00263054478820118362c84041807d17f2237260dc075183312bc1854c1597320544477807500e6235c5fb8c13027a15cc28184af18322c840ff8c1496432c840d54c17973205444778bf711ae304c09e807500e615cc0fc8c1711e2140c25781ab0c1a19742f0806b1833020c04288dd0a1623a260bcb99171e136c4724c159712238a609c07302e605e40e588d8982304f42f94b999732304460b80cf00e6054460a8c1302c2052c47f857515b6263c208870c95af2b5c1124c1382a2033c60985330a52305c1378977055a033c294853107b22f0c13ec56f04f91a1635086850a41305e0678073171117ce306865d0be6036260acb89132d304e5cc8c11819e14cc294828b049a09bc3794c0f82a22422606c6890c1206a2604c34b15520d225ccc0cf029601cc2ba85330a5223d45c4815104de24cc4a08c0917322ff62ba857317fa0a343ef4c0b8aea1eca604c1511282052c47a857502c21ecc5ccc4111731186e00e80428b93172430d4c07839a301a59dc111167617ea603c01900a1301603a80730ae60d645ce89be9807080c4ad4c0195b6263a5ffc05f03d52dd62b98b9c96632dd432e860d035200140018b3096eb17342f98b74961f0d6c5874b6996d206b25fec5750f092fee33d862c97f318bc4484bf78aea0d5c56d88e497eb258412688dc975f15cc1048bae97bf029409f824d02222f7c5f9cb6d0bf52fc62f081c10c2b197430a4be582fa2f922ffc0a1028217fa5f7c19d03422fb60be81e88c5f077c0e345ff851e0444317865d0bfd2fae5bf806a97d300d40f0817d03352d260358b4902212f9e31a82b297cb076c0e44be382020a0a5f0c5c90ba52f7e05280d097bb15cc0aa8209054d2f6e2bf8bd983da07ac5ebc2050395184e33d861297ab185432e85d697a72d1c47c46358d1e18d25e8cb7b16492f3e048804c979b060c10681ca979700d409d4bc9840e06d25e3c567178b15e434686a10d3d2f0e294853101f204341ec4bc1814e03c40a680e48ad30e2c1f384290ad12c261038b08977f15142b34bbd968e2ccc091800f00122d3c0cd4691898a06ea328c6a10ca11a3e348868e977717840354bb991fe054c4714bb782a623f2324c6a10c912ed615b88fc97672c6414682249763263c1ac8998975f05541554b178392071c007807315f1054e0a98b168d53006400d88a5025223222cbc6ab0d52165a5d6c8f709b6240a5d5c0f700892ea607b804a95572aac4304ba7805a012a5d2c0a916652e762608502973712fc281490f82b2243a5a1cb7b1571243e12c80e4912f243c44b889c964b022402245b78aea2b6c4a745b183ee01ac2ee85b70c1217642d886171685257e592895f16092d5610781c7039607340b98b54968715cc58c824705462c76156822492bf2e6c58e81f70aea)) (q (ReplayFast.packedGroup 6 0x1042ba862d02a6047c26c8011013a02a41028b6b16fe136c49b88e5119a05e412680e90be203525bfc153129e23640a289aa96d723c44ad8943028a09340bc8b6b0be317c433d860b183206ba4d5c5750082047c054809d02a60d6426d892b117e2364074824d01a217c433d85df00d601f4091889c8c5b0104316899581ae308a205c57516fe102c5e689ab132a136c56d835f134d102e06b8b7f081623bc03b8509008215d460b8ba302a6047c007809d0152072c56d803f06be2e725d1c35f1209102e03b80d7008215d41b0840b06ca24144d3811f09b6003c0e5895296ff01dc28480d7008215d41b488ef17462f346018b7f175b047c0078b649747035c1b488ef0a12305c0428077008215d45bf8153023e003c04e80a903962b6c01fc34f007e01ac2ee86890bde2dac26d893711ca2e844664b6b91e2234c5d08942807f0d3c01f892b11b209340358b6b17452dfe042834f00ee035c2ba890b15b62eb44818be503b2071c4798893039a01ac00e832f16fe01525fac14511e223945d9c4db11b12e861268ba0976307fc4954b9d81ae01f404288ab024624125cdc0d7008215d447f894b16de047a477c145029223bc0a9890881af035c5ccc5750df92e161b58078970707443a44b6997fa302a0d2c5750ae6069256bc2170556091c15382ad15ad2cae0b981c9165307345894b0d80d6177434486090bb21a6430b8bb2937b09343c2496b86d625aa4abc141027e255c471c3d711c5074e2ba857303a526ae1b5835f136d26561af8952932315d44ac89bf15b6136c4d649578282050c4cb492596d201aa46bc20500f118b610281c70c0b08bc03c41d38b221f7a06bc1d301ae18140418085127e2d1c31646058ae6235c30289251322084c5ce88a28c0b255c2ba81d30ae6111c4d58995124a2a8c2ba893b12ce181456d813f134e0d642d88b5512a524964ab81d301ae24924cac9ab09e2035c2ba899515b62ec24d5c8d701ae0a444b589909333141c148499183a6035c49f895791ae035c4ab864505220d544cc88a312c207dc4c8499992ae081c5a380d711ae255c322829106aa30544c8495786de035c2bd895705220d544ca8b470a25265660b899183a6035c1eb83c911c62654052813f01da2cfa4abc8d712ae25ae2b982171735255e0e980d707920c4c4ca493f8aea15cc5518990924b15d42b98aa3168e2642474c5750651235e1b481d289ab13cc3e340d783a615d42b980d7010601f4042862d09aa2e3c55189a70a12136c4db46d1840e01e2316c5750ae62a8c4b344d58aea15cc55188ab03b2254a06bc57515b6035a259c57306aa135458640d78282074c06b83d7079223944d580a501da2cea1bbc5ef0d1217ec08840d78636035c0fd814103a601ac2ee86890bde0ddc26d83d711ca02941e480d301da26aa1bbc0d703f6050403585dd0d1217bc0e98369096619143168377043e0f5c47246458ae61352259c4b30792029406980ed13790dde2ba81d30ae601041b4846d08de035c0fd814100d6177434485ef0bb21a6432284470c5a0c6410f84b306ee141c302cb8311d112ce1eb88f0843f050410f440b86c20db44db40d78aea2b6c0e985750ae612cc06b835506b22a8c4d340d78966080c0a081d300d6177434485ef01ae2f341eb88d9014a0f2406980ed12ad035e25981d3081618140e98141040601ac2ee86890bde035c316c3d711ae02941e480d301da24fa06bc20300d6177434485ef0bb21a6430b828b07ae0f2406b862d0c5f304c0e4462d8bba1a24304801302e606ac2578af681af2fd44b588dd01da035a315c08b00f118160e98041040a0da426cc09700f1102e101814112560f5c20544b383a612cc2ba8573135e13641a885e1954626da26cc95b179a250c1458c1702820f5c10f88f0896715cc1b684b309ab08545ce44b386da0504284841307ae0f24125892b12ae2364258c0ed08a70934598441383ea07fc496440f86da05041eb824b1256102e10f88d8849715cc1088b9a843f0294126861c83a715d456d824b03a6020c4b780850a2226ca0ecc2050c5d074e0e9824b137e26b40ec8997080e01042b98bcd041e2c7c4a081cb05560a9c0e6820102e6091c15681a90c0a1a6430b821f08a507660e9824b137e07645e6840683b3074c12589bf03b2101e26d895883b3092c4a081d3137e0d640a0820300d6102c209840712de080c03585dd0d12182458981cd039205cc0be8b210352249425984b10492076454b44078bb21a642e7824b040a18bc0e38c071161092e2ba8adb04950a465828998849f006402a424b8822074c5878143135e093c2f0894f0496263c109820916562e12125c4110bc2253c12781ef00de074c4d78407081e2c3c0a180410b22135426c862b040e2594041806b0bbe19ec316865905260a44156897d049630cc07c817108de1142315c1d3082226bc2c885e1129e093c0f78143008215cc49b81790c56091c1268c3312fa03e436880e507a2029c4d580ef119918ae1498c0d0c55178612781ef03a610444d78b0f028601041078bcd040a263c49b89650b22020c03585db0bbe1a6c33d85f90c5a0a4c123824d186625f407c80e5013a04422dbc06b0bc2197433e84f6849f093c02085b716512cae0418b2a9653026403c45b786be093e0e98411135e2c3c0a189a7010a) (q (ReplayFast.packedGroup 6 0x4b40ec88d086ef15fc2be857503d20d241bb85eb0816259c4d981d108221d222f5c57f03d215d444f88b108221d2444b840d0bbb00bc55c440d8afe14cc294857b04ce0b1c5b4440b8aea0cbc3a287c103a210444b743778aea22744ac895308220cbc3e042618826050401f8869110221ac437808706a205e403585db0d3617e430781c103a2215c096885b03b302840884041807e14a4298804100e604f41bb88ff1206218447a81ff0816308c4858be503b2071c0e5835911e6224c0e6800b004610341308081120a303c223814d09672acc1ec440d807e21841978aa51209102e10d8c1a86ef01041bb814d0a6614a4137803f10ee25dc08482c104f10dde02085330a521424205893706ee09bc472824d135e15cc3c7859102a226b2205c04102a214cc294837704de14240208073081a072c259803f0aea15cc434885f11162aac443824d0815103620685dd0bd510364ad892b11b2093420645eb8aea1e1426d8c308963093405281ff02f212c226ec5750f0a0c643c04377829a010601f8041040a072c1bb84b310c10dde0208205039600fc1bb84b310ed0dde2848041040a071c0e681d917ca05042f584dd007e0ddc43e45eb813617861af807889bb010410281cb0967002c5564377807e222c1ac803f10d22204432885703fe008c197808104c32fac02a4041808214244ab8c22808300fc1308509184612cc020887712ee024c0848b7b00890106299852904de01042b98377126e23944d78179014a09343c784f3096317cc0d7437786ee137412684b08bbb16c44c88b6903a60b044c645b1882230cc126894086ef12c4052837701b1137626d89428967142461185330a52098413780410aea15cc4a5894f125623644ad824d06b2103410f8aa30aea15cc1b4846d007e21ac4a98081113a05a45e8440d8aea15cc4ac8c2d081716443d242ab8a6614a4137803f0aea21a442f8877155626f2130c2610a120694148c03f10fa136c4454261807e21ac0d2cb7b1751035e2ef867b0cb2035c1eb895881af253c4ad835901ae23da079c0f30089035e5fc894a815300ac5924041808207ec0fc893280832ec44a5403f807e2d1c02080a9034a00fa020c03f01522f3406b840b02462d3c02086e5177a225a020c0a9007e102c4518041042615cc15382ab02d601e41b68261052223740a3896e81af00fc05480410ae6084c1558261179a0a445af8249132902a62ba8adb007e01042ba80d7023e003c4c0857501ae010408f8009001e02a401f84b3081a048c5a786e50336225a06bc0a90522018c033803f01ae01042b988f511f2137458f820f0396073415382ab02e62c6a26ec0d70522018c033803f008215cc4ca8ad711ed06960d288a285232e3c01f82910816228c4b5803e88172d1c01f4291807e14cc29482910816054c2f88bdd175e0adc135440b810600fc06b8bd2852300fc14881ef0816054c5c4440b807e01042b981ef054e035c47a81f3176a23e2148c40b007e15cc1488b0509ea1c1a148c291096700fc0a982171711102e054803f052212cc1078217081a2c1403585d90d32171420584db0b6224da259c153171200fa148c0a9007e0a2c06b88f9120623d4148835906a22664482429181ae00fc020857300d62d542ee899511ee1a2410b86090d2102a601f80d7008214cc294857304120a9c15582b7176e09aa01fc575007e02a4600424986da1912054c0d7007e2ee447f85750082047c05488c901d20a442f886a91716171c34d85d10492051c4cb893f02462294125c32f00a50926148803f01ae2ee447f85750082047c05488c901d217c45c585c50d3217ac04e80d2807f15d456d803e834b0d9c322403f849200fc5e6899502a62fd4124803f179a26542ba8041023e02a404e82910be2054c6018573034a239446680e9167a01ac1a784b3161e2e320d2c249007e2f344ca85750082047c054809d052217c40a98c030ae60694035835706b20d442f089be834b2f3425885dd0d1217bc0d284db09b906962ee86890bde22fa01fc2490522035c2ba85730af6092c1488249182e18bc2ba8041023e02a42f881530c5a092460b82910c5e054c2f885750082047c007809d015200fc46988c306ae0d641a881a5136d230e58b85750082047c054809d0be2054c03585dd0d1217bc59488dd11862e8449648d38aea010408f80a9013a00440a989ab16d518be06b890b132a23e448188f506b218bc0a288ef07ae2352317c08301ae01ac2ec85dd0bbe1a64344867b0b8a185c30486590c5e23541268b2b035118be04180d707ae24242c888d3001e18ba469c0d711a6186c02188f3002e007c0be8015059e2402469c0d707ae24241e8845107d6241a45fcc2711a5137661388be89632ecc478440d92ca251426d8972807f01dc0e5803e84972d8c477424986d61914148836b049201042ba811f002212fc18542498826035c47c890311ea020c12483d70792235448381450961092606b824b11ee05e426b84dd11f2020c2ba857311de242448b8b2100d62c342ee86890c122c642a782490fbe10342028a968c5b24dc47288cd049a03a459845f182462ce2205c5750082047c0548153117e23640748b8a852315d4284840b052217c426d8c008be3102c5cd82051295102e020840b0be2081c26c45f18aea2b6c2848c170816) (ReplayFast.packedGroup 6 0xfc430440b807e21da203c02b17510dde0a680f901c90c6e0418b8a851f14142c6421d829a03dc07241f588da0e5c21141d98c2617f20d2c6310c7903ce01680f282a72d1c020406b8d3217da020c1f512fa01040fa8976808301040a981f5029614cc294826900d62f342ba811f001e06d410a821c80d70104299852902a607d413481a500d615d40a5811f0012048c2be85730a62076426e8349154612ca0fac1a5008200fc2ba814b023e002455c887d10ee01ae090812302a600fc2ba857310de217c5cf885710b607d40a28021051e01442e8869b0bb617e4035888106ae2a8c443428f807e07340e88b1710d506960d28207008215d40a58bac834b01042ba814b023e003c5eb85750082052c08f8009012e054c299852904de00fc14781a510ed0a3e2ba814b023e002404b812302a60a3c02482aa83b3076447042ab807e21ca147c097156e00fc2be886910fa217c435824d09b61374445850b069108764a484db131907661268930808301044bb8041007e2d0c43b41a5808a04244bb4041851e01040ec8b43034a0aac10e898c85570854299852904d213040dd4249829a096c07241d983b201042ba82ab0dfa00fc1248aaa855700fc2ba85730af6222c5b185b0852313040db428f80822f342f98948843b136c4be41d9808214245e681d9052215fc10e828f03d600ac556428f812e081c299852904662ab4160800b179209a407b804c843b177410e4251829a01e210ec5330a5200bc5848ba904d107660208bcd007e21ac5bd803f179a21ac04b8045021225220e9c17b0341035e03585df0cf61964226404181ae010447e88f9007e21842bf85dd051e23cc47b81e50cad035e02085750ae615ec06b898f03b22d8c0e941d99266258401f887703a624fc0ec89190bba25da0ecc36d03b204fc47141d982ea021c1a881f30ae617e459085d9095e1a6428186170422307c11041d3932e10444bb803f10ee17741478961123215fc2ba894b03ca0c6a089c2110a05035e0ec80410af615d42b98b6303b2010401f80d710fa26bc4d6859102260a3c4be4113807e21f412885dd12f9035e06b81d9008200fc205821d03a6044c4438989051f024408485dd06ee0112089c359082605042998529082216442068b6904de053407c81a5007e0a3c0458171025a11bc42d844f0142197c08986310c010a3e1478b9f00de01ac0b885df08de19ec32c844e83a701040ec80d70816101c02081d901ae102c20881d2843b25bc1558411043a1032205c413028200fc29985291116250c4df8091161e10442068b6902121774123826f125205340ba8171035211bc306865d0cb6113206bc1d90082104c0a0803f0afe15ec15682c701ae21f44b289ad0bba2c3c48e840b0c12229a128c91d12ca15fc2b9894f03ca094206bc57b008215fc16381d901ae112c25886090b6300fc55581d3110d12c61ac821d082605042bf828f00de12c408485dd03da07240058044896300fc5558887173e01ac2ef867b0cb230a2225c21d055a104c0a0803f111626fc08485dd161e112c05488b4889724a4205c07f03ae2c5210ec03f10de024408485dd043a0dde005802b17b6072210ec03f008a21ba06bc57b008215fc163816100820764155837706b2035c04581d90082086403c84db007e21ac1af840a81af010415581d90826050410e85eb113a01fc06b806a86ef00fc2bf85751116256c4df85dd08220794494831b839e1d22155c03f10de2514317840a851f15fc5a681c684c30d8428941d984c215fc02081d90422071c0e5817d03da022c0b984130ae601d428184af16b6053401f886910be06ac052824d182109862bf804103b208440e381cb02fa07b40458b8483b305042b981d900e601d428184af04c224dc4a7814d09622392130c1d900da05340a8821d16b60aaa10ec041043a17ac155862f06ed08762bf81e90a6614a4137803f0aea21ac4a2892b12b22364208824d081a1cf42ee889683b301042098141007e076443e8937129e05e410e802b157225f210ec94f12ca15fc2be85750ae607a445381d100fe1d240e087530c1e1a6c2ed806b089626b455189a706920dc43a241d9808215d42b98261154618b431785eb0c8a00ac2f7802b0c5e15d42b98aa3082605042bf84111282076434d85db0c0e18a418d806b051e08744c48b190bba0a340f28752851f02642ba8573154605041478bab0b6119162ba8573154600fc5558b988bd7010420981410afe15d40f486450bd6074403f874908220c6c4a0806b02f22fc2322c03f0aea2aac5c188568c5f02642ba8573154600fc2bf886f12de104420681090bba0794489874903aa2c8c44f462d8aea15cc5518959082217cc206460980562ae22f9c03f168621aa207c5df00d509860208261081e17cc0158ab9126117ce496892b127615fc2be81e90692226c19781d10e89103e02082610aea15cc205836d08da17cc20745f986a22e5a2f9c02b012205a4023440f8aea111c209857f0afa07a41a4840f0be6259c45581d10e920c643a245f386a217cc44f8087043e2e0444845f386a20244040832f043e1d140e881d511ba244c07b85f1805e011a207c413128a22744a9807f06a2103a205c41302820ddc2f889b306a2102a2f8c377005610442f7cab90819102e4b7808700d6176c34d81d98bf2)))) (q (q (ReplayFast.packedGroup 6 0x90a5b5c5650b761a2a5b4c48d09ca12825b1c48b093d2d7e0ff845296b7187c1224b55888223e25a4c53f0b192d0e2a28592968304fc5a04b3d8d1a2cee30f824095bf16bc56f4b39851a29a2597c0bd07612cae21683aa9653289c1204b258b5626ba591c28702e12c6e1468aed055e1ac631b86b0963310e42c648a58b12229258bc1f316412c5629a853903192c3e0ba820103552c36018804a960f0dac1854b058b4221f2581c07500e203ec0b84ad78142045a555c55b0b39254e0f889528cb304fc32c4873828e2eea25cc1f9035d11860a280d8864310dc190846081130224024425f88b619ec43985a30ae60fc44818aab09122f0412f838f0a820eec25c8aa88b3713e42ab859a959f13bc19a4ac9871e2b1e2b0853a8be713ac2f94abf891a127a501c5170a32280a4dec55b052e26f255cc397122e107a2f9c2e3093d0ce62f9862d06711056213844908292ade144805f03d12ace14682b08b83155c2e049f383ae27ca555c38f08b615641ec45218a422a8e31d83aa952f11141a44a278c26188a50cc2370485240e21d8902940b12342504a03875a193e12186250c9d27e60b3827e937f006402149bd8b4a167a25cc4b90a75229645281ea936f17cc309849e935b18944d649b3872e108a4d7c5530ae1241e48383aa935b1a5c2b349ab841a060c0db49a7840e2c0a4ccc03700c1265e38f82e30e2526562c0857b031706240c5853a932307c45dd490b8512242a4c7c097058208ca4c6c325065210dc469498986ae18e24bec47308a10cce196833313f125ce04b896f829e01e24b5c09702a201e22f8c0910be1165e2cb868a92cf2a442b342d787320f5416b853a8947123425143f787ee0a024b2cbc515090fde2a9814f07ed25864f480ed13a50fde0b883f70b52257e13c857092b7026404589e684970064125495383a2254a4acc0a101d224da4abc0390199254e0288bd50381253e26381bc92972e1c02945798c7a15e24a4c08506a22cfa352c0270d4925161078078928704d444f4941813e02944ea493f85720a8249dc06f0541197632e85c6926f04fc59d4933892e157c29d491786c6245a496c155041e0a82495c3f105f524a624584a0923b10ec2c6491988760eea489c53d1225245e169830a8607017c0f642f985f2003418149138b4e1632485c08f00c1242601b833f05a20bea483c63b0af1241621a83910779146e3248667093e146c1d54903871e0fc41de490187220f0247fc56104d10efe1c783be91fb08dc146825291f30e3c1de48f785e212b247ac5ad0b19194e32988f38d1e159a478c66108e923be1c78443077523962a2856491c7083c15348e18d1a159246ec0cb0781236624a8493002923561ef83ab05ba0d341b7847a91a70e5c2104605844e1812468c59b0a0213fc0b146358a0201e20b6c6350561058e0b6816300f123365e285649193123427048c386b218e245fc009033522d621b842291630c9c19482d1155d22ae458813f115522c64588a03028e289a458c1450282052450248ab8286050450c48a796ba173a452c53f034111862308397083d228e1cb843308aa107a242c131025e121244fc1330b1904560ff8141022922762ad859a91370b5c44bc2d50a75224e0fd8b48912310f41a3488b8bf21142443c35f061522161c783ba91030424026487d89fe166a43dc1750c362cb40d4487788fa05c2439c5590b46116c2cf486f826621ae287858c856f0adc1504869884e17ba432c1fd16f12186220858c82230504088485b82ba216a42fc28903d5098e131825f0a75216e10b8abe90af0ccc02947a596ba1a0a39ecb35035d1aae1af838685770aec14146a9859e0bea353c01305f91a961d480be8d47034c5f981168d331a6415046a18b320a8a34fc50d0b191a6e09a858c890b12142c64699842e166a348c2b904f11a262ac859a8d0f056459b4683827e02940694681811e0d0c030467f895619f616782fe8bd7010c59785ea8cf7168c2ac845b0b3519ce5ae80d28ce304c42c6466b81fe199601680448cc702641c346318c6215e232fc38b05c20eaa303c6070cbb2e1c028465b8ac209ba136c56104cd0996132852d04d9196605280d88c9b2b241ec464785a62b3a10fc1ff043d191610d895e8c8700fc55546418aea2b1a124c0f9049117de35085f68c7f1a8431f45b58d1216d2301c6890c0517a634485e88c731a6460e46378c7218da312c6390c4918f633286628c77199432646318cca190a317c6810ce118b634086408c531a0431d46138d0219aa2ddc6ab0b75183e35586728c1b18c433f46098c62197a2fec65d0cf90e3633d838c8bf319ec32c45b38d3616ca2bcc6a70af117de34f85788be71a942bc45ef8d4615e2290c6870a4116ee3418520871b191c1c640078b76001a2dcc5b9000d16d62da80068b6716cc00345eb814a2c1a0c3c553030d17062b985c08b3b15cc2ce459b8ae6166a2cfc5730b3d0ef62a083bc884315d421044238aea108a20fc575083d12b629f84ac878715041e143bf8a820efa1ddc54107750f062a083c08ae314f42b84153862e054a2efc03f172517760178aac8bb700fc44345d9807e22122e8c03f110116c601f887c8a1700fc43d44dd807e21ba260c03f10d512ce01f8868896300fc432444f807e217a225c03f10b5104e01f8856881b) (q (ReplayFast.packedGroup 6 0xf6c47c47438eea0e2c5028742995316842ce4b898c262e225b5c5a115552a4604381f7162528162a48b6a908f15945488a049077211c41d4c05846e3012653c1930de120d62168427106932961f988f8848b0fcc638824511f1319e2168c669947031c1fe83bc994313cc3ae4c9f84ea15c2342cc1f0d092ca60c98b29140932761ec836908d919de01980cc8a43123c2904405880a19da575c2e106e60f745758ba299070dcc6414c9b888a244a64cc365064918462178bfc8b6b05dc2da86110381280e3b18bf2905f0f9c501481f888e167a409c76517f918b640f8812866b0e2c18c83dd05c20dcc1d583350c5a192a3b0c4e709d21d8240ac08b00c1196e06f865a9027205421784271025205640a842b105d1d8e27384e90ec51d9627384e90ec930061f286dc80bb111402e8c00992f0fa441d49c387ba1eaa4a9ca2f145a27bc4e1801912a521162168429108932561f487fe992721141c58838900b0f8c3cd46df8852201236ec6df07ba1b72648c4e911991eb62a285490a8e1eb25d5c013001a124c5d54c8f8886031c0b289990275323609d808b02e1322e145859e985730ac1a54c898a7e2e82643c2f1159f0b4419246318c622b3a3b5c4e709d21daa642c373159d320e1f585789903139c2748768983f0e2428f8c1e98ff110c638c38f18e110165df8bfd0d162a242028c52983f307c1e04c7d82fe066a63dc2d1090d2cee5df8a9395261a3428e8b3a98f3146459446538ca615aa63bc3db18eb02ec47c4c7383261bb2638c3f307752bb6576842b084e20a2576c845085e208a3fbc7a310120a3442447f58abe126429d475b8eb61fdc21588048eb7109c21787f489472a442b2424585ba02ec12284a28d6313943ad4471851a05b423882b10d622bb2426c84d085e20b2637c03d00720f0240cc83108562062636c83508562072635c4e709ca205a634c327090e0d741b3832d187d319e3b684270edd31960c9871e8d5b13a43564c6389e2086c289496789ca259c55f4c6184360aca356cc430d5a314a62fc4ed0bed2a8e551866c98bb064c373418183022afa1d6c0bd0759316e1ee82e50755209621484311049316601e82fe98af10fc24446778cee310a62ac5471199314e279854b0b2531361c5890696d708dc5b5481f885210c4216881e908f10a42168846940702f45014c37832630da3adc4e90eb5193e21e8c4c8763193c1d8454f846e153c2dd4245944e0912628c55f04d5313e2b080df07b131361bf8488989730fc62083249893064c623c237048131162728766987f004c0068c3e988301dc0388c409887123c27984de8137026c119476789d2139c3b34c41846630f261fc2db05a22eaa5bdc2fb0959280e5018b7a987b0d741b3851298770b4c1b18324987313942fb48f3871623ca61bc48d09ca30ce0c084a09863085c28944c38922130a617c44106760d741dd839307220ca246ec57311b930b6062801498570ca41bd834c91bb156429d42f388820bcc46e416d851a05b2614c00f0022072c03b832897eb01cc03a8bf4984f05541534c25802200340664c238bb22b0c1554bf98a1e2fe2610c957023e04ea60fc0bb0485301605e82429193139446448d587be23542b545958a9a0a342ca48d5888a1a3434a86490c7a2352479c48f0a8e1a144794bf58396004c19446af980a1aba5bdc5650d1a187c3248bf4967b2cf42b548f38d1a159a33bc54511e619da5adc68d0ad518862fb85ef0d1a18845bd85668ca72d6c3464415871610542a28652983b0e6c29d4c1b8aa22c1260cc0e1182f0e6c05c4c158d3e0d32609c00d0341304611581ec981f00e40f64c0d80e605c2605c60503d9138e27984e2980f1894121416d82da2a12602c68f177d300e0a58078865b08b41964c0185ea0d325fec5f70d1a2efa5fcc4ab03d92fde3f184f30fcd2fd61d6851f04852fce2a288cc978b2f142b54bf184f6260a449c1411125254e03f895292fb0d4c4be429383f60a4a2fdc0a10bf5015601180549593150456448578102215a4b9c20912e524de0528936979307ec0e04351807a2f2218ec35106392ed60858bce82af055c5da44a389ca128a12fc55904bd253e10a894e849f01f41274641807e19025f5c5a517d5166e2d0859a811300ac0444a95841a2a525f5c29715552f760078009034106e60bd81b897af2cb402143f785720fda5eac2c1176512e60bc84b897a7118c469465d803219725e8c17503fe06a25e4c1db095605f40cf4bbd872210825dcc4990029170e2a285c2865b16bc289431d85960cb418e4bb7897e2c1a32ec07d0cba010a44ec2a7113a0a825dac365083a11b25d9c09702e208cc5d8c43f051223d2301c031008d127e275849e832b174c3018194975f2e342004bad88860f025d1c42907160eaa2e1c5c30b2515e62bc847a9297027c4a58ba29757066c2564ba9888a0d2a5d1c5ed01a52e862d0858c973f04cc34f4b9d813e034a5cdc90505f52e362218b8c973310dc1a44b97888623e22fdc021017d17a62f485fa972714d41e04b8d871e0f024e3c1f303f2271a5c5c445078101560eb805497131a4c2b545f5889a18242fa4b83810607cc31c8b3f0b8a00040214b8182f22c82252c4ed0326091451384a496ef07e45bb45978b2e2efa5bfc38f123116c632b84c082a7054c2d84b7b8a32) (ReplayFast.packedGroup 6 0x7343b683c5094e14fc2b08845878e14ea41dc7d5108a241a418c4f31061105e2c88bf7082e20ea50bc56b0d1a19242e18a170f9e2e8c3ec4a17889220ee59587cc8eff20d43bf890710851dfe2b5877f0d1920d641a883a8eff13a42fb476d80260bb40db806f13311ae635c80370226129c25581cd00da018417681f50efe14fc0e68b1f0ed91dfe2bd8af30a2501b6037806d054d1ae601b86b90efe11141768561142e0a0c1e28266942f196c091853913660f2a483c4e9120d283e2b0865b050633823bdc1cd19cd1dde52c8a33039e294235cc401021a270a0d3c56b0d2a18f439786b908ea0dcc38d41138112044c01b81a7011a018419f8153088a14fc437476d878a06343a1c0150d27158460e41a78226069c340c33f19cd17ae1e28ac88a0b22ac2e144b7896e200c64b8a79116912de3a987370ed21d7c3bd878d09e62a041b98776878b08ec66f43ab8a0a28942c641a7822607d43b685130b0a16b40d341f5806e1a020d3c76d022633b425584a70a7e1dfc222834311ee0bb4289857b078a285c0fa803705ba02240918ceb034e0a8c13d83ab1006325c45a8a790e5211cc3a543ab941e1d0a0d3cceb01ce091c62780df075614e41cd8753002a06342f581a7100622d45df86970c6e12dc2c882b0896f2efc349862f0a8a12dc3a741f5824607d250bc28319d228565288a7509b629f2507c8ab14f917ae4558a3914be27445148a1b003a020c2f541f583ea04b444e43ab87960e243a983ab116a22ac35748b58eee0f743b843ab91560eaa0fac15f06d207d21e5c56101be327403a830a878b00dc20083c502460f2a455c4f30e9d0f2e675840101ce0f6c1a180370112043418583c7079e0f4403b8075069e14ec15388ab079622d40c2823b142e1d0c2c8872914ae293c50f8a0f03e2021c5a048b5802a06dc04e823d142e1d0c2c8872914ae298c4e48a4f141e07c44a443cb944624dc50a43c587960f141e6853b0246111c07383db088a22d4086815f03ea01dc1538ca1030a08ec6334ca1802a06dc11e8c67942e1d0c6508a790ddd1dfe0898ce68edb044c29f8505006e33bc030844519e201dc03a82a70efd0eae3a885450b86159434686490e96319c22483ab0ed933c601b8cef00c2111428182170eff010444f47438efe1df4247874299df01bc038850299db044c0e38077154d33ae1cb8cc899d31aec36e4ce781162662089c4ab0225337e11e8014991b0d841c34c01842a06da512caf30081285e5128a4b14d62f7c50b411380be044c48482d10886321c2438365072229fe091842082270a24044853f19be044c53bc8f5132b0a0c15541138226300466f82890112110c29f828310d70aac435489d82a23232089cc0119be00dc02f811300ae14fc60682890886015c02f89950a1a1a7c1c3804100ea0d8444e4995851207944ca8512822b29dc53f8359022926560e58443071e26541e7812d11f1339653c878c99c309ac67082669803337c01b805f0512022429f82fb002604d467181e51802072c47a820f0081338e28781530b19300601b805f05f6004c14481e5039601cc02b81708dbb300436e83eb10711a6e28781530d352c6e53c8b1b0f312036279880c99bf2ba466f4ce1841e05660ac82a68e6f2efc2e186950c7a13545fb842f0e6e11d266fc03700be1aa2661c1230845314e2e184f30f7129e65df85970d160a345448c530f151cde1b984d48e6b13cc3f6472994f21644532433989ce0dcc19c46b9885a10bc40e433589ce0cd2147c0790236054421041138512330c29f82110226072c03a83670026238c020828f05f515a639b87230e6a1ca435c80bd0a8e15a266ec561073608f429d4cd999b2164a147c443051d296e2218395002a03141de480f8c5a296c4074cc18276057c08f4c9799820f8c64b4cd1967a33425a1cb430fcd336e62783990615334e66987d499b3165466bc78719ab11243c24cd385c21f22668c2e110852bd62b08af4992b1e345334a9780be2a5a4e1c0df04c91e864e187a09007325440183dd101d32561f18c949983210c1ee885098db31b44724b398c922bae3ef8ba30fad296e3d18cc0946b1ec4472868d0c922e8c3d94115967204524e7c03b019904564e78a691492288c52d8a35010605d408a478d851a1e32404c7d50fba1f2457587e48f472024224880e8f331e8c3cc87a115d61eaa636cc6d0d1a19243c18ba30f09333e05580ad0a753336038807502e1059602481650095332e0a782a6999310e420f4cc7846e1e1a662c7b30f5e2bac3d84b438f962d0c3eb478f988e1e3a661c50903c933063fd880915d6200a419cb3d10a1208e22488331686208a536c56f14d92d0e1b98b42882b159c346861f188e1e1c3c2878f082a1e0a65fc7b50f661ec420a87bc91eb10fc47a4cbd873a10825a1c2e107ba2a0a357c6af168531b61468afc84570a2402b822b03d120964128c6c863f0c7c55e4cbb86920c7e458831f15891aee1f183ef0d7517ce24685f289c306fc18b84e09973123426f42a984120aa265bc28d055d32d622d859a91a32344214842b10352346419843110450e062d188d086f30e041bc80789967110c1de4cb189d22ff2657c0bb07791d0e3a1877298f331e42504bb98aba14ec24bc497177132b65c484a09677151427681931675211e27288469957))) (q (ReplayFast.packedGroup 6 0x16342ba852f006a23dc634804101120ae4155403580b2041c0448443025a00d20dcc4491011041e02c8107026a06e2286cc9719d232c436e45038d6e1c8225bc8ab0e921124357440b8eca2fca0dcc5af050e022429f858d0a5e0aac2568909064504e658f85b0820f01640b780590b5e0a1c044853f099212dc09c81290b1a0aac083840112ae00440538af6820f15d42948531081a039c138810701f206e422784b317be32741ec815d081512de02c8089026a00d21a3c6490fae1f7c32f87ca85b30e1c196403597d200d42d782870a7e16342ba82ab09820b640cd805f18d20c8e15c804085b3112c156817b096607e416c840d02ce0ae413f840b048e17fa16cc013001e15d408f8b3300ea07ee474804080db0b64191405980da0164221838f025a0f02095c3e910090466407862d0fee0a343d584490f31016602c853f011205a40998a7681bb07ec2ff405980b2037403684c90a7e04641a389170255105610b850282570e5c0954347806a205208cc06d0992016420a8119095904ae21c857508460d1c095869e823314d421c8a7f022b0da418540b98232053405c4059822a01b4264853f00b10e7665f839c80b3016422284df0a1a0cf41bd84b7054606dc2a683db19b614822a6c089029e04cc0b8858d055604342ec45218ca21b7226fc44509bd135e2a688fc896f01045cf4115822a00d406e881488e7325c26b4115822a12dc2228472896f18b43114115826a0454239c06d082a1324290411580da12b409a852f0a7e21bc03684c901ba105425684950d3604d4297853f160e2e7c2898585022a053c35c82a6836f05742368077054d045624381c90a5614dc29a8089025a048c35683db0d7206dc25b8abb0616333432d80f9022a1ca466b8473051a241c37644b7888e054444e8c9d0cb603e425b8ce5120d1ab6091848703920224386830b00ee33340db865b04f6045466b828d0d5a29aa386c62d088e1cdc40446ad94c6136c527469b80da105406e84c9192e135c2228521910e137e48b834689af20d43b58bc50fe1134e0b686f2882b03740368baa8757123c27484de873b1d7c3d186ad10210b562a28bbf1516336206ec06d099214fc144805f05aa037421f85ad11ea14bc2ba84ad090e078c1d584d681bb037424a82d500b6017c1ce833900290e7606e84a900be0b5406e8487092a0a2426480890a7e0e7434d81e4873b1ae40e5433988720e7206ec06d095a078c0cb818f05aa016c02f8289099214fc19c8803192e105406e84d30aea0e5c29d83050ac2111c53c44d3882a03744018487026a0eac269857b09af221c28940dd8dba005406e81230182305a269cbbf0d1a187c62382410e86331c66a8a78882b0f6c04482350482189434b8bbf0dba00541e280dd018209ec087433980da12b40f1819705aa016c02f84c90a7e0ce41858887160e005403b807506d2144c1cd82a70af614ec34983cf04f62d0c1eaca6714f6164453e439d873a04741828c9908450ce603684ad031e0b5402f84c9009e08d461d830b06d233ac19c43058872108408e801485ab0a24044853f05aa23d4155816905050b56290849300da12b4264853f05aa0e6416983050aea0b5c66443058512017c02b81e103c60c1435582d30732325c0c7862d026a0eac289857b0a76150c2b082a304f606e410c807902be1b745fe841509a6135c52942d58a42124c03684ad03c6015c02f8289099214fc09a82d305aa1aac1d585130af614ec38683d519911c36316870f0e1a188c2b083cf054609ec64a470f8c5a15ac3458a890e1e188c39b85430ac20f3c151827b19b21644533470f879e2d0a147c2a303720864147411b82361082386c62d066b21243e58843066a2142290c49300da12b40f1818f099214fc48b85208d0330f41934521851214cc47a82350a72015c02f804f0d021aac28985831986148235bc727066a1c62290c339192e09043128697177e281a19cc62d0a420ce2340c289026a0eaa290c521167a334a311c7b10f6a1ecc19a87ae8a43188c59e884f1072324c2a585208c472cf412086230c520c541b987c8867320cc3e58cd106710cde38784490e1901b6264806c8427157c1e2853a82272a1c346861f0f1d01b608981cd006e022429f806d011a143c0308445067e054c44f41f5992e20d43bf85171922210c1c5884880db044c0e68681022607340fa806d0b5a144c21f853f02660eaa036c11305ba013c036831712120cfc3838ae904261adc396871909de10bc6414213977e1a3431f86f90dfe13bc217833680db044c03682f10ef501b6036827b054612ac08982dd19da1db448382130f1b1e343dd42138ca22834223859119d6084a506ca7918a5241e5278a31039e295a3b6c7f1039a00dc16e890705f611143b687ad0ace1a3464b8b38920f1eb42b3868d05da1dac391872f085a17da3b6c12313651ae603b830a842731b451a406d842600dc08981cd05e2266425382ef00da01042f5441787223322109c6b9082e084c6654417808200dc08981cd0d721db41e284ab094e0b7448380410a7e158429d8389072e105c505c651140f1f5441dc3dd0fc919461f183e90f9d105e0e68a950eee1dfc141825b01ce281c505883b0ad6285c34686490ca2105a505ca5d146e073c52a4417926e105a503ca071416073c5064907806e) (q (ReplayFast.packedGroup 6 0x37402e82ed05de0c146478ccd06150c1617b82ef07b6296c007811f00ea2a9a0b2c531077a05945f182aa85db18b423983050ea1071e29f8c1480bb132429f805d0b5a037401a81c706fe2abc55e82ed188222c447488f508aa04944c641c780ba071c3b585ad01ba312c3f888a30f961fbc3ef842b18a9097612e8750838f037402e85ad1896071c3a888a304bb1f743e4842b04b9071e06e805d0b5a312c0e3839d11460aca1cec505088e105c1b3c7490e8a1d3c2738404838f01742d680dd038e312c45141f589ba16fc20941c7838e0d9c15981f4838f071c1b3c8d10d35071e02e80dd0b5a312c45181c70a8a159434686490e8e2e8c3a4431986fe2aba0fac74705c21d120e3c76117e613bc37c405d899203740e3805d037200d41b381f506321fc21b3c1c700ba1fc417883198ed61f2c5e2842f0fcd0a3e1c983c0838f132402e81b901ba00d40e382f103eb0d2c1a68c3f06ba0e0c615839107820bcc062853f002a125425681f50a22141c205828e838f071c382430595da09763e487dd063211d20e3c1c700ba06e412e8391078202ec06280cb073a0d9c20b8447060a170a1cec1b9038e017412e83910782032c06280bb0a0a111c20b8367987e005424a84ad031e194a0e3c05d05ba071c3a88c8106ce1f943e483730c1e10bc18b85f708f2105a1b3c7e50f921f7418c860e838f01740e3825d082e111c39b430589aa2fdc277842f17e5097612e836685671c0c37e84e90809097639b825d0eca1f6420287e284bb134c22487c0838f037447286970c6e017417b82ef05ba00d429f8317190e121c64c807700e204c42ba8391060a071c0248173092a12ac25b839d07560f140c6853b04ba0cdc15981cf12a50e761ce88ab15f912de34684b70dcd183e3e4837309de10bc31844d389de184225bc63f0f5e1ed42178c84873b0e741e28ac9073911e622388f088eb13a434e860f18861fb202ec05d0e090f561ea8839085e206a1eac42d086220a219bca4d13e628b20d3ca6114e216445394127861e272202ec1b9006a14fc2b5868d0c92049c02e81a70aea1cb41a4869f024a26ca0fac5750d71069e0dc8035034e0d2c16e81f50e85069e0dc8035187e30ac16e8aea80bb049c2b586950c7a13240dc8035034e0cdc22385c30a0a29e45fb83d500ba0d241b78475085a13cc3e9405d888e30fc02e836f08f101762ba853f069a017425386b887ab170c1ea84e917e50f56213842d10610cde19b872d19d50eae2b5868d0cea0a8c506827b0cbe0a342c883ab0f150e761468738866f049c26481b9006a0cdc6044367896e1d2a19bc1a7024e037435781b9006a14fc61f8329185601dc03a8c3d06ce129c153857b0b0a0f5408f80b50d26134a0d3c12701ba13240dc8035034e1cb438c8cea834f13241ce831706920dbc2b586950c7a0cdc2e1880d08ea10b4385413989ba010409c84b0824f049c356870f034d1d8637c84310df51c3e356812709921c3a356c127187e1ab21eac13b15622f8c1ea46ad99321ab23afcbe302751d0e3b98ba30ee91cb626489168e1b1bfc1b986f88dbb14fc288850f0b1a15d4474832705da0d3235bc2670cb60a0a357c6af04362f9c2b546af899203743de86b70d5e00d436e851117311b7606e86b70d5e1b740988597037200d461f80970da215d429f85110a1e0d3402e858d0956049438c870d08422c5400a4719888e314a35bc6b70d5f037409886af0992049c38781a799d6111c0d3470f8e6e111c67546b9878a1ae2386c11d19791b7610281c68d730e5c56346b781ba04c40dc80350bb214441a446af987e0c92098c07702611ab61cb8c3b1991049e31681268373110c21f81b9088a10945038473992e1ab440941b9887e11142218439084a049e264812682cb00c40b2412788e606e434d87370b22049a34dcc810faa334c62687dc8cbf295c4fb81d71461165e0398b44826301c411940dd82de16bc14380350a7e0374221858d0aea165c1168b4f0261165e2d7853f050e110c2c6857502ce05ac02684130b2e13742df8041187a176661f83288b7f2c7c37281d10981165e5a380410af30c5c2ef4503804a215a06ec5af050e00d429f850301ba16342ba8579045a2d3c0f4804117ea30a40b38c208af3059c20081610be2176426e841319d20744260840b82fa07220b0c575168e04c656d804081bb140c1438035088a05ac06e822d032e07a40e5807704220b6206ec50302ce111421c842501ba12ac2d786af08021a6c0988c810fca16fc2bc836f104504c647286950c7a102c27881278b2e204a06ec1670a0617c4093813102c20b0415e8521055a14345f284010cbe091c5108a5114020374533465f961203944e68a21148e28045338a1301d22f7a2d8c3870a25143600788be8a0716bc14380350a7e1534281858d02ce05ac200804d0bb2104c2588ce903ae075426e84c10452071a23dc2d10029102e289836f08f6102a281c167088a10e42128035050e1534286854d0d3615342d8850311ca1a5431e865f08ed1abe64b86dd0d5e204a2cbc5c308921d8c5fe41b98b62165c0dc46af83721ab61ef876117f91a6e3b58bc50669165e2cb865f8892280a2ffc00b00262dea2d8c40b0fc906e60dc87dc8a9b08b40f6410787be1b2202cc83905c220a201ac0590b5e14fc14381070886) (ReplayFast.packedGroup 6 0x134e2c581e8896f07ec16880408953240c21d83f1092b00ec1dd448783ae01fc56c447986fe224223ac2110395065639881930ddd008e01181d7032a01520e2c18b038911ce0c1829088bf12f429d444986ba2b3a20fc317083d108e0048422834700f400a82ef0345108e00882fc882f0d540eb8a90882702540264405805a03321ffc43517a50f561ea851518f10f565498566834700f40d143cb8a8e13cc2c942db8a6a108421182db19310f0e2318cea873b13145534399828e2e721a3c43517790cd6145881e866710bc2fb43058a6e14ac135429382820a4a17ac05f17510bb62728cb885af110c65142d58ae63222159c4e5157d015603f8054854b10cc1ce425f850e19c212ec60b0b96010c00181aa838f10ac2f741bf8876097a0dcc9830b1906de1ff8570833313fc31a419788be2c12095c20b12d5046614d829900f1037602b8c1080bb0384152405982561e8201ac05d0512037401a805908860464178834d03720e0c1768b7305560a241788443038d0466264803501ba01741448059023206e417681970332110c29f81b7072a0f041dd80c7174e0aac2c6850f03d226ac0df814f11c506fe1e882648373110c14180c7021a0f0a0dbc05d006a0a2408c82ed032e037413d80590332110c29f839507820eec06280c7174e005411f82ab09260f3c29d411980ba0a2402c803508860bbc29f84ab17f207b42c68b010aea121c0a9405989920162089cb530081016602e828901ba00d402c8283023211140db819900960aac1448445022506de29f81ed045e0134435411981ba0164141805d051200d429f811904ba06640cb804b055623d42c6850f03d2072c0d3c06f1819059609d81278296047a08cc0dd00b20a0c02e8289006a160c21c843f0232065c20981db024e100428485211429049e666832682330a242394059806a037402e805902ca065c22282890a7e04640f481cb00de2dcc0938ba9069a1a7c2ba82ab17c630a4660412780ba00d406e80590956059208cc03501ba017402c82b302c9044e25581c680b300d402e8289023205a409381ed03d205f408981cd01ba072c037807300ee083c10884ab16e601643f880e715721f541e4883b0e6a06e202cc3d513560cd423680591386283c3af823d023d01661518058823300d402e8289024e07b40f4817d0b0610fc209405984f604640d3872714d2112402c412780ba0a2401a81b7024e06fc17641278226037423a805d134e17740cb8199036e089c2128439087e202422382d505ae049c66589c285af0e6413d8ac3189d0b5621f8439084a0b5409383c515e9049e2848335101e0a8c08c812714d50b5621f843904f60b541cd801485ab2b0c1e541b78956017401a8289094e17fc5ec4165888a0a2429f81ed05da08bc17a804917b2003c287858d0aea0aac5f18cc08227044c222805d051200d429f81b7032e059416a81e9039601bc5b982d7069a1a7c3288c2285af044c25581b685ab044c0db82b3888a06fe02e80350565059622283f902c906de222805d0512037401a853f03d607b417689ab045e089c17a804917b20624435827b080a1d7a089c05d006a0a240db825d032e06640c780dd0a7e12ac1598169051207a40e58211041e01dc039806f135606fc20983870af60b544e18305072e044c4d98cc9023a08fc16b80148227194419981130fcd0cce18b856b0d1a19d459e82370a3a138c3c543058f5a19442b5868b15121a34193862d08da0d1c0d386230e6e336439485910666135216ac65104f6105c32d42b3851214fc2ee850f19c6163436e82ab06ca2f0a12ec2ed03da14fc253850f0bfe2f6c2c641b993a219744fd41b78372037421f8439084a160c02e8289006a11d40cc819704ba0c1420985dd134e12ac16a8af5138614e411e81b7189e00541ed82b285ab037415182d5024f13c410d85111636111c3948591024e069a23ac05d051200d4239cbd906cf12542ff41b9887e194406e803500ba0a240dc82ed06ce09ec159c493031e15f429f82b3082f08d459e441383d2072c0378077042216c21b3c0dd006a017414481b905da09ec2548366880b309c32d436785120bb40cb81990afa14fc66e8014860b1ed43d9844919890bb60f581ed095a089c24a81ca8567158444b41b9887e10e421281b904bb325c1a38b5a8373017414480350372004c2558bd8837306e402e8289006a0bec0cc81ed04362f9c5df41b981ba10fc21c84250c450176264805c82cb16b447a837f0aea32ec244405d85da16b402e83db0372037401a830502ca1fc429f82ed0372101412e816585da16b402e83db0372037401a830501ba0174159853f05da06e41ed8165025e23e2159c0dd05660bb42d68c4b114605a42b442b385da16b402e83db0372037401a82b3060b0dfc55e8489188211542ec42b385da01741ed81b901ba14fc1828165056604bc48242b385660d9a0b2c8f502ca14c448c43058a7e0bb40dc840505da01741598304880b15d447a83ab824a0e7622a88d2860b05a435d42ed85da01741ed81b9006a0c14178834b185e0d32182c2ed0372017450383db0ca20bc444242ed80ba0bb43f883e90fcd0bb638282ed00ba0f6c0dc86510722241448b812108450bb602e83db03720c1444282ec860b017418282ed0b0a0bbc06e830b02622aa45db8512860b))))) (q (q (q (ReplayFast.packedGroup 6 0x26ac123829313b506be0488376810f27b41aa8087095e07bc03b822713a6051400289d9041a276c4c885fd09ee136c2c889e513d62b6c1e485c6800b05141268b790c3a2d8400281ae844f0c1c113417982f22c5a2e3c3d708aa274c20e89d5027e2504482840313d2133429080e70d4513fe0d78b350cb113d64f6835b06b227ac4f283c913d20f2461d8adb16aa115423184cd09ea325a239c4db13c9119628889dc88a714444f3444d83de07c40f981f713b6276423989ec8893053c5d944058582277a1bbc04d0212277a1b8c25713bd0c0619d84488597107456d41c383e62c84589817302f207340e189da8543274c1eb89ea84d7274c4b0845284a304f41bb80f9015e27540a089e1057224ec1fb422784060d5418583d707a212bc4f589e90b22052427b897d0bf219e20f5c5a100f206641308b0483b31edc146878883a70f3c422415f8f1a1fc208dc46501fd044607181018ac20f6207fc4390235018e2d084fe808b08b403180450cb619740318871008b14f4116804502120a0a022c045176a260a022c65f008a150407f840481a3197c4c140c18a7e074a05cc02f1305019e490802f1175018e05c853d045a0a0c07c810101ce030403188b7024624dc45c4063817214f4116828301f2043413d824701ce03040ef8067003a00bc4aa88eb02ee027c03180d10bda16cc164853f0a82016c02f8301133e0b2c61d89a8817303040ef822f044e08b409681110ce202e446f812312b223ea05cc94704a205341a78ccd06fa048c2f7897f11f60a9c04280a101710446060812d03be019c1178227045a07344a38177118a048c0af88fb005e02844c180fb03d625d45e481d9022107ae4a385230a4e0a84153826b0da20664582898b06ca136c4bd41e386b618e2060c0670a7e14f40e685110a12134425780c1115226d40f184c51271078e03e801d0c0e2c3a060c53d0a7e13442848067008a15041168085061e0c4c06081e30c36039c141860b1306273c33883d101d2237a0f1c313061e14fc2a081cd0b8a171c32a8b87049e0cac1b98371065e0be44cd899f06c62b741e486050806268409e844c818312bc34988b301ce131444c861b165a2c3a033c1e303d6019c1b7830f0a120302305c53d0c15019e0f181eb03b6188c0f581db03c6161c288850912a20d3403389b48d2714f414188a08c170a0c4bc41eb83c6225403e858903d6161c29f853d0a8208bc10d81cd09a214442848631124e0c3c1aa891b05f213141958349121a093c1b182010b9e235c09e863883c7078c305830f0b62246a305c1e3043618c2060c58703b6182c1a6894d134630ec26d899a80cf30ec26d89a4808b14f41168067008a030414140458d2618140338045045e08b40088009018214fc2a0817106fa25fc18782ff12f11a4e022853f17ba245400e8067014e237c00785230a4e089c0e6807512e604b41348975114206d403e8051125e174c1268b6117a102e6449897480cf019c29385250171019e302853d0a7e0c242684063848e019c031814510f6264c12b893c8d1314f45f846718a7a0a0c462465f805e2312022c009155a08b411780448cbb043408080db910600bc42c40458012011432e853f0a7a134406d85230a4e1314137830912e5197629e827b10e10116022865a8c4714fc2c4854103d6188c62c465b8a7a0a0c438462380260034452460f890610022d8c0370b61182e2c3853f0a820be401e834905a20bfa2ffc73f03261e9a2eecc5d0e2108fe0098011047d146622082f1172623da251c2b312ce19bc28c8c068637128c159427188c61a220d6cbe1049d043e15c86a0805f188c2ff853d0cb615041ed85930a4614941ec8369005e14fc2c484d1098a043c1388313035a24e449a8099070e144433e8343007a07b4486863d07ba17720d6c62302ce17fc311853d0cb60f6c2c985230a4a0f641b4802f021e09c4189853f09a212fc25780e704f6091c30781ad0c162d5c56885c50636197404f80d48cbb239c28888da8c1f08043078511136918c648f8511122109c62a0865b0a7a14fc26884bf098a12bc311810901ce2174433888910f2027c10082710cfa09ec01e824710c603540ba873c821f0ea40874271821214f42a08271057201641268874821f14f42a0863107d21c82017c3db017616240878091011200bc0248915006225e41d48c0b0bb917fe31180f901ee21c400d80e710e214fc29e831109a217fc4bc465b82d2188a329c5490c7f26b4623463d98e61caa28ec51d048117762ee85410dd5177629f854118c900be29f802f034205f40ce8589011217740f44623979e188a318c5410e39188e311863107ce0fb4077853d0a8221c4141863582de1f3a318c0bd0a8214f43ea46238c4614f4367462387c61504364456d89da15b2308c31106262672307c20103e625c20d5c1f3035517fe25785b1097e131401b803d131624bc4508915161e01f45eb418189ca06022f7c1990cf517862348b048bb3164c2f045cb8a7a150429f88b50326170e41e83dd109516fe1f183e9106d16c629f85410cf9164e291852502a205341ec45718a820a24573456d83260f522b4ca6d1505146e28d88e08a63002c3534495892a23e2282c44105e20eea095c36d025513fe2ac846b0b3d138e2bf81e502710aee2b682ba89ab15042ba84350b19) (q (ReplayFast.packedGroup 6 0x5c4e9896113c201ec032815b043e00144ea84af023e10e41e48ab8802f0f444f481af1382000c189895a8007005c00189e7035e270404389d3028e1572043c00313ce06bc4e083d10971005e00189e7035e27040ed82cf002e276c00189e7015e056c058830b128a01e44f08211010d02c605785c7016627640f9836313ca0da44f589890c2e0894156801713b6056c05889e101a6163c47140d3815e02cc4ec81f30b8e034c2f186090006279c58981cd06d227ac03b801713b6223c446897d13d20f1c1e781c4816302bc05989d903e6171c069836313ca178c304836913d6262430b800313ce0dac4f68225055a16444be845113be27a4237810d1999005e00189e701a602bc05989d903e606bc4e085c7170212bc18789e3059e245c58384208007141c00b89e513da0d7c0ad800302f225140e1400386be034c05780b313b207cc2e3815b01622e0400181bc816302bc05989d903e6171c00b89e5035e270406989ed1186185c0ad84af155202c44f189e9003e0364588400381a602bc05989d903e606bc4e085c700ca056c59089250006091c1268b110306274a0bcc9e1028a05241504017922e12bc059815b16e202bc10d817904322784169835f01a627640f985c700ca223c4468ad5000a274c1e9818b002a005c0bc89e101a602bc2e380b313b207cc00289d307ae27ac0a483d305a60d7c0d789c1111e22345668b1100ca056c07380e504aa277a0bcc35f01a606bc4e080af016627642e3815b128a276c48b84af060205e44f1831113d20f441e489d3028e27aa069c1bb03ba27b41ac80d283bb13d40ddc1e713d602bc05989d903e6171c0d789c10376077405a885b13c1079e05780b313b207cc2e381af138206ec0ee80b513c2056c1a9835b06ae279c4f689e5042e2dc20eec15b06ee27b41e489eb06a60d5c4f389e516e213f448b41bb87ae17e44f540b3816608344ed821513da131448b847281b3039c0fb8b1d172902ce26280d902b62e12057c9dd015e276410384c5016502be23289e70bfa27740dd815b13be02bc46b81dd069e0da41b589d713d627b40ba8b0f04022c9c0f38b20815f277c23289e70bfa27740dd815b13b607e45bb8b61164e02bc03c834f06d22eec4f581e784a221cc4e940af8bfa082c10489ed13c202bc27b41dd88ca279c4ee81af13820d440edc30f13c506ee22984050a1227b40dd89d9095e245c4f28359040206bc4e0815b111e22342fe81e7040a235c119836903b6077428789eb13ae163400e831313d2089c58880e71765089e0a389d308fe2c0a0f3c50913da12bc48b89e50387136c4ed41bb895e081c059418381ce0392059c0b306d603660c18b6481ab0da422f40d3922e279205ac9d3028a09aa058c3111552278a04ec2cf176d019605889d30022223c4468065028e04fc4f589d506d202d405b8acc80cb02c44e980d5013a27644ef824d13c2019406c84af048e079c0ad80d303760adc4ee41bb8b8e019406c84af0162274c06a824d03862782069c209041e27744ed85c71701027626280d880cb089c06a82470162274c007815b00ca25841bb89df13da253c4ec824d13c2085c49f406580ca01a406c84af0162274c0f3809d0376034a0dec9e1128a276a06cc0110616035412380b113a6079c04e800f00ee01c41a7836906be06f44f589e713b2051c2fe824d13c2277c59f80e707ed035605889d303ce027406a834f06d20d7c4f589e7028e17f430e40d5801211844f380d5154a270206ac43713ba11844f3801107360c2c05889d3013a056c447888d01aa0f244f5814701b22b4412e80e713be256c2418b95070e0afc1618a9884bb171c25780b113a6079c447888d04ba276414884c7016a27b44ea835b1681035621b89dd0b8e004418584af07362b5405881e707b2258406a81bb95a209740dd4461835e2704230855d93d613661e484b9862627a2230c5fd0162274c0f3809d028e0d4c30e445f861e0e744f140d58162274c04e83c912c2035221bc0b113a6027400880b3040e082410289d913c2276c18584af08c22cd425c40b382b61362058c0b300ee02c2059c437016302cc0588011111e2234566443796de276c1b1836b0843279426d89ec864b0ca4192843708410a462ae845e83cf181c0f7800f036a181c14889ed0406079a148c60703de003c148460793b207e44ed81ef16dd09460a4825104b227820c1c18300260c2c4f689db06c611ca27bc35504062de2057c9e1029227ac04b89e1028a274c0a089d5015e056c07c82c102e2115408f41bb898a27620adc22709ee279c2fe81bb13b201d4189830f13d2278c55383c9095e12fc1e889eb13da274c2fc815b040200145a089e102aa27520ffc1ff000917f6042822689ef089c27b814f13c117e61ad835713da27941698bb689ef13dc2fc815b0a0e27b22fcc1bb13b204f45af808308c917be0c581ca8b8f020c11343718106186a113c1af138106ee0d781ba83cf0dc44f041bb83ce27b40dd89c083cf089c0bd81830a12276c4eb89dd03ce195a27bc14d13a5089e039829082b7056c0a6814b029e274c4ea89e103762764113821e82b70d6c1bb89eb02b625821bbc35b05270f244f541bb8376089e041808508a627720ddc14f13c2080c0a889eb0b220d6c0a589d5027a01cc20785e317f6183427b84af0376) (ReplayFast.packedGroup 6 0x70660286e083231394542868b0a9208dc2d188cc82ab15242b2868d0c3e301436a40a38a92159434b86370d1a187c0aa8549143202ec48180a319221d32051c5970562028c0ec415588861142051c5a102a9001e014848d1432064450282cd0146001c2dc8615071a102417688c903fa070222bc46b08ad0c6e272831a8bc71e742b6873a8637211c246831b0bc3063c2ecc2dd089110fe21781ae85230f7c21f416581320a42007c011001d00761c9801c805b00242bf857d0aea00ac0168164890f10b446a408783e6121a03fc07f010d036621680d882f7086c0bd45c781321762270c5c71169112622484e105e911462b5868d0c3e199c24684510565171e1f183e90edd16ee3168bc48b6f0b9417186d68b4712344b383a10b75167e3ce842d0f4d165e3f084270fb50dde2d183768b2b05ac0bc458f8fa210c43e2458b901610b440044638236051623181448abb1ea41ef879e8aab15543ca84310f351556217842d0f2509361ad824c8a9b13a4272874085ab0b5401a453989d21d7228ec42f12c9146e04781e888bb150422e45178fc210bc3e2450587de0f8c36d429d853a14045b544f59876228a20fcc43088e107a277c1f5008111b60ae846c80bb158402e44ed87ea01a226cc563006913561c1837b00f110ce1c48cae866713ac19943978866163208dc3970235131e21684310e29084614282108973150429d857d077907d60a981f48953110c29a823f07791286214842d0fb1127e0228596892b2e9c15544898886125223fc2a107e20bf45bf447b885a20ba23bc42f085a205a14ac29500f111ce2ca8c63196d11a602d82fc88cb0b740e4c3f116fd062e0c581c888c308c4572445f8ae616842b8445d871e2ee222bc46900f10efe16e83be88a7311c226c18f0899114616e8c1f14091136630820088930a245ff4179856e05e2086c28b02190f0e61d83c28703156c1c041f988ae07e221fc43105ce087c28a85171546127a21bc287193510d62d08573153a148c0228201156e072e0be81cb08ea083c2ce4421969607a20f3c2eb03cd106e15e8448880b16bc1e343ff8b5e15c21fec4351201087e275821e87f70ee44e7432f841e0ca210ac5550429018e14f806282f305e408c810c849f0cbc12741cf839e27ba1e9c28903d901b620d836500d905460a88488878f150443043ab822a2aea1cdc39707b10326064882b09de1de2064c4ed09d61da2058c58b0161030e2ac82cf01920c2a02ac0550c322df2032c38f00ca0fd406182cf07750cd6330863305620cd423b43778ab2116c2cf814f0289044622e8110854f0a9c1048c3086d700f433f40d788220d5c06b435180fa26fa19cc33912050d3e3df83df0f850d2622a822682ab118c1ff85590b3e05540a241d983b21faa19cc12105490ca629685270a6614e42f740c988d221f2061c0c301920052181c42d18b50a460a88876801f003c14840dd850e0372180c43f0755043e2d7810e820b041433241f5969e07d215fc0eb07310ade2ac85e085430e3c25442938b4e257a148c00906710a3e2748b2884fb08ec3fa4275859e0a3a135c35f03b909a62fa8b9c84bb2b5c2f485fa84ab00e45774251806e0b4419f82fc849b05242c885b6847f032c0628496844f16b4327421f885e0b9c1ef851a84332fbc0f6421787e606ea10ac3fd193d04ae2d2812a842308b45f7854c841b0a1c2d784d484170a24489420185120c0a0c6c1b1031907e62ac838083e316b462b40b58a8202d20f3c4410775060e1dc818283bb120c33141db812e05c20e2c23f1135070e2ba8b18837b15545788273137a2fac14b84cd079a09a4132823b180102ce24580b2825704ac2cf41bb871e23e41dd803b036b0b3c17e41af8a922f1a0d4c4ed0326199c30f851d0941066613a83fb135d05e608c8063033104ae2d282c7025616720adc15b02f21c5a0c1c03b184a0bfa0bdc04f03a20cda0bcc2e1132d056e1728996828b1a642cf411f80722f2a087c28509a904362ac8ca881b30f7c46640d582ba1702069c5ad151d02d62d6891c81670b9c24f40b1869a0d241688328815f28444ff80e91395021e0f881d1162501a61c7850480cb0fd447c401d85d62eb200bc21712dd001656f8232800700dc23d40018002000c04b844d13b9000600b800300f606bc4e08001003a256c1a98355000a27ac4f689d9079202d44ef810f13c100760008247003a2764058835313d601a400b89d3000601ec0d789c116620f244b0401d8006256c002c1af13820d4c06a89ea800301944ec80050002039c4ef82570d210006000806513b2000c4ad801713a6051c4f581af01aa2702000c06513b2005c4e9800300f606bc4e08b11000200745b389d7048e02ba032c06513ae05d40d789c1000601ec038895b012e0c3c4ee89e301662a9c2578b1680cb021c0328b27035e2704001801713a6258403d8873052501960018017035e2704043895b061e278c01e8065000a277c15c896101ce06a4123827c80cb06bc4e0830f13c601940b982cf0029021e04380b38006005c4e9895b028e27ac0d784d91381021e04389dd002e274c0d78b83138102be0bd800300de06d2002c00513b206bc4e080b1015e076a058c95b000502be00180710739021e04b8002800b005c4e989e1028a000c03d81af13822d7c0d789c10006))) (q (ReplayFast.packedGroup 6 0xb1e14389f9058d0bde14381c282ab132426c853f02aa12b424985370a6a15cc15b8acc82ab055426c405d871e0bbc02e806985ee0bbc034418d8476063214bc307002904ae14b855b02550d463108c771789024e04981ec835b06b41a842258b5a08921b3c545177e2f1c346876718be13ac3744269828e09a218fc62b063d0d3e2b98ba0820f0fb4083421f8df61bfc10f86f886430f9c365431f86f22af207fc46701fd0c6e22d83f919b50bb640c842908622082158c5bf0b85094e129883d05c20b94415425385c60b9440d42258aea0e5a08dc57d0aea010425b811a835f045418581af07b1074e25d81d283b31aec3b883e50d7906be03a8b3682db110c22282f881db291c0768a08828b00ec17f404383e6020c11285c90085046e1a6832681b301dc5c840af88b60e02034c8d90bd501661bf831f044d012e49984970425001e025816900b201a406c8007015e1e0c2168786815f001c02582f1018e0ff43c284270f0d01660348577000e012c02c8ae90b3e178c1c683d480b301a406c80070096158c0578ae900b102be574856b0d1a19d433385770b3e123465685e1056501a61b380070ac601a408d800704a501a6144806901b2158c057406986ce001c2b1805906ce0364003856b0d1a1a5c30f85f70c6e13942a687910f4e1e74034851f089a090206cc007009605b406c800706ce06bc0a284e7000e2f1c2a384c90ab906be0038bc509ce1e0206cc007009603640b6cae90aa905163c983df0f29036600380d90ac60d9c08dc0591789036627284e70f2d001e0b6804b028a001c2a4856302d202bc08d8585006a0ac426480d909422f1c274874a81b3152406c84e9046e1d3c4798748823705b40258145000e13b40b485490f9e158c0578585006a0ac408d8bc709d21d1a08dc4270f99001e0b6800701d71394274874c800f012c0b48549035e046c06c87e10a9203ac003411b809605a4574811b0f9e11c421387d70b420ac43e6416d828a046c2a485670d2e18dc346861f08a5046e025814502da13b408d856302d202bc01a88030b0a132415882370a920bb40ec84e90a7223cc3ac42ed8eae1ffc3fe84e9084e06ba158c55908c505b608d86b10a92012c57481690ace08dc5e3868b0b16168c3d8411b8ac6046c0e0814482370514025854915d205a408d85670d1a05b4405880710020e2c034416d8cea158c401831a8237152408d83210c0a08040c7863e828b05140b4804a828b05140258ae902da1f3c158834e82db0d3c273843e828b012c57482ed0ac605b41bb8389035e16ec212811b05aa00d42c2855902890e26274874486ef139c15881af085e1f3a0b6cc4506ee05b2176c04b05da0a24542868b0a92158c16a84250872233427384c915d21efc3e387c1091e0e2c2a742ed80962ba40b682ed06ef0ac42a480d9000e209a0b6cc6b035e001c0b6436795d2012a075c4e501d6259a176c4e509ce1f120fec2ed119207f42da42cd8a5a11d4197859c8563139c21881ae81d70e9c5e3406980be121a025c2b101d6012c03483e30d8101a607582b100960f6c16680690d7e139c1ed80690d7e0e3c22188f9077602ec177862107d210ac36284090d850b3607582b100960f6c363838f088623e41dd80bb05ba128a075c6b3059a0d9c02583e707da1f3c2a485670d16189c346861f01d50d9e02583e70e160b3602584430a92159c346861f07b60b32075c3e7143203ac26b83770fad0b3663a8a1885630fbc02542af854625da025c04b0de5094e274873883830a24057c44505a9012e2b1804b015e064601a818b856e19ec2808162821b0a2416a40af859a07040c8804b0ac602bc01a85630502100402584c90a92159434b86370d161a3430f8703091e153c50c8155071215cc29f84ad14de14ac1d2810d03161ddc37541558b42030a057c04b0562012c22184c9015e15242b2868d0c3e1a2c381848f0a9e10cc50c40af8096158c22182d50b0a00d426482b7015d043610d8509021a0aba057c5630ab215242b2868b0c4e1a3430f82810e06123c11b8a1902aa02ec5868253015e1aca129c0cf079a322c12940af8cc61c3405741c18a921594346861f0382063c62341c18a921594346861f03821c2c60286b4838306440258563006a0704158c51911ee032c06288d883830ac45e283c30eb50646025856303220704166c18f0ca50706144853f006a15cc2d0843506ce250c5ec41918512110c16a40a3860e1342025c0a3000e012c2a485650d2e18dc3458a890d1a187c2b18c4703220b342d6844906fe11cc22881c1107d114665a84d088931524622858f11990b3631e86cd08f61f420c8c4530b1e25942738c6b180a1b620b6c477106d028e003804b0a92159434b86370d1a187c50c80bb1206028c22f845302da25942738ab3105905b60b6884c800f15242b2868d0cce2da4159867509ca187c4668c490322001a0aac61f046e1a12025c5490aca1a3433384510ac60a0422481551002012c3fc84e70599012e1c7828900be0bcc02582ab0ae2143c10c42cd8ac60a0422485490aca1a34333845105120b3428e880a889315242b2868d0cce114433a84e5091a2da4159818f05ba11242f9870888a31c4462e8b688813046c4518455166e19321c6c42d0bfd0b3605a83f113090ac627484e70ea9076646680d90dbd) (q (ReplayFast.packedGroup 6 0xb444958a46804b292c0fb8a3c8047009403e8022804b00140388025148e04144e2830f09062912012c071004a282418880f31389009601280510baa014c19583311876290a028c00901d10126453868280472b4c4e2400580a2008c0818049000a29040458a45099a30944434049804601445584023948e001452080ef06222712002c00500a200ec33e84a7015a02ac01d867d125e24c466788dd0aa600d2002c051007619f416782fb00e200540668103009211140d7836b148e05cc24e8023148e01c44978931000a01dc55384cb1415008e4e28a2b065628f401189f106860c4c522405180a2291407280ed148d03be038866a81db01c418683131482271401d804881d32b443418121143903960288a4507722904045c071061e04144e2405180e20144355407f945600244e28511147a01d60eb81ac80a30144498812f078d0146220858500e90026038893101ce002452281c1138a014452380ed01de05344fe8bc100fe05c45918af10a420d7c202866280ff24c40048a4500a207044e28a4701de27f4097892f0901014603f89f10382271400c807d0012291407385070a22292c51e81f7011601442e785d70b7a088c1568b9502ca04f40f18a48811707340e881d71476102c515407f826604d40048a4500eb24bc498869e8013002407380a9001201d409689fc80eb022c4e2400981ce24bc49881d314820024504807f00ea03944e280ed01d227f41dc82cf028a2b541858491199e0fea072c1d31482039c038860280ff00240e98a4101ce01c403f80ed0c06271203fc1d3148201fc0048a0901ce24bc4988b0d138a03a44fe80e5090a076a072c07f058a0024504892f01ce074c5208b0d138a03a44fe893104bd00260a680e700e206c40728b37001227f41e88a4701de011c4e241b183a629040d889fd01ce01c430189c501de01ea0d8c07f03a62904073892f059e00ec12681b080ff01c407381d31482180c4e2807f03eb0c4c523407f80fe01c407381d31482180c4e280e913fa048450e813f077227c451e809d06d6292c20b8a2a83a7039c038830f009a27120e0c0e70121025e05489f0812301c4026408b81d203bc03d8a0880ff0f44504407b87a2291a038c099148a01c4523831303e901c604c807100f612fc04881c080f701c44978931079208345208aa7095e074c1e88a0900f6025c51e407b80f6022c4f8407b813229145258a49028e0d5403d8203147e0cbc03f8a3a841b0264522830f03eb02444e241c1938a29141878aa7148106e637f842d0df501e614e8078836f10942bb841f079506d607481ac83630f1413641af899e07020d5cbf515f1067e048888082370034009811b171e01040a9898109c6067c0e5411b8ae602240248071012a2c2c08d419f8afe15f426782d4831b05744a2417d8b5206da0acc443042d04e61c783f30aa631fc65982ef035d047621680bd07c20cd430f86490486147c1d64107899e00d2043c175010e06aa00ec1430abe0072063c03d006e2f6200ec11d05ba00740638106823b00745c640c7888632aa00ec0c7093a007406581b4818f23bc0658143018e04742b1849d003a0ecc09c8283092a03142a0827d052d04e606580dd033a072c0d0817d065a08ac23f86aa823b15040a180cb018a0ecc00e849d0ac613f427d811d018e0a0c27c84fb09fa0c1c1d980c50196150411f83c5002a084c0d881fb02b2314208ec0dd033a06e40e5821103f6015c14a401d8a8200742ba8391041a0bcc003811d060e084a08ec01d041a001c1c882f3092e08fc08e8284803b007429a84a9047e2e2c16e83db020f2e24159401d893a0e3c00e8107060e0bcc2a082130285041e1798383009214442bc804103ea017c0ce8138803b0e3c179849d02860634083801d15b62a5c55a819f02a604e200ec38f05e612740a1818d020e0f6c2a0853b042608d400e80bb0ad61a3430f8242831b150413e8adb00822a5c58f819d0319052e0a5813a850f269c0f4414b8296076a142c23d1831095626a834c82570a14095421f87ca2cba100c29f09a907ae17282e30fe5059e1448bef0401050e00b8006820f050c52d4017820e005c143816702d616bc1e3820d15360bcc0f5804705560ae41608041187a12da0f5c445171604b456d834a8373072c12a410782de059c08385af002e059c0b78445050e158c13f8401130a06e20e5c0131825041e08383210f9d000e29884230005005e2b1849d0b5e005c06e82cd045a0b1c14c829b043e08b42d781eb039608aa00bc5af0ac61274166822d058e05ac0b780d9002e0b62166c19d01b907f618b81fc852313ac1738bc70a2a26da0c4c189059909365a38290831b12640c641e78b5e11820a1c39303cd035e0a180d68407080c12642918412106a10fc55709a103762ca80dc82ab08dc37940dd82aa03740b7821f05221c6c273872f085e18845e2818101760f6c1df4291888620b442684e706a1087e0b780dd06ee1f2c39182910e5d037619c85af045a05bc06e821f0ae2043c340804105162a3427886ab0a25087e1bb816f0a8a087a1b3c43106cd0dde0aa870086cf13ac2fb433986720d9c2b686f086cf0ce459d874502aa05bc59d83670dd90ce60aa873302aa15143b38bc70a2e05541bb8bbf0d1e055438b81c706721c921bbc7670b1e2ff21b3c42f06cd) (ReplayFast.packedGroup 6 0x44a034c2890886244a032c23b00ca01a41f983f505420a24063805b17b200e45d74069871e1222032c0650a6615c2032c533051202d41e285af0b0608ec0328069047a0a24045807f025a01bc03980e3029e0ca41328297050d01fe2c1827480df05c40ed806f00fd022e2c1823b0512022a034c23d047601a400a408b97b204b413a40698586160c11d806500d2329414140698b0608f4299808b05d601a41dc81ba8117160c161823b00ca31c41414085825a07b2040c2cf171901f605480478126011a006c06b09920adc2d0855b0ae614fc061830b00260034249889b095a066c1448081031201f2040c5a109920adc1858013001a030c24984ad03360a242b98b4900c61814035851308ea015c269407f865207a203ec5110a3501ee46288c70b1901e65138b6280ef2c9413b86b315e201e403b807b00fa02f4267816f02aa056c2638061076101f65788b2504ee18d403dc159099604e203cc07b00ee133c59282770d660fac0ac82f902b61c4c1b98569099a01e4443407b80ee01ec2168b2504ee1acc05e839f07d62bc437a8237099e056c1d8407b885a2c9413b86b307d60dcc1708b2f0c9618a418a403785fe00dc0f640798aa62bc429e811b038901de2d5853d086e0bdc5928adb064501c62b7845b0cf6141c0f8406d84b20fda035c2b700c601e2030c3eb07ca1f3a029c5750355008e04c802280a304fc61a404f85a60d8c474864680930a245ba403d84e604aa018c18f16d100ae2678190804b124c25640218a7e130a00dc6e303261bda00ccca70e65003e08f8bee80130a7403184d4800b0a742d0851304022aaa001c019138a000c521800513fa002400d8a41004229241ab8311061e291c52283d11412027c0a3800f0a222cfc0418a3c8043006c5208019138a0f241888a46803700144fe8019138a000c521800900e20274525835900362914042802107920f445248a0900a2027c0a385ed16da252427b8865170e07bc0fb8a3f147628f415e8233039a077c12789f08043006c522801903ea271200dc01900e2006c01886aa803724c44978071004227c41af80050656006c50483d1007a0dac00c807e803724c44978071004227c40018a43013a292c1ac8019138a006c0128a48803700644e2807d000a27f400d8009028e252a010c343006e008200cc07b148200ac5228019061a291a00cc071003100ae57d802a807b2d5448186628057000c038892f126202440b486ab088a2e7c1a5402786da166420a4025801201c4497893100460d0c1a0869f001e27c403e8b41024a2872011c47d19190086355890b11e9003e28885070049000e001800f13e200841ae833d03b9008652280491482000c18789c50216025c007c0030046003c0104023938a01f4010800513fa01245208027000609ac1e4832b149201dc029400f8216104a001c005007a27c4027802b0006290419f80228007013c0308a1d0006292400289fd014200f44f88a4700121a942f28b5d057e101c5044003948e00f44f88003067e290419e830d1489000e0018a4100da0d9400289fd00c22874050803d13e2291c004892f12621a942f2806b026a0c9c00782db0806045c09f81410622282451f89c504c60872001c03d000627c2030c0ad007b00f4027c9c5148e0c440248a40807b291c00289fd001201ec52083a9004200f40278a090102287403085fa8103049c169836315aa02dc16583d880f701c457f404f81ee024201ec00513fa291c4978071007a0cec52083a905a60d8c56a8917009e01ec1cd8005148e29045aa8319099a148418880f7138901ee201800513fa00241eb841d1412287409f825c807b0d8c56e838706020892018c9c5006228ac00480710a220dfc2838a3d1496020c0fb83710b9a16f45be822113e207344cc4031800a01c401e84ab06fa0dfc01882f90a620e540ee83bc80630d041c3843b05f1008e1688b9b15b900865228021148e008c1868a40804700845238a4500e20c4c0114021948a01ec040800513fa008400483c907a229245048051013e17b45c385e70a06014c05f8a4106560e7c01886a880f729144e2830f1482020402483c91486292412580778ba62db4028c00513fa00241e880508007000c0028076800701c419f89990512242400183f3076a0b5203bcb9712110126038804900f6008a024c071149201dc57f804880ef0b441b18917000a01c40558add0806106403b8a45070e132448182f880ef00144fe800906de0d4c03b8a0904d20dd404540ad824627c203bc00507a201dc47c803105f502ae1b1807106760cfc52289f101020d4c0458a0915fe01da045c00513fa0024038809f028e2cfc0f78c028093271403d800513fa006c0048a1d01160cac19d833f148a01dc4f8808114120124029408b922e2b741a384c905f101ee03883c9148e0c4c5228aa1067610741528c8c80c31e942f240518732282200cc10b00990016498892f000a00644f880710066014400c89f1000a04dc497893101a501465d8806080472bfc4e2401995a627140118a41007600140908a1d00322824152805100ef29144e2831300f5014603e846f08fa2a845248a4301ae07bc1af81628033002409f801908fa292434185ed16a230d420184111542290a00cc0a5027e00243398a45138a006403e85cf0496014c521832b0626)))) (q (q (ReplayFast.packedGroup 6 0x660308074802314fc29e8541003200441bf848305f201444c140198b0e16242c080f101f602e403d40038a4614941ec804b009e261c00b853d0a82237c4ae81470a0e262c0fb835b0006039c3074003802e257404186390b8a103c56885870b1216041b88b9d1706245403d80190005014e0eb81b480a30c444bc404f8a46149402783d900960114438404f809614f42a0804f00a2183c4414051802e21b42c4853d0a8200bc42c80a70cee255c42a81ed10c6075c0ec404f90e203f407a80da8097005c2c085130a7e14f425f84d0808b14f42a08483158100e600b886d0622258a000c8bd010e000200dc5410ca2172a00cc0390181005e00d80170a4e0064291804a8033005c00d85270032005c12d804501ce006c29e816f0021011600b804501be1aca022c5270036005c00cc2c1057a23fa00bc01b0582142400d853f008a067429e8541122a262c0ca80170e3e0f8c4c1801b0a7e01140ce8915046205e400c83c9130e164415e89748037013c022849f0a7a09ec29f8541033a24540ca85dd0036001c1548019051a25d2027c5230a4e14f40278209040e1ada027c04515c5012e02582bd04cd012e0228229131d00ee01d867c800f001c025803f853a0a2401f404b809606e4015868d001a03ac2fb403f80d60adc031803e809702bc003c595000d005619b8015039e27d201bcc59006d01262d2859d03ce0462012c45f0092012c17780248097132415b830a80930e3c2ac85730a7e05fc286804903462eb2024c0390ae631f2015c02b02de0122015c04b009216b42b583db0ace150c2b1804f005610f41bf8227069201640a882a708b218ac27e81b30112144c35b8adb02a6149c09980d2805700ac0258bbf009e01242b584f5003a20941f1881d05c60602015c04b009200ac2b58bbf07de05a4370404f8096012401585670a8e2efc42985670a8e15ac5df83e30ada2104009877c80970124015856b07b6159c2a385430a2a065c0fc8cb508b606fc18d82270a0a0fbc17685b709ca26da024ca870dfd010606a859a804f0adc2b98026807f18140248057084100a601f8099005100fe2a8807102f900a61c38c8d1835008603b8292802b0cdc0bd81d5145d00462a084010a42260a005c4430512004416a800b08860a2400a813b00be0e3c13a8072802b0084144844315d22b4c00a801108be004c2a083ff0502001c151815f14ce2724189869f14c9008600a845f002600841ff82a2804f07141854021802a0ffc1dc83f115d2002c1c78ad3002a004422f80130a820a04003815f14c227241878a6501321aac1af83cf0792071419282f4802b00440058ae908be004c1c7801507e20ee40108281000e057c1574021802a05ac569850b081a15d41e883c915b6177c227864305ea014435586010ba2069418e40158aea14a456d80410d0e0a8c06c83d902de11b2008c45f00260e3c2a083f300ee01a429982a3009e0102005c00b018a2ba40098029002208bc33282790556143c2b84011801604a414481ed01960314010801503d200a4009892d0022169c22182d5039500462b880530081002e013800b002200a6087812680170e3c5d68443194a0a24014800b05aa0bf2005c38f175a0a2400580c68053009c116838f05e6017c0d78166804f02042218ae912060a24014802700be052c0d38b4d156d00a62218ca50219009e2218ae9071e2eb4481828905fa01cc637814b07a500865f681ec802701740138443004215042b08013071e05fc02e8c6f034100862be857515d2004c1c7830706122b6c01083c10be204b42774021871e004c2be8c6f00ba0bf40fd857515b600fc2b98ae9048e0084236802903060f442f8844f0bbe112c15585db013e095c0a3835709de12cc0a981e10686271c26e8b590c3900a61c7852f15d201942b084b907b20384569806e80430e3c1f88111063e08241078ab680272ba4009805d00420a241c780290afa0f04025805b03da2c044ca405b809602a44ca404b845a07b4054825106460aaa014c02900ca0e3c2a089330512004c02e804b10be079402d807388d22eb202dc2890a1e0f1a025c02900ca2b2425e838f0a8209f4025845d00b608144c0856104de099c0718bd480b70a2402d81ec80971584070898104dd00a602e802780421342009c0cb0ac20e3c2a08013004e00a40c28c2c8053009c0328013159201741c7854100522b2c24d402980961584032826f00262b2418280270512150424c83ab076e0aec2c6402780ca004c2b085411135004e025828900fa01cc0e482470962142c2278029004e004c1648bd90252103432c80a50bda16cc0ba817709662f3426040278aea15cc2bd807f010a2b14020846d004e054c1304085889e0aac2ba8b070bb62b6c0a380410c8a054c26e407f889e0aac2ba8247095e2b6c0208257174a12cc0a9840d02ea13740f984fe80e70a2402e8065071e0ee408082cf088e0da408a82fd00e615cc2ba816103f619040f2820f08da057418f4073847e2b22037c57515b60aac487804080970a24065807d0042012c037822d050501be14480848097038402e802100ca0e3c2a082ab0096134202ec44305120b54010c3f318fe01bc17882ef004215ec2ba8187099631ec020825915ed00860378c7f07e601941c7802100b901be22183f300d215d40dd805f15b6) (q (ReplayFast.packedGroup 5 0xb7c1748745047207f423c40038ada009c333800308ca0aca001c01f003a050c015868b15121a3c01384e50066000c37e4033872219d42fb8753036e1d3a00fc143053a001c015868f004e199c00f80af0dfe1394159886905ba1bf4017c44300360e441fe80ff026e095200fc14300561a3c0138033093a311401781c7003d00ce0d48744805f15b437f83330e89009e346802b0285007e0fc86fc80030004013401b80020d3a00cc0010385005e0008bb08023000454e400f80021a7a001c8690dfd0006007800307b6000456980d08007000402580950002013408480030001003e0cf80008007042c4c14001801e0044000801708fa000a00bc0170b020062000c00f0022005c2c080010033144c04e86108003003c2a0853d002200bc29f82b10622000417c86ab1196023c25284e10036007a000c00f00220f6c2a0800306c200bc18880170032232c4608343154e0dac1ce84af0002019a00cc00f00220c442a0853d005e14fc15884a500650046008800308fa003c0178859003221e429f853d0a8206e4158865104a630dc019c4e10036017c00fc0170a7e162410c401b802e16240198c0e8033003c29f8541005e00ec42c4011801e005c2c0851310fe0c3404e8878801f003c0088882801f000c00b853f0a82003c0088969133e0be42d882cf07ae0cac456814518b223ac4678053124100461e48002801f000c00b800f079225a2007c30f0036000c1b480170b0e14fc2c4801906fe0f24008801f122e0cf40ab84af098a22b449e8087001e248200fc003061e006c00c83c907ae23ac28389bb0706020c29f853d135213441ac800306d212bc262893d09b607fc4aa818d1325004628380108037000c1e489b08033008c00140118a4601240048688800700e400c80110006013c025853f0a82006c237837f070a0be400f83110a46149c29e852507b2164c01780f9119601b40538b37049205bc35b401f8a0e020c2918525137607dc1ad83d901f201b44c981490b22222c207401b8072012c02780190036141c001801106be007c29f853d0145007e291853d0a82149418583d9095e131400f83110a4200bc07a88ca803f020c29e899f127a26ec00f82031326096413f827b01ce0ab4021401b8072006402580170a7e16242a082f906860b3c195814518b200dc033801b115a01540f785c680730064025836f002e14fc2c4854112d200e417c82cf06d618c41bf803700350066001804500950046001804b002223b400c83d11371006600b896d009e012c29f85410622268417c834306d60cac1bf88af0032248a008c5230a4a033c02283d88007012c02780110005) (ReplayFast.packedGroup 4 0x90428f83030f62110c122400b80061ee2003c01b099e1fe2002c11d0f6d000600b85510002000e2d08003000a13e42894005800a008c2cd400389f2168413882b70992133400180050316007c2e0821b051601043028ae1004a009c33482e3005500162d08573002217040058209000a13e42d08007056a04c404d82710161002e00285c1008213e40c585a10ae6144c1bd8383099a13244a2800309ca123400583c703d206e40138c328017168427c80410a2613542d084f9099a0a742e0829904f60104289837b0706251426480050512067400a800a800b13e42d0857309921334001802d000a144c1a2800f02aa0a3c144800a805b17042cd8209011a115a015ca9f0035000e00187e8804f000c0ca40258006032200fc00315d9007600187ba8037000c3fd401780061c12005c0030ddd001e222801a8007000c38080070ac6009401a4007800e1362001c0170016000a00bc14300561a34333803100060a2400f8563003a005c0b48283055602a40168046803b001c0dc801d09ca2ff439182910e35007e00e80dd031e00ac346866716d100760a1802b0d1a19d400e8577091a000c1ea818f0cce1764159401d828600ac61c868c8007139400f856d0006050c015868b004e19d433385f703721d4c3a3854505662da41b385a305ba))) (q (ReplayFast.packedGroup 3 0x3114004800b000e133c0028c450006168406184de801700fc00040058002062c37f800500160a7400385510006168437d82150d660fac006842f084e1bf437c80c3005d00362fb83348017001c0c580050dfe16842a8811d03321aca003c003000200342684005800a165400e40058016001401e8000800b002c22f85730b42004400281eb0512006437e87b10716082c2128003031600040038303043e066436940078c96184c3dc80b30f5d0016005845f0f6216842678573041605b400885510316202c00383dd05c20dcc2b48029000a1b52005c18b099e00040de800b0f6e1bfc2ee86b1125219bc312866d0c76) (q (ReplayFast.packedGroup 2 0x18bc25a400985ca00240c0400b85ca0ebc00583b08007000c37d400b8aee0e8c1d08079048500261cf81690371001e26680168007005c1f980030aa600841c782d68007001c2678003000f110c380801718e20b7400380bb002612943724007994a005a002c001020d000e01a8001801600040028007099e) (ReplayFast.packedGroup 1 0x1c3818001000a1c02000c00300121acc05e83e5000215dc1728b630cda18ec005851f075d000600486b300021c1c279854b09160b941f28b2f0c96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21206 : (runProg 6 (evenMask 217) (s21206,get4 s21206 0) p21206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h78 h80 h84 h90 h93 h99 h100 h107 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4133 u20 20) u29 29) u84 84) u93 93)
  have u67 := (R (R (R (R Z4134 u20 20) u29 29) u84 84) u93 93)
  have u5 := (R (R (R (R Z4135 u20 20) u29 29) u84 84) u93 93)
  have u69 := (R (R (R (R Z4136 u20 20) u29 29) u84 84) u93 93)
  have u26 := (R (R (R (R (R Z5074 u20 20) u29 29) u84 84) u90 90) u93 93)
  have u36 := (R (R (R (R (R Z5103 u20 20) u29 29) u84 84) u93 93) u100 100)
  have u53 := (R (R (R (R (R Z5111 u20 20) u29 29) u84 84) u93 93) u117 117)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s21206 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5611,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1148 7),(R Z7133 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2294 u100 100),Z3449⟩,⟨⟨(R u7 Z338 7),Z6012,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1445 u84 84),Z7790,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u80 Z2495 80),Z3830⟩,⟨⟨(R u80 Z584 80),Z6264,(R u80 Z584 80),(R u80 Z584 80)⟩,Z1763,(R u120 Z2860 120),(R (R (R (R Z5109 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z6552 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2071,(R u126 Z3200 126),(R (R Z5420 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5727,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z7358 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2344,Z3566⟩,⟨⟨(R u1 Z392 1),(R Z6062 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1600 u93 93),(R (R Z2582 u52 52) u58 58),Z3875⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z6386,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,Z1899,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6618,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2141,(R u126 (R u120 Z3292 120) 126),Z5471⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5782,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7589 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2391 126),Z3675⟩,⟨⟨(R u78 Z467 78),Z6126,(R u78 Z467 78),(R u78 Z467 78)⟩,(R u80 Z1649 80),(R u116 Z2646 116),Z4803⟩,⟨⟨(R u7 Z719 7),Z6440,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1961,(R u126 (R u121 Z2997 121) 126),Z5216⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z6713,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,Z2187,Z3337,(R (R Z5534 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5968,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1384,(R Z7733 u28 28),Z1384,Z1384⟩,(R u107 Z2438 107),Z3759⟩,⟨⟨(R u107 Z535 107),(R Z6196 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u36 Z1723 36),(R (R u53 Z2744 53) u61 61),Z4893⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z6500,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,(R u71 Z2012 71),(R u121 (R u107 Z3060 107) 121),Z5258⟩,⟨⟨Z1108,Z6892,Z1108,Z1108⟩,Z2255,Z3388,(R (R Z5566 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5630,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1163 71),(R Z7217 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2300,Z3501⟩,⟨⟨(R u71 Z361 71),Z6026,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 (R u78 Z1546 78) 126),Z2501,Z3854⟩,⟨⟨(R u80 Z589 80),Z6284,(R u80 Z589 80),(R u80 Z589 80)⟩,(R u107 (R u99 Z1808 99) 107),(R u120 (R u116 Z2911 116) 120),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z6560 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2083,(R u126 Z3206 126),(R (R Z5425 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5736,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 Z1217 120),Z7394,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u62 Z2354 62),Z3608⟩,⟨⟨(R u65 Z418 65),Z6082,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1604,(R u116 Z2590 116),Z3880⟩,⟨⟨(R u78 Z683 78),Z6400,(R u78 Z683 78),(R u78 Z683 78)⟩,(R (R Z1923 u69 69) u117 117),(R u121 Z2954 121),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6658,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z2151,(R u126 Z3302 126),Z5489⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z5837,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1352,(R Z7594 u28 28),Z1352,Z1352⟩,Z2404,Z3708⟩,⟨⟨Z481,Z6136,Z481,Z481⟩,Z1659,(R u120 (R u116 Z2693 116) 120),(R (R Z4816 u29 29) u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z6456 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1974 u118 118),(R u57 Z3022 57),(R (R Z5227 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6839 u28 28),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u107 (R u99 Z2220 99) 107),Z3353,(R (R Z5540 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5980,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1390,(R Z7738 u28 28),Z1390,Z1390⟩,(R u107 Z2444 107),Z3778⟩,⟨⟨Z548,Z6216,Z548,Z548⟩,Z1732,(R u62 (R u53 Z2781 53) 62),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z6518,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,(R u99 (R u71 Z2021 71) 99),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5266⟩,⟨⟨(R Z1126 u118 118),Z6897,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u36 Z2259 36),Z3415,(R (R Z5575 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),(R Z7252 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2310,Z3521⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6036,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R Z1577 u29 29),(R u121 Z2535 121),Z3861⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z6358,(R (R (R Z620 u5 5) u14 14) u29 29),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,(R u36 Z1833 36),(R u120 (R u116 Z2923 116) 120),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u26 Z873 26),Z6584,(R u26 Z873 26),(R u26 Z873 26)⟩,(R u121 Z2115 121),Z3231,Z5437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1228 120),(R Z7522 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u62 Z2365 62),Z3613⟩,⟨⟨(R u65 Z427 65),Z6092,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2626,Z3886⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z6412 u28 28),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,Z1931,(R u121 Z2959 121),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨Z958,Z6674,Z958,Z958⟩,(R Z2162 u58 58),Z3318,(R (R Z5511 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z5852,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨Z1360,(R Z7648 u28 28),Z1360,Z1360⟩,(R Z2426 u43 43),Z3735⟩,⟨⟨(R Z514 u3 3),Z6160,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u65 Z1692 65),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z4825 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6474,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u7 Z1981 7),(R u121 Z3045 121),(R (R Z5233 u29 29) u93 93)⟩,⟨⟨Z1079,Z6880,Z1079,Z1079⟩,(R u107 (R u99 Z2224 99) 107),Z3373,(R (R Z5545 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5990 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1426,(R Z7745 u28 28),Z1426,Z1426⟩,Z2455,Z3789⟩,⟨⟨(R u80 Z573 80),Z6232,(R u80 Z573 80),(R u80 Z573 80)⟩,Z1755,Z2825,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u80 Z809 80),Z6530,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u36 Z2031 36),Z3120,Z5275⟩,⟨⟨(R u7 Z1132 7),(R Z6961 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2269 107),Z3427,(R (R Z5586 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1177,Z7262,Z1177,Z1177⟩,Z2330,Z3546⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6050,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1588,(R u121 Z2548 121),Z3866⟩,⟨⟨(R u78 Z626 78),Z6368,(R u78 Z626 78),(R u78 Z626 78)⟩,(R u53 Z1879 53),(R u57 Z2941 57),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z909,Z6600,Z909,Z909⟩,(R u121 (R u107 Z2123 107) 121),Z3257,Z5462⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5772,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z7563,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u126 (R u78 Z2384 78) 126),Z3620⟩,⟨⟨Z436,Z6106,Z436,Z436⟩,(R u80 Z1638 80),(R u116 Z2640 116),(R (R Z4767 u20 20) u84 84)⟩,⟨⟨(R u78 Z696 78),Z6430,(R u78 Z696 78),(R u78 Z696 78)⟩,Z1950,(R u121 Z2963 121),(R (R Z5208 u29 29) u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6690,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2177,Z3323,(R (R Z5516 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z5958,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1373,(R Z7693 u28 28),Z1373,Z1373⟩,(R u107 Z2432 107),Z3754⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z6188,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u65 Z1703 65),(R u53 Z2732 53),Z4853⟩,⟨⟨(R u71 Z748 71),Z6484,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1993 7),(R u121 (R u107 Z3056 107) 121),Z5239⟩,⟨⟨Z1089,Z6888,Z1089,Z1089⟩,(R u107 Z2238 107),Z3382,(R (R Z5559 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5998,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z7762 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R (R Z2479 u16 16) u64 64),Z3822⟩,⟨⟨(R u80 Z578 80),Z6252,(R u80 Z578 80),(R u80 Z578 80)⟩,(R Z1759 u100 100),(R u120 Z2856 120),(R (R (R (R Z5104 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z6538 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2058,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5301⟩,⟨⟨(R u7 Z1141 7),Z7003,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2275 107),Z3443,Z5602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5615,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1149 7),Z7179,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2295,Z3491⟩,⟨⟨(R u7 Z340 7),Z6014,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z7808,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u80 Z2498 80),Z3833⟩,⟨⟨(R u80 Z585 80),Z6272,(R u80 Z585 80),(R u80 Z585 80)⟩,(R Z1764 u100 100),(R Z2877 u117 117),(R (R (R (R Z5110 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z6554 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u120 Z2072 120),(R u126 Z3202 126),(R (R Z5421 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5730,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1206 u56 56),(R Z7359 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2346,Z3568⟩,⟨⟨(R u1 Z396 1),(R Z6064 u28 28),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1601 u93 93),(R Z2585 u58 58),Z3876⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z6390,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,(R Z1919 u69 69),(R u121 Z2949 121),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),Z6626,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2143,(R u126 Z3293 126),Z5486⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5788,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7591 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u126 (R u78 Z2393 78) 126),Z3677⟩,⟨⟨Z470,Z6128,Z470,Z470⟩,(R u80 Z1651 80),(R u116 (R u99 Z2647 99) 116),Z4805⟩,⟨⟨(R u7 Z720 7),Z6448,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1963,Z3018,Z5221⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z6796 u28 28),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2188,Z3341,(R (R Z5535 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5974,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1386,(R Z7735 u28 28),Z1386,Z1386⟩,(R u107 Z2439 107),Z3762⟩,⟨⟨(R u107 Z538 107),Z6200,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u36 Z1724 36),(R (R u53 Z2745 53) u61 61),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z6502,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,(R u99 (R u71 Z2016 71) 99),Z3071,Z5260⟩,⟨⟨Z1114,Z6893,Z1114,Z1114⟩,(R u36 Z2256 36),Z3390,(R (R Z5567 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1165 71),Z7234,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2304,Z3503⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6028,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1553,(R u57 Z2509 57),Z3858⟩,⟨⟨(R u80 Z590 80),Z6292,(R u80 Z590 80),(R u80 Z590 80)⟩,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R u120 Z2914 120),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z6566 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2089 57),(R u126 Z3209 126),(R (R Z5426 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1222,(R Z7491 u28 28),Z1222,Z1222⟩,(R u62 Z2356 62),Z3609⟩,⟨⟨(R u65 Z421 65),Z6084,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1605 u93 93),(R u116 Z2602 116),Z3881⟩,⟨⟨(R u78 Z686 78),Z6404,(R u78 Z686 78),(R u78 Z686 78)⟩,Z1924,(R u121 Z2955 121),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6660,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R Z2157 u58 58),(R u126 Z3303 126),Z5492⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z5841,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1353,(R Z7596 u28 28),Z1353,Z1353⟩,Z2415,Z3712⟩,⟨⟨(R u78 Z484 78),Z6138,(R u78 Z484 78),(R u78 Z484 78)⟩,(R u1 Z1666 1),(R u116 Z2694 116),(R (R Z4819 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6460,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R Z1975 u118 118),(R u57 Z3029 57),(R (R Z5228 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z6843 u28 28),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R u107 Z2221 107),Z3355,(R (R Z5541 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5984,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1391,(R Z7740 u28 28),Z1391,Z1391⟩,(R u107 Z2446 107),Z3780⟩,⟨⟨Z550,Z6218,Z550,Z550⟩,Z1743,(R u62 Z2789 62),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z6520,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,(R u99 (R u71 Z2022 71) 99),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5267⟩,⟨⟨(R Z1127 u118 118),Z6898,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u36 Z2260 36),Z3422,(R (R Z5576 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5709,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),(R Z7253 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2313,Z3522⟩,⟨⟨(R u71 Z366 71),Z6040,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1579 u29 29),(R u121 Z2541 121),Z3862⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z6360,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u36 Z1836 36),(R u120 (R Z2928 u118 118) 120),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u26 Z882 26),Z6586,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u121 Z2117 121),(R (R Z3232 u61 61) u64 64),Z5454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5766,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1229 u84 84),(R Z7527 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u126 Z2377 126),Z3615⟩,⟨⟨(R u65 Z428 65),Z6098,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2631,(R (R (R (R Z4754 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z6416,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,Z1937,(R u121 Z2960 121),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨Z961,Z6680,Z961,Z961⟩,Z2166,Z3319,(R (R Z5513 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z5856,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R Z1364 u28 28),(R Z7651 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2427 u43 43),Z3737⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z6168,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,(R u99 (R u65 Z1698 65) 99),(R u53 Z2722 53),Z4831⟩,⟨⟨(R u71 Z742 71),Z6476,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1986 7),(R u121 (R u107 Z3047 107) 121),(R (R Z5234 u29 29) u93 93)⟩,⟨⟨Z1080,Z6884,Z1080,Z1080⟩,(R u107 (R u99 Z2230 99) 107),Z3375,(R (R Z5546 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5992 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,(R Z7747 u28 28),Z1427,Z1427⟩,Z2459,Z3801⟩,⟨⟨Z574,Z6240,Z574,Z574⟩,Z1756,(R u53 Z2836 53),(R (R (R (R Z5088 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z811,Z6532,Z811,Z811⟩,(R u36 Z2041 36),(R u126 (R u121 Z3151 121) 126),Z5276⟩,⟨⟨(R u7 Z1135 7),(R Z6972 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2271 107),Z3428,Z5598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z7289,Z1182,Z1182⟩,Z2332,Z3547⟩,⟨⟨(R u71 Z370 71),Z6052,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1589,(R Z2556 u117 117),Z3868⟩,⟨⟨(R u78 Z629 78),Z6370,(R u78 Z629 78),(R u78 Z629 78)⟩,(R u53 Z1885 53),(R u57 Z2945 57),(R (R Z5147 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6606,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 (R u107 Z2125 107) 121),Z3258,Z5466⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1276 121),(R Z7568 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2386 126),Z3656⟩,⟨⟨Z440,Z6114,Z440,Z440⟩,Z1639,(R u116 (R u99 Z2642 99) 116),Z4774⟩,⟨⟨(R u78 Z703 78),Z6432,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1951,(R u121 Z2964 121),Z5212⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6698,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2183,Z3325,(R (R Z5519 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5960,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1375,(R Z7694 u28 28),Z1375,Z1375⟩,(R u107 Z2433 107),Z3755⟩,⟨⟨Z522,Z6190,Z522,Z522⟩,(R u65 Z1704 65),(R u53 Z2735 53),Z4862⟩,⟨⟨(R u71 Z749 71),Z6492,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1997 7),(R u121 Z3057 121),Z5241⟩,⟨⟨Z1103,Z6889,Z1103,Z1103⟩,Z2242,Z3384,(R (R Z5560 u29 29) u93 93)⟩⟩,⟨⟨⟨Z334,Z6000,Z334,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7763 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2480 u16 16) u64 64),Z3823⟩,⟨⟨(R u80 Z579 80),(R Z6254 u28 28),(R u80 Z579 80),(R u80 Z579 80)⟩,(R Z1760 u100 100),(R u120 Z2857 120),(R (R (R (R Z5105 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z6546 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u120 Z2059 120),(R u126 Z3195 126),Z5305⟩,⟨⟨(R u7 Z1143 7),Z7033,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2278 107),Z3445,Z5606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5625,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1158 71),Z7185,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2297,Z3498⟩,⟨⟨(R u7 Z341 7),Z6016,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 Z1541 126),(R u80 Z2499 80),Z3835⟩,⟨⟨Z587,Z6276,Z587,Z587⟩,(R u107 (R u99 Z1802 99) 107),(R u120 (R u116 Z2909 116) 120),(R (R (R (R Z5113 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z6556 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u120 Z2076 120),(R u126 Z3203 126),(R (R Z5423 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5731,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z7361 u28 28),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2348,Z3570⟩,⟨⟨(R u1 Z398 1),Z6068,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1602 u93 93),(R (R Z2586 u52 52) u58 58),Z3877⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z6392,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,(R (R Z1920 u69 69) u117 117),(R u121 Z2952 121),(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6654,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2145,(R u126 Z3294 126),Z5487⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5821,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7592 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u126 (R u78 Z2394 78) 126),Z3689⟩,⟨⟨(R u78 Z473 78),(R Z6130 u28 28),(R u78 Z473 78),(R u78 Z473 78)⟩,(R u80 Z1652 80),(R u116 (R u99 Z2649 99) 116),Z4806⟩,⟨⟨(R u7 Z722 7),Z6452,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1965,(R u57 Z3019 57),(R (R Z5224 u29 29) u93 93)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6808 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u107 Z2216 107),Z3351,(R (R Z5536 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5976,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1388,(R Z7736 u28 28),Z1388,Z1388⟩,(R u107 Z2440 107),Z3763⟩,⟨⟨(R Z540 u67 67),Z6212,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u36 Z1726 36),(R u62 (R u53 Z2777 53) 62),(R (R (R (R Z5059 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z6512,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,(R u71 Z2018 71),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5261⟩,⟨⟨(R Z1124 u118 118),Z6895,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u36 Z2257 36),Z3412,(R (R Z5570 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1167 71),Z7244,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2306,Z3505⟩,⟨⟨(R u71 Z363 71),Z6030,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1560,(R u57 (R u53 Z2512 53) 57),Z3859⟩,⟨⟨(R u80 Z591 80),Z6350,(R u80 Z591 80),(R u80 Z591 80)⟩,(R u36 Z1829 36),(R u120 (R u116 Z2921 116) 120),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z859,(R Z6568 u28 28),Z859,Z859⟩,(R Z2105 u43 43),(R u126 (R Z3210 u118 118) 126),(R (R Z5429 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5742,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1223 120),(R Z7502 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u62 Z2360 62),Z3610⟩,⟨⟨(R u65 Z422 65),Z6086,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1606,(R Z2611 u118 118),Z3882⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z6408,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,Z1925,(R u121 Z2957 121),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6664,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R Z2159 u58 58),(R u126 (R u120 Z3304 120) 126),Z5502⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z5842,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨Z1358,(R Z7633 u28 28),Z1358,Z1358⟩,(R Z2423 u43 43),Z3713⟩,⟨⟨(R Z490 u90 90),Z6148,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u1 Z1668 1),(R u120 (R u116 Z2697 116) 120),(R (R Z4820 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6462,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R Z1976 u118 118),(R u57 Z3031 57),(R (R Z5229 u29 29) u93 93)⟩,⟨⟨Z1076,(R Z6844 u28 28),Z1076,Z1076⟩,(R u107 Z2222 107),Z3357,(R (R Z5543 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5986,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1392,(R Z7743 u28 28),Z1392,Z1392⟩,Z2451,Z3782⟩,⟨⟨Z555,Z6222,Z555,Z555⟩,Z1744,(R u62 Z2790 62),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z6522,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,(R u71 Z2023 71),Z3116,Z5269⟩,⟨⟨(R Z1128 u118 118),Z6900,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2261,Z3424,(R (R Z5579 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5710,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1174 71),(R Z7254 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2316 u61 61),Z3524⟩,⟨⟨(R u71 Z367 71),Z6046,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1585,(R u121 Z2542 121),Z3863⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z6362 u28 28),(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,(R (R u36 (R Z1839 u35 35) 36) u52 52),(R u57 Z2939 57),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z6588,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u121 Z2119 121),(R (R Z3233 u61 61) u64 64),Z5457⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,(R Z7528 u28 28),Z1235,Z1235⟩,(R u126 Z2380 126),Z3616⟩,⟨⟨(R u65 Z430 65),Z6100,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1634,(R (R Z2634 u35 35) u52 52),(R (R Z4755 u20 20) u84 84)⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z6418,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,Z1945,(R u121 Z2961 121),(R (R Z5186 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6686,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2173,Z3321,(R (R Z5514 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5954,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1370,Z7656,Z1370,Z1370⟩,(R u107 Z2428 107),Z3750⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z6172,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,(R u99 (R u65 Z1700 65) 99),(R u53 Z2723 53),Z4832⟩,⟨⟨(R u71 Z745 71),Z6478,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1987 7),(R u121 Z3048 121),Z5236⟩,⟨⟨Z1082,Z6885,Z1082,Z1082⟩,(R u107 (R u99 Z2232 99) 107),Z3376,(R (R Z5549 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5994,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1430,(R Z7755 u28 28),Z1430,Z1430⟩,(R Z2475 u64 64),Z3803⟩,⟨⟨Z575,Z6244,Z575,Z575⟩,Z1757,(R u53 Z2839 53),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6534 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z2048 36),(R u126 (R u121 Z3156 121) 126),Z5291⟩,⟨⟨(R u7 Z1137 7),(R Z6982 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2272 107),Z3430,Z5600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,(R Z7322 u28 28),Z1196,Z1196⟩,Z2336,Z3550⟩,⟨⟨Z387,Z6056,Z387,Z387⟩,Z1597,Z2560,Z3873⟩,⟨⟨(R u78 Z632 78),Z6380,(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z1893 u5 5),(R u57 Z2946 57),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6610,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 Z2128 121),Z3259,Z5467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5777,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),(R Z7578 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2388 126),Z3670⟩,⟨⟨(R u26 Z456 26),Z6118,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u80 Z1640 80),(R u116 Z2643 116),Z4782⟩,⟨⟨Z705,Z6434,Z705,Z705⟩,Z1954,(R u126 (R u121 Z2992 121) 126),Z5214⟩,⟨⟨(R Z969 u67 67),Z6700,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2185,Z3326,(R (R Z5520 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z291 78),Z5962,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1376,Z7701,Z1376,Z1376⟩,(R u107 Z2434 107),Z3756⟩,⟨⟨(R u107 Z523 107),Z6192,(R u107 Z523 107),(R u107 Z523 107)⟩,Z1712,(R u53 Z2738 53),Z4866⟩,⟨⟨(R u71 Z751 71),(R Z6494 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2007 71),(R u121 (R u107 Z3058 107) 121),Z5242⟩,⟨⟨Z1104,Z6890,Z1104,Z1104⟩,(R u36 Z2253 36),Z3385,(R (R Z5564 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6008,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1443 u90 90),(R Z7765 u28 28),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u80 Z2489 80),Z3824⟩,⟨⟨Z582,(R Z6256 u28 28),Z582,Z582⟩,(R Z1761 u100 100),(R u120 Z2858 120),(R (R (R (R Z5107 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z6548 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u120 Z2064 120),(R u126 Z3198 126),Z5306⟩,⟨⟨(R u7 Z1145 7),(R Z7097 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2284,Z3446,Z5609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5626,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1161 71),Z7211,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2299,Z3500⟩,⟨⟨(R u7 Z344 7),Z6020,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 (R u78 Z1542 78) 126),(R u80 Z2500 80),Z3840⟩,⟨⟨Z588,Z6280,Z588,Z588⟩,(R u107 (R u99 Z1805 99) 107),(R u120 (R u116 Z2910 116) 120),(R (R (R (R Z5114 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z6558 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2078 u100 100),(R u126 Z3205 126),(R (R Z5424 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1212 120),Z7367,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u62 Z2351 62),Z3572⟩,⟨⟨(R u65 Z415 65),Z6080,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1603 u93 93),(R u116 Z2589 116),Z3878⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z6398,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,(R (R Z1921 u69 69) u117 117),(R u121 Z2953 121),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨Z917,Z6656,Z917,Z917⟩,Z2147,(R u126 (R u120 Z3301 120) 126),Z5488⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z5822,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1341,(R Z7593 u28 28),Z1341,Z1341⟩,Z2401,Z3703⟩,⟨⟨(R u78 Z479 78),(R Z6132 u28 28),(R u78 Z479 78),(R u78 Z479 78)⟩,Z1654,(R u99 Z2658 99),Z4807⟩,⟨⟨(R u7 Z723 7),(R Z6454 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1971 u118 118),(R u57 Z3020 57),(R (R Z5225 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6818,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R u107 (R u99 Z2217 99) 107),Z3352,(R (R Z5537 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5978,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1389,(R Z7737 u28 28),Z1389,Z1389⟩,Z2443,Z3776⟩,⟨⟨Z546,Z6214,Z546,Z546⟩,Z1729,(R u62 (R u53 Z2780 53) 62),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z6516,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,(R u71 Z2019 71),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5262⟩,⟨⟨(R Z1125 u118 118),Z6896,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2258,Z3413,(R (R Z5571 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5636,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z7248 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2308,Z3519⟩,⟨⟨(R u71 Z364 71),Z6032,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1574 u29 29),(R u57 (R u53 Z2518 53) 57),Z3860⟩,⟨⟨Z596,Z6356,Z596,Z596⟩,(R u36 Z1831 36),(R u120 (R u116 Z2922 116) 120),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨Z864,Z6580,Z864,Z864⟩,(R u121 (R u107 Z2112 107) 121),Z3211,(R (R Z5430 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1224 120),(R Z7512 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u62 Z2362 62),Z3611⟩,⟨⟨(R u65 Z424 65),Z6090,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2613,Z3883⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z6410 u28 28),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,Z1928,(R u121 Z2958 121),(R (R Z5177 u20 20) u84 84)⟩,⟨⟨(R Z943 u3 3),Z6672,(R Z943 u3 3),(R Z943 u3 3)⟩,(R Z2160 u58 58),(R u126 (R u120 Z3305 120) 126),(R (R Z5510 u29 29) u93 93)⟩⟩,⟨⟨⟨Z247,Z5845,Z247,Z247⟩,⟨Z1359,(R Z7643 u28 28),Z1359,Z1359⟩,Z2425,Z3715⟩,⟨⟨Z493,Z6154,Z493,Z493⟩,(R u99 (R u65 Z1689 65) 99),(R u120 (R u116 Z2703 116) 120),(R (R Z4824 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6472,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1977,(R u57 Z3033 57),(R (R Z5230 u29 29) u93 93)⟩,⟨⟨Z1077,(R Z6845 u28 28),Z1077,Z1077⟩,(R u107 (R u99 Z2223 99) 107),Z3372,(R (R Z5544 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5988,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1393,(R Z7744 u28 28),Z1393,Z1393⟩,Z2454,Z3783⟩,⟨⟨Z561,Z6224,Z561,Z561⟩,Z1746,(R u62 Z2792 62),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z6524,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,Z2030,(R u116 Z3117 116),Z5270⟩,⟨⟨Z1129,(R Z6949 u28 28),Z1129,Z1129⟩,(R u36 Z2262 36),Z3425,(R (R Z5580 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5711,Z35,Z35⟩,⟨(R u71 Z1175 71),(R Z7256 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2318 u61 61),Z3545⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6048,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1586,(R u121 Z2547 121),Z3864⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z6364 u28 28),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1871,(R u57 Z2940 57),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨Z897,Z6592,Z897,Z897⟩,(R u121 (R u107 Z2121 107) 121),(R (R Z3234 u61 61) u64 64),Z5458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5768,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z7535,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u126 Z2382 126),Z3619⟩,⟨⟨(R u65 Z431 65),Z6102,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1637,(R (R Z2638 u35 35) u52 52),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u78 Z695 78),Z6428,(R u78 Z695 78),(R u78 Z695 78)⟩,Z1949,(R u121 Z2962 121),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6688,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2175,Z3322,(R (R Z5515 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5956,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1372,(R Z7688 u28 28),Z1372,Z1372⟩,Z2430,Z3753⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z6184,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,(R u99 (R u65 Z1701 65) 99),(R u53 Z2729 53),Z4849⟩,⟨⟨(R u71 Z746 71),Z6480,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1992 7),(R u121 Z3055 121),Z5237⟩,⟨⟨Z1088,Z6887,Z1088,Z1088⟩,(R u107 (R u99 Z2233 99) 107),Z3378,(R (R Z5550 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5996,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1439,(R Z7756 u28 28),Z1439,Z1439⟩,(R (R Z2477 u16 16) u64 64),Z3805⟩,⟨⟨(R u80 Z577 80),Z6248,(R u80 Z577 80),(R u80 Z577 80)⟩,Z1758,(R Z2850 u56 56),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z6536 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2054 u56 56),(R u62 Z3191 62),Z5296⟩,⟨⟨(R u7 Z1139 7),(R Z6992 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2274 107),Z3441,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5725,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1203 u20 20),(R Z7353 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2342,Z3564⟩,⟨⟨(R u1 Z389 1),Z6060,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1598,(R (R Z2581 u52 52) u58 58),Z3874⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6382,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1898,(R u57 Z2947 57),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),Z6614,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2136,Z3260,Z5468⟩⟩,⟨⟨⟨Z141,Z5778,Z141,Z141⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7588 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u126 (R u78 Z2390 78) 126),Z3672⟩,⟨⟨(R Z462 u14 14),Z6124,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u80 Z1644 80),(R u116 (R u99 Z2645 99) 116),Z4802⟩,⟨⟨(R u7 Z716 7),Z6436,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1957,(R u126 (R u121 Z2996 121) 126),Z5215⟩,⟨⟨Z1023,Z6708,Z1023,Z1023⟩,Z2186,Z3331,(R (R Z5532 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5964,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1379,Z7729,Z1379,Z1379⟩,Z2435,Z3757⟩,⟨⟨(R u107 Z529 107),(R Z6194 u28 28),(R u107 Z529 107),(R u107 Z529 107)⟩,Z1720,(R (R u53 Z2740 53) u61 61),Z4887⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z6496 u28 28),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,(R u99 (R u71 Z2010 71) 99),(R u121 Z3059 121),Z5245⟩,⟨⟨Z1105,(R Z6891 u28 28),Z1105,Z1105⟩,Z2254,Z3386,(R (R Z5565 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6010,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z7767 u28 28),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u80 Z2493 80),Z3825⟩,⟨⟨(R u80 Z583 80),Z6260,(R u80 Z583 80),(R u80 Z583 80)⟩,(R Z1762 u100 100),(R u120 Z2859 120),(R (R (R (R Z5108 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z6550 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u120 Z2070 120),(R u126 Z3199 126),Z5312⟩,⟨⟨(R u7 Z1146 7),(R Z7132 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2287,Z3447,Z5610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21206 ok21206)
