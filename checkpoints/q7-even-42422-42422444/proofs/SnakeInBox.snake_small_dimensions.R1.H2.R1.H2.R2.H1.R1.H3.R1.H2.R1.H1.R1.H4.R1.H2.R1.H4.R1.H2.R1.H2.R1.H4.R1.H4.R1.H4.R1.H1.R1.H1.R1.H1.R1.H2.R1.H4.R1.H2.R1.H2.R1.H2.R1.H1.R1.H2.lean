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
private def s31180 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 10200743947) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 136347495497780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523156041) (lf 1103472077786349576) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 828755800930730020) (lf 2023603) (lf 2023603))) (node (node (lf 9887652990688889487364) (lf 1026940568519524363) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 8486511180285328752694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865737) (lf 1130500273559961622) (lf 66526426865737) (lf 66526426865737)) (lf 14093884496544902529086)) (node (node (lf 14295408787) (lf 9150503878454858579992) (lf 14295408787) (lf 14295408787)) (node (lf 11732696719620923834398) (lf 1026926274868215872) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321423) (lf 1103496269324222506) (lf 15101321423) (lf 15101321423)) (lf 3326235)) (node (node (lf 14832279693) (lf 1144008871808401452) (lf 14832279693) (lf 14832279693)) (node (lf 1026937276964839556) (lf 8486484170782192386124) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892519) (lf 828753600028393480) (lf 1892519) (lf 1892519)) (lf 3277145))) (node (node (node (lf 1597603) (lf 4832264203) (lf 1597603) (lf 1597603)) (node (lf 10994736874783047434250) (lf 1026940568519524404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107603027) (lf 1103500665089097736) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 828759099599880230) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 8412490000317058220056) (lf 1433745) (lf 1433745)) (node (lf 3557187603) (lf 139650862661696) (lf 3557187603) (lf 3557187603)) (node (lf 136903762026649) (lf 138001058578458) (lf 136903762026649) (lf 136903762026649)) (lf 3195139)) (node (node (lf 819742003801809042) (lf 9371981900930087698456) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 21475369022) (lf 8412697187890150195264) (lf 21475369022) (lf 21475369022)) (node (lf 12986944728738600517712) (lf 1130534360165761072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457325)) (node (node (lf 12819095703) (lf 8486484153190006341676) (lf 12819095703) (lf 12819095703)) (node (lf 99739700883462732043010058) (lf 8486484175180238897236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 7453178237092054122508) (lf 7315742821) (lf 7315742821)) (lf 3375461))) (node (node (node (lf 10000375941) (lf 1144014369366392843) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 112162400469046) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400632900) (lf 1103489670241091596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 8191327239711350259754) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 8264961083723387158552) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 136353133035596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 138001058660388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260681)) (node (node (lf 12416393365) (lf 7527091331768779194412) (lf 12416393365) (lf 12416393365)) (node (lf 1614019) (lf 1117004865827602504) (lf 1614019) (lf 1614019)) (node (lf 7181492323) (lf 1130514569895690302) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 1335331) (lf 9372062976718496792620) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 9371954915616207143002) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 7010501419716539875348) (lf 17114718415) (lf 17114718415)) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 16643981323) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 7822338321638029361206) (lf 3154468903) (lf 3154468903)) (node (lf 14967054547) (lf 1130494775867523092) (lf 14967054547) (lf 14967054547)) (node (lf 1007725) (lf 972885284000301124) (lf 1007725) (lf 1007725))) (node (node (lf 5570256915) (lf 8043645190834743672856) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719513) (lf 126458870415456) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 138001058676774) (lf 15101305045) (lf 15101305045)) (lf 3227925)) (node (node (lf 14698111123) (lf 11543593004) (lf 14698111123) (lf 14698111123)) (node (lf 97926090784102505085681668) (lf 1117018059967332424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789637) (lf 1130525565817438282) (lf 15369789637) (lf 15369789637)) (lf 3342667)) (node (node (lf 3557072931) (lf 868404) (lf 3557072931) (lf 3557072931)) (node (lf 6376005711) (lf 1144039658134257764) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 882806692101259286) (lf 974899) (lf 974899)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 548883) (lf 548883)) (node (lf 126455515504802) (lf 1008918473160097844) (lf 126455515504802) (lf 126455515504802)) (node (lf 12396576851988690042896) (lf 1130496974085505032) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 7674638258362913259556) (lf 1859795) (lf 1859795))) (node (node (lf 13758505101) (lf 1144034160575987723) (lf 13758505101) (lf 13758505101)) (node (lf 3288702993) (lf 9371972910223507357750) (lf 3288702993) (lf 3288702993)) (node (lf 53332287234073) (lf 1130514567211335702) (lf 53332287234073) (lf 53332287234073)) (lf 9445881521099734106302)) (node (node (lf 954846693886673028) (lf 9150539907251877609496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117039) (lf 8043699256020504772672) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862815) (lf 1130525563669954602) (lf 140202833862815) (lf 140202833862815)) (lf 3309863)) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 15436726466) (lf 8412724216084984234060) (lf 15436726466) (lf 15436726466)) (node (lf 2040037) (lf 828759097586614280) (lf 2040037) (lf 2040037)) (lf 3473755))) (node (node (node (lf 2483101701) (lf 123154631229492) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 1144034160575987764) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 1130534357481406472) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 909828290939273254) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 819738698689445912) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703204) (lf 15033172040) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52233044189259) (lf 1130517866014703642) (lf 52233044189259) (lf 52233044189259)) (lf 3260675)) (node (node (lf 48929945346057) (lf 864785690750517292) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691389105) (lf 8412724209487914467392) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 138001864130628) (lf 123710025212113) (lf 123710025212113)) (lf 3391797)) (node (node (lf 1581215) (lf 8412724198492798189612) (lf 1581215) (lf 1581215)) (node (lf 120410416455883) (lf 8412724220483030745172) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 7969732107153134878732) (lf 7315693613) (lf 7315693613)) (lf 3506533))) (node (node (node (lf 13221666949) (lf 13691347020) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 125356540198966) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400518164) (lf 1130517865075179532) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 206716307144792) (lf 909828291610361904) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187977) (lf 10201137176) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1130514568150859812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 119309428007061) (lf 8412535047308448284716) (lf 119309428007061) (lf 119309428007061)) (node (lf 1663171) (lf 116555346772040) (lf 1663171) (lf 1663171)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363)) (lf 3522881)) (node (node (lf 3422871587) (lf 1008906378532012084) (lf 3422871587) (lf 3422871587)) (node (lf 121510062301387) (lf 9150621008329054142554) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958097) (lf 882806691967041556) (lf 1958097) (lf 1958097)) (lf 3359091))) (node (node (node (lf 10201669764) (lf 981890281211904064) (lf 10201669764) (lf 10201669764)) (node (lf 7449468967) (lf 9150503894947532996662) (lf 7449468967) (lf 7449468967)) (node (lf 14967054487) (lf 134702523645972) (lf 14967054487) (lf 14967054487)) (node (lf 2056413) (lf 972888582535184458) (lf 2056413) (lf 2056413))) (node (node (lf 14161191059) (lf 918817891968155672) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897432) (lf 126459138850916) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810645) (lf 1103496269055787046) (lf 1810645) (lf 1810645)) (lf 3211543)) (node (node (lf 1548443) (lf 7527136367765052981292) (lf 1548443) (lf 1548443)) (node (lf 117111747289283) (lf 136347495776328) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099004218327990436) (lf 1130525566220091472) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178833)) (node (node (lf 6778429477) (lf 918839882200645684) (lf 6778429477) (lf 6778429477)) (node (lf 7449862223) (lf 137999716098084) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1071957876451164182) (lf 811091) (lf 811091)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 1144026463994478644) (lf 2617548809) (lf 2617548809)) (node (lf 14027448525) (lf 138001058430984) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 936849888569327652) (lf 2007157) (lf 2007157))) (node (node (lf 13758734477) (lf 139646433312779) (lf 13758734477) (lf 13758734477)) (node (lf 12953460911) (lf 112163071557696) (lf 12953460911) (lf 12953460911)) (node (lf 12691900403601361141784) (lf 1103503964563554326) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 17249067233)) (node (node (lf 10256632912558071889926) (lf 981868288764755992) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864796144030826654) (lf 9150503900445091135552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202699612367) (lf 1130507971886301232) (lf 140202699612367) (lf 140202699612367)) (lf 3522857)) (node (node (lf 6375858207) (lf 8043735273822407524396) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 9150611993433217990732) (lf 48933703852041) (lf 48933703852041)) (node (lf 59930564976683) (lf 909828288926007304) (lf 59930564976683) (lf 59930564976683)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 136348770959412) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1117015860944044084) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 1103472078054785036) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 1071957877524906022) (lf 2040055) (lf 2040055))) (node (node (lf 927837191354318986) (lf 954846689523826712) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1499191) (lf 16643981384) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1103473179177041956) (lf 52232909840411) (lf 52232909840411)) (lf 3416479)) (node (node (lf 84122774184073) (lf 981879282806980652) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559295) (lf 1035933474525855808) (lf 17248559295) (lf 17248559295)) (node (lf 15101305041) (lf 138002669437008) (lf 15101305041) (lf 15101305041)) (lf 3522869)) (node (node (lf 1581209) (lf 1026915280154820652) (lf 1581209) (lf 1581209)) (node (lf 981897982089117834) (lf 1026937270387376212) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 828759097855049740) (lf 69826438324303) (lf 69826438324303)) (lf 3424615))) (node (node (node (lf 319495) (lf 14630871130) (lf 319495) (lf 319495)) (node (lf 846773498580123788) (lf 139650191573046) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510599237781) (lf 1130534357749841932) (lf 121510599237781) (lf 121510599237781)) (node (lf 16711884985) (lf 8781623053369664536624) (lf 16711884985) (lf 16711884985))) (node (node (lf 1712273) (lf 123155503644696) (lf 1712273) (lf 1712273)) (node (lf 105015642742935) (lf 139652204838996) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869901) (lf 1103512761596231716) (lf 6241869901) (lf 6241869901)) (lf 3162383)) (node (node (lf 7969822186296669536392) (lf 105564659515436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15235375299) (lf 1117012562409111624) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 1103500669115629636) (lf 55531981545509) (lf 55531981545509)) (lf 3227973)) (node (node (lf 15235063971) (lf 12885426228) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 9372063002007264231514) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105521) (lf 8191048005539336503318) (lf 2105521) (lf 2105521)) (lf 3375481))) (node (node (node (lf 221195) (lf 981896878281670732) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 8412670160794827784246) (lf 12819243183) (lf 12819243183)) (node (lf 1728663) (lf 1130514567077117972) (lf 1728663) (lf 1728663)) (node (lf 2105533) (lf 1071971072872398928) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 83569997840408) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780440) (lf 136354877866086) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825498701855) (lf 1130525563401519142) (lf 69825498701855) (lf 69825498701855)) (lf 3326231)) (node (node (lf 12684845197) (lf 8412580083304722071596) (lf 12684845197) (lf 12684845197)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 1612353544697692198) (lf 1130525566756962392) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3342673)) (node (node (lf 94569074278532) (lf 1035933474257109044) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 138004682154094) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 855785094605422618) (lf 2023669) (lf 2023669)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 1335435) (lf 1335435)) (node (lf 162730942431240) (lf 1035944469373550644) (lf 162730942431240) (lf 162730942431240)) (node (lf 14027432081) (lf 1130511267736879112) (lf 14027432081) (lf 14027432081)) (node (lf 958517) (lf 7969903257133114802212) (lf 958517) (lf 958517))) (node (node (lf 385055) (lf 774702703623634968) (lf 385055) (lf 385055)) (node (lf 12953460881) (lf 125357211287616) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 1130494776270176282) (lf 16711950553) (lf 16711950553)) (lf 17249018049)) (node (node (lf 10268893331) (lf 9150593950447406153752) (lf 10268893331) (lf 10268893331)) (node (lf 9371810785588483047582) (lf 954868681233039424) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161129118) (lf 1103500667773452336) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260715)) (node (node (lf 1826975) (lf 9150539918246993887276) (lf 1826975) (lf 1826975)) (node (lf 50033081294923) (lf 1144026463994724428) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288176133265261609034) (lf 1071957875511640072) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 12214951990) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1144040757645852724) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 1130500272888872972) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 855785095679164458) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957261) (lf 819738699897421848) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 123158993305676) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584816600607743361050) (lf 1103478676735262756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3383707)) (node (node (lf 12416393367) (lf 94565113954348) (lf 12416393367) (lf 12416393367)) (node (lf 9445602264933595545776) (lf 954875276826345544) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191888) (lf 134705074077790) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211583)) (node (node (lf 1843393) (lf 9150620983040286703660) (lf 1843393) (lf 1843393)) (node (lf 42336231399437) (lf 1144030862041235540) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 6051207677487115059220) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391851))) (node (node (node (lf 1677860873) (lf 15435874315) (lf 1677860873) (lf 1677860873)) (node (lf 3288719403) (lf 1026920777310076982) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406036) (lf 1130488178797658132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007723) (lf 972881985465417790) (lf 1007723) (lf 1007723))) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 14630600794) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1130500274633703462) (lf 15101305051) (lf 15101305051)) (lf 3293455)) (node (node (lf 1270064574955216906) (lf 119858310889516) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 55530505183301) (lf 123152416637000) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134568224772871192612) (lf 1103496271471706186) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3162443)) (node (node (lf 12013887651) (lf 14630469684) (lf 12013887651) (lf 12013887651)) (node (lf 990904631520952460) (lf 9150621011627589025888) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958547) (lf 7969759134248457289750) (lf 958547) (lf 958547)) (lf 3473785))) (node (node (node (lf 1269899) (lf 981901273039798283) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 981884781439172662) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (node (lf 1153058959936684220) (lf 7969930296323065118788) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10182981044251920580612) (lf 8043699234030272217112) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548461) (lf 139654620758136) (lf 1548461) (lf 1548461)) (node (lf 12913288357932668928030) (lf 138001058709546) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3195163)) (node (node (lf 1810581) (lf 954857684640268332) (lf 1810581) (lf 1810581)) (node (lf 954875284410613892) (lf 9150539935839179931724) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007335) (lf 828743704423596040) (lf 15504007335) (lf 15504007335)) (lf 3424597)) (node (node (lf 1026915284114751620) (lf 119852807815220) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1827023) (lf 1130484879457419272) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 1071957876719599642) (lf 2007219) (lf 2007219)) (lf 3473791))))) (node (node (node (node (node (lf 155659) (lf 10201686040) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 139646433034292) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750395977) (lf 1130493675550572552) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 7969759141945038684196) (lf 2056419) (lf 2056419))) (node (node (lf 9887797105876965343236) (lf 1026940571136852058) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 9150593966940080570422) (lf 1450033) (lf 1450033)) (node (lf 48933972287513) (lf 134702523662358) (lf 48933972287513) (lf 48933972287513)) (lf 14093884496544902398014)) (node (node (lf 14295441557) (lf 8265096191712208519192) (lf 14295441557) (lf 14295441557)) (node (lf 11732696719070564040734) (lf 1116998268757803072) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114603743) (lf 1130517867088445482) (lf 17114603743) (lf 17114603743)) (lf 3211559)) (node (node (lf 990895282450497676) (lf 7822338316140471222316) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1695939) (lf 981896876067078220) (lf 1695939) (lf 1695939)) (node (lf 1892581) (lf 7969741112153366380552) (lf 1892581) (lf 1892581)) (lf 3359067))) (node (node (node (lf 873787397950750852) (lf 112155286732811) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 1035947767908483124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12470404363979179180050) (lf 1130522262853320712) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8523817079) (lf 7969786164642314584102) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 8486276976612030644248) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 13690830920) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930329) (lf 1130507970409906202) (lf 136904298930329) (lf 136904298930329)) (lf 3219847)) (node (node (lf 1253401) (lf 1143997876692402200) (lf 1253401) (lf 1253401)) (node (lf 21475369008) (lf 8486484164185122619456) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401457348696) (lf 134702926594110) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522861)) (node (node (lf 14966579351) (lf 981879283881033772) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 981901274113589332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 8191048000041778364428) (lf 7315742797) (lf 7315742797)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 12885426187) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 116560447045686) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 1103492968776024076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 8781623050071129653290) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187981) (lf 8412535036313332006936) (lf 1187981) (lf 1187981)) (node (lf 101717107957911) (lf 139651667968076) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1130507971080994852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326217)) (node (node (lf 14563877013) (lf 7822239236948668891180) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 1144026463994478664) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1130517868430622782) (lf 15504023779) (lf 15504023779)) (lf 3375425)) (node (node (lf 2617548835) (lf 12214255668) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947140) (lf 1026940568922259546) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 7969732111551181389844) (lf 17114718383) (lf 17114718383)) (lf 3285391))) (node (node (node (lf 83572548509828) (lf 16644137080) (lf 83572548509828) (lf 83572548509828)) (node (lf 4228243499) (lf 8265060179407863906358) (lf 4228243499) (lf 4228243499)) (node (lf 1777875) (lf 1130496974890811412) (lf 1777875) (lf 1777875)) (node (lf 893021) (lf 999906881764573252) (lf 893021) (lf 893021))) (node (node (lf 10134659219) (lf 8265006119719660945432) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 15033253984) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 1130507971215212582) (lf 15101305037) (lf 15101305037)) (lf 3277077)) (node (node (lf 981871590588432522) (lf 136350985551916) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681079912863791333380) (lf 126450951569480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789605) (lf 1130534361910591562) (lf 15369789605) (lf 15369789605)) (lf 3391821)) (node (node (lf 55528894275619) (lf 16643981364) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449747535) (lf 1144040757645885542) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 936849887629803542) (lf 1007715) (lf 1007715)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 94567328546860) (lf 548899) (lf 548899)) (node (lf 126456052375714) (lf 1026932871938015284) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396644407632502292496) (lf 1103478674856214536) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859763) (lf 7969786163542802956324) (lf 1859763) (lf 1859763))) (node (node (lf 112711552868493) (lf 1026943869671735392) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477585) (lf 1035927976967716918) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769369) (lf 1103496267982045206) (lf 66526963769369) (lf 66526963769369)) (lf 9445881521099733975230)) (node (node (lf 1237015) (lf 9371900836136794882072) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 8265060184905422045248) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 1130534359763107882) (lf 14967070927) (lf 14967070927)) (lf 3408169)) (node (node (lf 6375596059) (lf 918828889097732140) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 1008918473831350348) (lf 48933703852101) (lf 48933703852101)) (node (lf 16644882660) (lf 7969786148149640167432) (lf 16644882660) (lf 16644882660)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 125351036878859) (lf 4630585349) (lf 4630585349)) (node (lf 95668988559498) (lf 1026943867054456884) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 1103463281961631756) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 936849888703545382) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433759) (lf 10200973336) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703188) (lf 15301640264) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52233044189211) (lf 1130522264061280282) (lf 52233044189211) (lf 52233044189211)) (lf 3285391)) (node (node (lf 48929945329673) (lf 94562832252972) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575609) (lf 9150593972437638709312) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 134703731900490) (lf 15101321433) (lf 15101321433)) (lf 3424565)) (node (node (lf 1843359) (lf 1008900881645305900) (lf 1843359) (lf 1843359)) (node (lf 8043708269824413548682) (lf 1008922871877861460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 828753600296828940) (lf 7315497005) (lf 7315497005)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 14227767307) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 126456051843126) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 1103500665357533196) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130777) (lf 972878686393663536) (lf 16712130777) (lf 16712130777))) (node (node (lf 11879456905) (lf 112160387203096) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1103496268921569316) (lf 1810525) (lf 1810525)) (lf 3260685)) (node (node (lf 12416393353) (lf 819749697295401004) (lf 12416393353) (lf 12416393353)) (node (lf 1728707) (lf 1117009263874179144) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 1130534361105285182) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 11208532131) (lf 1026920777309929524) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 9371981937213971415130) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958065) (lf 936849887495585812) (lf 1958065) (lf 1958065)) (lf 3391859))) (node (node (node (lf 10201727113) (lf 112159514787912) (lf 10201727113) (lf 10201727113)) (node (lf 7449600047) (lf 9371864823832450269238) (lf 7449600047) (lf 7449600047)) (node (lf 2023641) (lf 138001058529300) (lf 2023641) (lf 2023641)) (node (lf 2056381) (lf 999910180299456586) (lf 2056381) (lf 2056381))) (node (node (lf 10403111059) (lf 954846689523990552) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 15301689444) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810637) (lf 1130517866820010022) (lf 1810637) (lf 1810637)) (lf 3227927)) (node (node (lf 1810587) (lf 7822284272944942678060) (lf 1810587) (lf 1810587)) (node (lf 125907840311491) (lf 139646433312840) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1103512764549021776) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 55528894341157) (lf 954868679756480564) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448523) (lf 138000521404464) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 8191210135125922136086) (lf 811059) (lf 811059)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 918828891312324652) (lf 1335429) (lf 1335429)) (node (lf 3288653833) (lf 981901273039798324) (lf 3288653833) (lf 3288653833)) (node (lf 15101206735) (lf 1103486371437723656) (lf 15101206735) (lf 15101206735)) (node (lf 991349) (lf 972878685588357156) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 774702702281457688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 116561118134336) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 1130525562327777302) (lf 15101272277) (lf 15101272277)) (lf 17249067201)) (node (node (lf 10256632915856673923078) (lf 8412724187497681911832) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1144019871287656622) (lf 8043735284817523802176) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202699612319) (lf 1103489672657010736) (lf 140202699612319) (lf 140202699612319)) (lf 3162411)) (node (node (lf 1302683) (lf 8265096202707324796972) (lf 1302683) (lf 1302683)) (node (lf 1477229061658452036) (lf 9371972922318135263308) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 61030076801067) (lf 936849886690279432) (lf 61030076801067) (lf 61030076801067)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 139646432870411) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416811) (lf 1144037459110920244) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698569875) (lf 1130493675819008012) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 7231979452087373643814) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1008889885857579032) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 17046683720) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961290) (lf 1130494776941264932) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3449251)) (node (node (lf 101715094462613) (lf 1008900880973856812) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526449) (lf 9150620994035402981440) (lf 12953526449) (lf 12953526449)) (node (lf 15101272273) (lf 134704671424600) (lf 15101272273) (lf 15101272273)) (lf 3359031)) (node (node (lf 1843353) (lf 9150611975841031946284) (lf 1843353) (lf 1843353)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 855785093665898508) (lf 69826438291535) (lf 69826438291535)) (lf 3457383))) (node (node (node (lf 1122313) (lf 15033524320) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 8412580088802280210486) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307415701) (lf 1103464382010146836) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854497302812229816) (lf 882809992917844030) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14027202705) (lf 125354526933016) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 123159932829786) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321749) (lf 1130534359360454692) (lf 6510321749) (lf 6510321749)) (lf 3211535)) (node (node (lf 1269787) (lf 11543314476) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1144034160575987784) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 1103503967650562116) (lf 59930162274341) (lf 59930162274341)) (lf 3342661)) (node (node (lf 11476983971) (lf 589876) (lf 11476983971) (lf 11476983971)) (node (lf 990906280989769924) (lf 1026943867457142880) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1712305) (lf 828752501456273430) (lf 1712305) (lf 1712305)) (lf 3408249))) (node (node (node (lf 352267) (lf 1008918476045942860) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 8486457137089800208438) (lf 16040468655) (lf 16040468655)) (node (lf 2023647) (lf 1130525562193559572) (lf 2023647) (lf 2023647)) (node (lf 2007261) (lf 999917876880851032) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 1116976278525247512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 139653412798566) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825364451407) (lf 1130534359494672422) (lf 69825364451407) (lf 69825364451407)) (lf 3408153)) (node (node (lf 14832328845) (lf 8486367059599694495788) (lf 14832328845) (lf 14832328845)) (node (lf 125907840311429) (lf 8412670172889455689804) (lf 125907840311429) (lf 125907840311429)) (node (lf 1612353545167495206) (lf 1103512765085892696) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3277139)) (node (node (lf 125355869642914) (lf 1116998268757737524) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695947) (lf 1103458883646619656) (lf 1695947) (lf 1695947)) (node (lf 2056437) (lf 936849887898239002) (lf 2056437) (lf 2056437)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 425995) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1117009263874179124) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 1130514566271811592) (lf 15101206673) (lf 15101206673)) (node (lf 2040053) (lf 7969930278730879074340) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 7527046284777389129752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 126456722931776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272217) (lf 1130496975293464602) (lf 15101272217) (lf 15101272217)) (lf 2105569)) (node (node (lf 12282175639) (lf 8486529178191163850776) (lf 12282175639) (lf 12282175639)) (node (lf 1144019320927797406) (lf 9150539929242110165056) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843297) (lf 1130522265537675312) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 10671579287) (lf 9371900847131911159852) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 9372062994310682837068) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 7969876220142187741192) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 864791188308672523) (lf 10000343173) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 139646433312820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51133264076869) (lf 134702523580428) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023655) (lf 972878685991010346) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 7527091320773662916632) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161687) (lf 125358016593996) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510733373595) (lf 1130500274499485732) (lf 121510733373595) (lf 121510733373595)) (lf 3178761)) (node (node (lf 14563877015) (lf 1116987273641361452) (lf 14563877015) (lf 14563877015)) (node (lf 1597507) (lf 1008918473160097864) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 138003608961118) (lf 1859683) (lf 1859683)) (lf 3244351)) (node (node (lf 12953264273) (lf 9371981911925203976236) (lf 12953264273) (lf 12953264273)) (node (lf 59928551710733) (lf 9372062998708729348180) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718439) (lf 828744804740546580) (lf 17114718439) (lf 17114718439)) (lf 3441003))) (node (node (node (lf 40133852274697) (lf 15436177510) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719399) (lf 100062672257078) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 1103472078591655956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007707) (lf 999903583229689918) (lf 1007707) (lf 1007707))) (node (node (lf 5570207763) (lf 139648178307096) (lf 5570207763) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 136354072559706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 101166210785318) (lf 14832853205) (lf 14832853205)) (lf 3326223)) (node (node (lf 10404368998033136959498) (lf 123156845821996) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042054213) (lf 1117015860944044104) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 1130517869235929162) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3195211)) (node (node (lf 15235113123) (lf 15033172020) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989720716) (lf 1117015860944126048) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1007735) (lf 828759098526138390) (lf 1007735) (lf 1007735)) (lf 3506553))) (node (node (node (lf 1400971) (lf 981901276328181844) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 9150566945342316298294) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 1130494776001740822) (lf 53332287332425) (lf 53332287332425)) (lf 2089087)) (node (node (lf 10182981059645284720644) (lf 8265060162915189489688) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564735) (lf 954868679756546112) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577569822) (lf 1130507971483648042) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244315)) (node (node (lf 1548429) (lf 1008900880974020652) (lf 1548429) (lf 1548429)) (node (lf 1026932878448541828) (lf 9371900864724097204300) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958119) (lf 828744803935240200) (lf 1958119) (lf 1958119)) (lf 3473749)) (node (node (lf 125355869642884) (lf 123151745351732) (lf 125355869642884) (lf 125355869642884)) (node (lf 1958095) (lf 1103464381204840456) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 8191210137324945391642) (lf 2056439) (lf 2056439)) (lf 3506559))))) (node (node (node (node (node (lf 286731) (lf 981868290979348504) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 954875276826345524) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750363153) (lf 1103473177297993736) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056403) (lf 828759099465662500) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 1035947770391609434) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 8486529194683838267446) (lf 3288719405) (lf 3288719405)) (node (lf 66526426865689) (lf 138001058545686) (lf 66526426865689) (lf 66526426865689)) (lf 140203773386943)) (node (node (lf 117108257235077) (lf 8412670144302153367576) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691372703) (lf 1144019866924679232) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321375) (lf 1103500667370799146) (lf 15101321375) (lf 15101321375)) (lf 3227943)) (node (node (lf 1302559) (lf 8043699245025388494892) (lf 1302559) (lf 1302559)) (node (lf 1892547) (lf 9150566957436944203852) (lf 1892547) (lf 1892547)) (node (lf 16711999717) (lf 6494019600652427411464) (lf 16711999717) (lf 16711999717)) (lf 3391835))) (node (node (node (lf 872488965) (lf 112159514787892) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 119853881704500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745107) (lf 1130525561388253192) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 855785095410728998) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 9150359763266782461976) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 14227767368) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454554264) (lf 1130511268944838682) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3227907)) (node (node (lf 13745439023113) (lf 819749693805723692) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421873) (lf 981890278997311552) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315920) (lf 138001461477438) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873)) (node (node (lf 14966841503) (lf 9150566939844758159404) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385788735498) (lf 9150566961834990714964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 8781343810401557757964) (lf 7315742765) (lf 7315742765)) (lf 3424613))) (node (node (node (lf 13221601413) (lf 589835) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 119858981978166) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974708232082422267924) (lf 1130514566540247052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 206716307161204) (lf 855785096081817648) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11879456909) (lf 819738702179123224) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029609626) (lf 1103489671851704356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178765)) (node (node (lf 101715094446217) (lf 8043600165833586163756) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161584323) (lf 1026937269984591944) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1103500668712976446) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 2885984291) (lf 918834384642424884) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114897932) (lf 9371972930014716657754) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144045712428351662) (lf 828753600833699860) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3309935))) (node (node (node (lf 83572548509828) (lf 17046683659) (lf 83572548509828) (lf 83572548509828)) (node (lf 7449468971) (lf 8412634131997808754742) (lf 7449468971) (lf 7449468971)) (node (lf 1827033) (lf 1103478675661520916) (lf 1827033) (lf 1827033)) (node (lf 1711434936395595868) (lf 1071964475802632260) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10403094675) (lf 8412580072309605793816) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297241) (lf 136354475212896) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843421) (lf 1103489671985922086) (lf 1843421) (lf 1843421)) (lf 3326229)) (node (node (lf 1269909) (lf 139649520484396) (lf 1269909) (lf 1269909)) (node (lf 97926681115941660810297348) (lf 1117019159478976584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909316706469) (lf 1103500669920936016) (lf 125909316706469) (lf 125909316706469)) (lf 3457357)) (node (node (lf 3557138469) (lf 17046683700) (lf 3557138469) (lf 3557138469)) (node (lf 6375989323) (lf 1144050653250650218) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 972878684648833046) (lf 1007699) (lf 1007699)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052433063) (lf 112157300195380) (lf 126456052433063) (lf 126456052433063)) (node (lf 12396644407632502259728) (lf 1130500272620437512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 855785095276511268) (lf 1728691) (lf 1728691))) (node (node (lf 11610988677) (lf 1117015862219309152) (lf 11610988677) (lf 11610988677)) (node (lf 11215908654132681342992) (lf 9371981917422762115126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 1130517865746268182) (lf 66526426767385) (lf 66526426767385)) (lf 17249067257)) (node (node (lf 84022336846697872777953286) (lf 8412697165899917639704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833775) (lf 8412634137495366893632) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587355) (lf 134702523875376) (lf 17114587355) (lf 17114587355)) (lf 3424553)) (node (node (lf 4228112407) (lf 9150503889449974857772) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 9150593979034708475980) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030211084363) (lf 855785093397463048) (lf 61030211084363) (lf 61030211084363)) (lf 3211615))) (node (node (node (lf 1409392645) (lf 125353654517812) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1035951066443415604) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 1130485979237498892) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 972878685722574886) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 83567715975192) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 15435874376) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133398278219) (lf 1130525562596212762) (lf 51133398278219) (lf 51133398278219)) (lf 3293443)) (node (node (lf 1261056275853246472) (lf 918828887084269612) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 141300197744825) (lf 1026926275271098432) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321425) (lf 138002266783818) (lf 15101321425) (lf 15101321425)) (lf 3473717)) (node (node (lf 15100797081) (lf 9150593961442522431532) (lf 15100797081) (lf 15100797081)) (node (lf 927853687049044106) (lf 9150593983432754987092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999)) (lf 3359079))) (node (node (node (lf 73735) (lf 14228217940) (lf 73735) (lf 73735)) (node (lf 846773498580123812) (lf 12214681654) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 117112149942421) (lf 1103503963892465676) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018073) (lf 1071957878195994672) (lf 17249018073) (lf 17249018073))) (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 14227947604) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321755) (lf 1103500666968145956) (lf 6510321755) (lf 6510321755)) (lf 3293453)) (node (node (lf 14563877001) (lf 9150404810258172526636) (lf 14563877001) (lf 14563877001)) (node (lf 1859779) (lf 1144030862041055304) (lf 1859779) (lf 1859779)) (node (lf 1035953273856082082) (lf 1103492972534120516) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178821)) (node (node (lf 11476967587) (lf 1035927976698888244) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1117012562409242714) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 972878684514615316) (lf 16040730801) (lf 16040730801)) (lf 3506547))) (node (node (node (lf 1138699) (lf 954875280517398604) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 8043735279319965663286) (lf 11879702699) (lf 11879702699)) (node (lf 1777815) (lf 1130507970007253012) (lf 1777815) (lf 1777815)) (node (lf 2105589) (lf 972891881070067792) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 1008889885857742872) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780440) (lf 136354743648356) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 1103500667102363686) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 10403094669) (lf 8043645201829859950636) (lf 10403094669) (lf 10403094669)) (node (lf 125908377182403) (lf 1144050653250650184) (lf 125908377182403) (lf 125908377182403)) (node (lf 1612353545167495266) (lf 1130534362313244752) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3244369)) (node (node (lf 125905692565667) (lf 981890277923356724) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712335) (lf 138001863581764) (lf 1712335) (lf 1712335)) (node (lf 679987) (lf 7969732114849716273178) (lf 679987) (lf 679987)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 981879286095626284) (lf 1597573) (lf 1597573)) (node (lf 3288637449) (lf 1008922871206674484) (lf 3288637449) (lf 3288637449)) (node (lf 15101206733) (lf 1130507969201946632) (lf 15101206733) (lf 15101206733)) (node (lf 958565) (lf 1071957877390688292) (lf 958565) (lf 958565))) (node (node (lf 253969) (lf 94568200896536) (lf 253969) (lf 253969)) (node (lf 12953460909) (lf 119859653066816) (lf 12953460909) (lf 12953460909)) (node (lf 16711885013) (lf 1130534358420930582) (lf 16711885013) (lf 16711885013)) (lf 2105593)) (node (node (lf 10256632915856606773254) (lf 8486511163792654336024) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019871287656606) (lf 8265096213702441074752) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 17114587343) (lf 1130514568956166192) (lf 17114587343) (lf 17114587343)) (lf 3195179)) (node (node (lf 1302679) (lf 8412670155297269645356) (lf 1302679) (lf 1302679)) (node (lf 12101460473106039078920) (lf 1035940071595622476) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61030076604459) (lf 972878683709308936) (lf 61030076604459) (lf 61030076604459)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 12214255623) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 1117018059967332404) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1130494775330652172) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 8781623047872106397734) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 1026904284635496472) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680279) (lf 116561923440716) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961242) (lf 1103475378200330276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3514795)) (node (node (lf 119307280507029) (lf 1026915279751774252) (lf 119307280507029) (lf 119307280507029)) (node (lf 17248559289) (lf 1116998268758081600) (lf 17248559289) (lf 17248559289)) (node (lf 17248821465) (lf 118759604838488) (lf 17248821465) (lf 17248821465)) (lf 3424567)) (node (node (lf 1581201) (lf 9371972904725949218860) (lf 1581201) (lf 1581201)) (node (lf 44535388921925) (lf 9371972926716181774420) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 972878683977744396) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539303))) (node (node (node (lf 1677795333) (lf 15301640203) (lf 1677795333) (lf 1677795333)) (node (lf 846773498580074636) (lf 954863182198407222) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510330671253) (lf 1130485979774369812) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 909831590682116158) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 125358956118106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 1130496976098770982) (lf 6510321741) (lf 6510321741)) (lf 3244303)) (node (node (lf 1270031589404983306) (lf 112161729380396) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 55531042021443) (lf 1026943867054456904) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604257418382426180) (lf 1130525565414785092) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457353)) (node (node (lf 12013854883) (lf 13690830900) (lf 12013854883) (lf 12013854883)) (node (lf 936861435992506508) (lf 9150612004428334268512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248690353) (lf 7969732112650693017622) (lf 17248690353) (lf 17248690353)) (lf 3424633))) (node (node (node (lf 614411) (lf 112159515033676) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 9150539923744552026166) (lf 11745452199) (lf 11745452199)) (node (lf 1826967) (lf 1130534358286712852) (lf 1826967) (lf 1826967)) (node (lf 2007229) (lf 1071975470918910040) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 1143997876692123672) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 16643981418) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 1130500274902138922) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490073)) (node (node (lf 1220749) (lf 864785693569187884) (lf 1220749) (lf 1220749)) (node (lf 125908377182341) (lf 8486457149184428113996) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 1130534362850115672) (lf 16040911075) (lf 16040911075)) (lf 3375445)) (node (node (lf 1026915284114751620) (lf 112155286896692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 1130480481410842632) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 972878684917268506) (lf 2007267) (lf 2007267)) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 1138740) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 1144030862041055284) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322190992) (lf 1103496267042521096) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007269) (lf 8781623046772594769956) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 7822194189957278826520) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 12885770304) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 1130500273828397082) (lf 16711884953) (lf 16711884953)) (lf 2105537)) (node (node (lf 12282159251) (lf 1026904285038542872) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 9371900858127027437632) (lf 1581121) (lf 1581121)) (node (lf 53332690051161) (lf 1130525564072607792) (lf 53332690051161) (lf 53332690051161)) (lf 3391789)) (node (node (lf 12819095707) (lf 8265123224305089069100) (lf 12819095707) (lf 12819095707)) (node (lf 58829979639883) (lf 8265123246295321624660) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288167125515646877738) (lf 8781623031379431981064) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 1026920777309929483) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 105565330604086) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076821) (lf 138001058463756) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 1071957877793341482) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 7822239225953552613400) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 126457528238156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 134702523777060) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 119309428007063) (lf 1144008871808237612) (lf 119309428007063) (lf 119309428007063)) (node (lf 5033730115) (lf 1026932871938015304) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 134706147819630) (lf 6913040483) (lf 6913040483)) (lf 3277119)) (node (node (lf 15101075609) (lf 1116987273641803820) (lf 15101075609) (lf 15101075609)) (node (lf 51132727140421) (lf 8486511200076538052698) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911055) (lf 6125057704176870785044) (lf 16040911055) (lf 16040911055)) (lf 3457387))) (node (node (node (lf 4899086345) (lf 868363) (lf 4899086345) (lf 4899086345)) (node (lf 4228259887) (lf 1116992771199664182) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 1130493676355878932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 1071961177267748926) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 864774696171208728) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 139652607492186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 134702523793446) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 10671579283) (lf 125355869110316) (lf 10671579283) (lf 10671579283)) (node (lf 55531042086981) (lf 1144037459110920264) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1103500669518282826) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260747)) (node (node (lf 8338730055520019054755) (lf 15301640244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 9372063005305799114848) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 7969786155846221561878) (lf 974947) (lf 974947)) (lf 3539321))) (node (node (node (lf 1663115) (lf 1144030862041055243) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 9371927874227233570870) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 1130496975025029142) (lf 66526963769429) (lf 66526963769429)) (lf 69826438225983)) (node (node (lf 10268876947) (lf 8412634115505134338072) (lf 10268876947) (lf 10268876947)) (node (lf 69823350956087) (lf 981890277923422272) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321435) (lf 1103489672254357546) (lf 15101321435) (lf 15101321435)) (lf 3277083)) (node (node (lf 1810573) (lf 94565114118188) (lf 1810573) (lf 1810573)) (node (lf 1026937276495052932) (lf 8265123241897275113548) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 828752500516749320) (lf 16040911015) (lf 16040911015)) (lf 3490133)) (node (node (lf 1368103) (lf 125351037042740) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 1130485978969063432) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 828753601907441700) (lf 2023651) (lf 2023651)) (lf 3539327))))) (node (node (node (node (node (lf 286739) (lf 1143997876691730443) (lf 286739) (lf 286739)) (node (lf 100067236438178) (lf 981896874993221684) (lf 100067236438178) (lf 100067236438178)) (node (lf 101553310987325458780586000) (lf 1130494775062216712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 7231916400593078714404) (lf 2056371) (lf 2056371))) (node (node (lf 11611021453) (lf 1144034160575987719) (lf 11611021453) (lf 11611021453)) (node (lf 4362477613) (lf 1026920777712959542) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769417) (lf 1130507970141470742) (lf 66526963769417) (lf 66526963769417)) (lf 9445881521099734106334)) (node (node (lf 14295408773) (lf 954846691000483864) (lf 14295408773) (lf 14295408773)) (node (lf 140200686117047) (lf 7822338327135587500096) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862863) (lf 1130522265135022122) (lf 140202833862863) (lf 140202833862863)) (lf 3260711)) (node (node (lf 2080595991) (lf 8265060173910305767468) (lf 2080595991) (lf 2080595991)) (node (lf 1892559) (lf 9371927886321861476428) (lf 1892559) (lf 1892559)) (node (lf 2040039) (lf 828755799051681800) (lf 2040039) (lf 2040039)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 119856096297012) (lf 1409359877) (lf 1409359877)) (node (lf 95669055742090) (lf 1117012562409111604) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698586323) (lf 1103512759717183496) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 882806693175001126) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 9371720692151699734552) (lf 1433739) (lf 1433739)) (node (lf 100067571941522) (lf 14630469704) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794139) (lf 1130514567479771162) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 48929945346069) (lf 11543150636) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575613) (lf 9150566950839874437184) (lf 12953575613) (lf 12953575613)) (node (lf 1585320401323098192) (lf 134703329247300) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375413)) (node (node (lf 1302681) (lf 9371927868729675431980) (lf 1302681) (lf 1302681)) (node (lf 113813212455107) (lf 9371927890719907987540) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693645) (lf 828752500785184780) (lf 7315693645) (lf 7315693645)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 13690830859) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726246480931749908) (lf 1103496267310956556) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 882806693846089776) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026940557) (lf 105563317338136) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224362949183415074970) (lf 1103492970386636836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195149)) (node (node (lf 119307280490633) (lf 8264961094718503436332) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235326147) (lf 1035944469373550664) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1130522266477199422) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 2886000675) (lf 954863182198259764) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 1035947768177016922) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105583) (lf 828759098391920660) (lf 2105583) (lf 2105583)) (lf 3482023))) (node (node (node (lf 9664798852) (lf 17046790270) (lf 9664798852) (lf 9664798852)) (node (lf 4228243495) (lf 918834386655871030) (lf 4228243495) (lf 4228243495)) (node (lf 16577716441) (lf 1130500273425743892) (lf 16577716441) (lf 16577716441)) (node (lf 2105595) (lf 936859785516154954) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 864774698452910104) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184537) (lf 139653010145376) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832804045) (lf 1130514568285077542) (lf 14832804045) (lf 14832804045)) (lf 3162391)) (node (node (lf 1269901) (lf 864785691287486508) (lf 1269901) (lf 1269901)) (node (lf 97926681115943860034904068) (lf 1144040757645852744) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369543845) (lf 1130522267685158992) (lf 15369543845) (lf 15369543845)) (lf 3490125)) (node (node (lf 6778363941) (lf 105557948629044) (lf 6778363941) (lf 6778363941)) (node (lf 7449731147) (lf 134699302215688) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 999900282413105174) (lf 1007667) (lf 1007667)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 11543085067) (lf 1138821) (lf 1138821)) (node (lf 3288653861) (lf 1117004865827602484) (lf 3288653861) (lf 3288653861)) (node (lf 123709085573325) (lf 134702523547656) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056518695862450) (lf 882806693040783396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13758472325) (lf 1144039658134208523) (lf 13758472325) (lf 13758472325)) (node (lf 11879702701) (lf 12885491776) (lf 11879702701) (lf 11879702701)) (node (lf 12691792317210304249880) (lf 1103500666028621846) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 2105599)) (node (node (lf 10256524826167014998022) (lf 8486484142194890063896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200551833759) (lf 918839884214009920) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070879) (lf 138001058758704) (lf 14967070879) (lf 14967070879)) (lf 3457321)) (node (node (lf 6375596055) (lf 9371864818334892130348) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 1026932872340865100) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 882806691161735176) (lf 61030211084331) (lf 61030211084331)) (lf 3244383))) (node (node (node (lf 2483134469) (lf 9329000500) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 123152416636980) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 1130488178260787212) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 999900283486847014) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695919) (lf 918817891967991832) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 868424) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909905947) (lf 1130534358689366042) (lf 52232909905947) (lf 52232909905947)) (lf 3318163)) (node (node (lf 10268893333) (lf 954857684640104492) (lf 10268893333) (lf 10268893333)) (node (lf 12953575601) (lf 9371972915721065496640) (lf 12953575601) (lf 12953575601)) (node (lf 17248821471) (lf 134704134553680) (lf 17248821471) (lf 17248821471)) (lf 3506485)) (node (node (lf 1253521) (lf 9371954890327439704108) (lf 1253521) (lf 1253521)) (node (lf 981897982156300426) (lf 9371954912317672259668) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 7453250294686092181516) (lf 69826438324327) (lf 69826438324327)) (lf 3408231))) (node (node (node (lf 188423) (lf 14630469643) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 136351656640566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 1130525561656688652) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303956054201) (lf 7969849220534656024624) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1450129) (lf 119856968712216) (lf 1450129) (lf 1450129)) (node (lf 105015642841239) (lf 136353669906516) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869909) (lf 1130525563267301412) (lf 6241869909) (lf 6241869909)) (lf 3326221)) (node (node (lf 14564139161) (lf 9371765739143089799212) (lf 14564139161) (lf 14564139161)) (node (lf 14161633475) (lf 119853881704520) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1103496271069052996) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 12013838499) (lf 1116992771199516724) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 1144034160576118874) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105553) (lf 7010456384819777716246) (lf 2105553) (lf 2105553)) (lf 3252619))) (node (node (node (lf 106507) (lf 981896874993221643) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 8265096208204882935862) (lf 11879702695) (lf 11879702695)) (node (lf 1827027) (lf 1103489670777962516) (lf 1827027) (lf 1827027)) (node (lf 2105565) (lf 999913478834339920) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 1026904284635660312) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 139653278580836) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825498701915) (lf 1130522264866586662) (lf 69825498701915) (lf 69825498701915)) (lf 3293463)) (node (node (lf 12684845205) (lf 8265006130714777223212) (lf 12684845205) (lf 12684845205)) (node (lf 125908377247941) (lf 8043735291414593568844) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219110) (lf 1103503968992739416) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260753)) (node (node (lf 125905692565637) (lf 1026926274868150324) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966989007) (lf 138002266234954) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 828753601236353050) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 94567328989228) (lf 1204363) (lf 1204363)) (node (lf 162730942447652) (lf 1026937269984591924) (lf 162730942447652) (lf 162730942447652)) (node (lf 123709085556881) (lf 1103489669972656136) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 7969849213937586257956) (lf 958549) (lf 958549))) (node (node (lf 647185) (lf 7084324427007554584600) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 123158187999296) (lf 11879686289) (lf 11879686289)) (node (lf 14564368537) (lf 1130493676758532122) (lf 14564368537) (lf 14564368537)) (lf 17249018081)) (node (node (lf 100615582834835) (lf 1008889886529028120) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019871287591070) (lf 8412670166292385923136) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17114587295) (lf 1130517867491098672) (lf 17114587295) (lf 17114587295)) (lf 3244331)) (node (node (lf 1564831) (lf 954857686116761644) (lf 1564831) (lf 1564831)) (node (lf 1663051) (lf 1117004865827848268) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 999900281473581064) (lf 58830516477995) (lf 58830516477995)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 1144039658134208564) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 1130496974353940492) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089207) (lf 828759099868315690) (lf 2089207) (lf 2089207))) (node (node (lf 3288473613) (lf 100065759117336) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 119860458373196) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357895706) (lf 1130496975964553252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3547567)) (node (node (lf 10268893321) (lf 1035922479140732972) (lf 10268893321) (lf 10268893321)) (node (lf 17248559281) (lf 9372062987713613070400) (lf 17248559281) (lf 17248559281)) (node (lf 17248821457) (lf 138003206307928) (lf 17248821457) (lf 17248821457)) (lf 3522871)) (node (node (lf 1843345) (lf 1035922479409578028) (lf 1843345) (lf 1843345)) (node (lf 44535388921869) (lf 9371981933915436531796) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538449985582) (lf 7453340366678639755276) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359083))) (node (node (node (lf 4899020805) (lf 15301959780) (lf 4899020805) (lf 4899020805)) (node (lf 1433647) (lf 1008906378532159542) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 1103466581033435156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040507) (lf 936853188446388286) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 10201415704) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 126458467762266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 1103478676869480486) (lf 6241820749) (lf 6241820749)) (lf 3260687)) (node (node (lf 10404368998033136959498) (lf 116559775957036) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734412161093) (lf 1035951066443415624) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382426148) (lf 1103512763743715396) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490121)) (node (node (lf 15235080355) (lf 14227767348) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989769868) (lf 9371972933313251541088) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753461969072) (lf 828753600967917590) (lf 140753461969072) (lf 140753461969072)) (lf 3449251))) (node (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 8412697182392592056374) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568621060246) (lf 1130488178931875862) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1810621) (lf 7674755369545411149892) (lf 1810621) (lf 1810621))) (node (node (lf 46732801155093) (lf 7822338305145354944536) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581245) (lf 17046683754) (lf 1581245) (lf 1581245)) (node (lf 105785658228184424664121374) (lf 134702523826218) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162395)) (node (node (lf 1548437) (lf 9150449846254446313516) (lf 1548437) (lf 1548437)) (node (lf 1026937276964839618) (lf 954875278302806092) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892579) (lf 1130534363252768862) (lf 1892579) (lf 1892579)) (lf 3391829)) (node (node (lf 125355399856260) (lf 116553870278708) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714443) (lf 1103463281693196296) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 999900282681540634) (lf 2007251) (lf 2007251)) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 105557411659787) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1008926169741606964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1130517864806744072) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 828755801064947750) (lf 2007253) (lf 2007253))) (node (node (lf 1302673) (lf 8043555118842196099096) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 136352327729216) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 134702523695130) (lf 136904298930389) (lf 136904298930389)) (lf 17248821441)) (node (node (lf 12282224791) (lf 9371972893730832941080) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 8265123235300205346880) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 1103512762401538096) (lf 53332690018385) (lf 53332690018385)) (lf 3440941)) (node (node (lf 14966579355) (lf 8412697176895033917484) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 8412697198885266473044) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176132714901618730) (lf 7010456379322219577356) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 1116992772475125814) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 12214403126) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 1130507969470382092) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023607) (lf 7969849217236121141290) (lf 2023607) (lf 2023607))) (node (node (lf 5436219409) (lf 8043600154838469885976) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 13691076684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 101166076616740) (lf 122610245001371) (lf 122610245001371)) (lf 3227913)) (node (node (lf 10268876937) (lf 100067101294636) (lf 10268876937) (lf 10268876937)) (node (lf 5570601027) (lf 112157300195400) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 138004682702958) (lf 7181475939) (lf 7181475939)) (lf 3309887)) (node (node (lf 1008911880251703440) (lf 1144008871808679980) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 59928820162629) (lf 9150593986731289870426) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 828752501322055700) (lf 16040911023) (lf 16040911023)) (lf 3506539))) (node (node (node (lf 4899151881) (lf 1138794) (lf 4899151881) (lf 4899151881)) (node (lf 7449485359) (lf 1144014369366540342) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834291348) (lf 1103473178103300116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 936856486981271620) (lf 2056411) (lf 2056411))) (node (node (lf 3422773267) (lf 7822284261949826400280) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 125359358771296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 101166210834470) (lf 1810651) (lf 1810651)) (lf 3195157)) (node (node (lf 14698143899) (lf 126455380754476) (lf 14698143899) (lf 14698143899)) (node (lf 55531042021381) (lf 125351439925320) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134604257418382180388) (lf 1130522267282505802) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3293515)) (node (node (lf 1351717) (lf 15435874356) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 9371981942711529554020) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 855785094336987158) (lf 974931) (lf 974931)) (lf 3187075))) (node (node (node (lf 1155085) (lf 1008926172627337306) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 8412724203990356328502) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 1103478675795738646) (lf 53332287332377) (lf 53332287332377)) (lf 14093884496544902529118)) (node (node (lf 117108257235091) (lf 8486421091800106762264) (lf 117108257235091) (lf 117108257235091)) (node (lf 11732417495893667069982) (lf 1008911876090298432) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862875) (lf 1130514568553513002) (lf 140202833862875) (lf 140202833862875)) (lf 3293467)) (node (node (lf 12684796045) (lf 1116987273641525292) (lf 12684796045) (lf 12684796045)) (node (lf 8412670172895966150788) (lf 8412697194487219961932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023655) (lf 7969732104954111623176) (lf 2023655) (lf 2023655)) (lf 3539285)) (node (node (lf 6912663591) (lf 126450682888244) (lf 6912663591) (lf 6912663591)) (node (lf 1712209) (lf 1130488177992351752) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 7969741127546529169444) (lf 2023635) (lf 2023635)) (lf 774702708119928856))))))
set_option maxRecDepth 524288 in
private def p31180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f061a183da9f7f02ec05b8f8d1eaa2fd27decf5b19313eee056831a9f73197c7774f8b80ea3e2c7ca4fb79e9a02cc05d80b718123d4c61b4c33845e30ca773c03b1dcd3ed632e86070bf6065c7b482db06353ece3f086c69d1f17bc3328e8f0f913ec623a8d689f5f11d46274f578aae17bc7ab87a09f5b1b443ef86c49f5719ac33480390076060a7aac3eb1ea93ea636a809a9eab01dc32f8f549f4f3cbc13b8fa5803a08aa7cfc65f07ce3e0e7778d149e8f01e47a34c3d9f063dd47a68f9f187a33e27d0c0d501ba3d6c64d4f819dde329a61ecfa10d663e0c7cf8f7504f619740cb831706360ac41688f8118793e8e01e80669f0332147c0818701ba013c05b823104ca01cc7d18fa501620f747ca4fa58cce03442eb4fa380fa205c2ca8d2c9f0332847978011003a06c40da806303e23e027d0cd0f1f3f09ec7b44f999f32026a7cec7cf0dd53e6e37587cf0da93e6636b8ee302193e0e13d8f8303963e5e2c082089f2b026c36a86a70dd60452392c09b0db20a34357c6af0e493e4e74f85d69f233e44656818f18ed3e460c3818b19253e3e038807319353e3605f80bb183d3e0e0cb8f829f17326c0c38c7c9f131f7c3734f838cba09ec18d82c51f0600e47c04f878072019a7b3c04f1ecd3e163e186fc9f0709ec32e831706360b1406181b100c63e066608d0f042a30427bfc1d3045526e632e8329058a0c4a359c6b31ede3482359c9b90d6619ac141824d04ee3da469f49b9832e26e27bec18702193dee13d82da93733dec359824b1a423df4614865d13720c5c13d821319e53df67bd80431d7e34fa7bdc6b31ef33dbc7ba4f778fc21be27bac66b04a2095403d82771ee13dce12a8f71839a08aa3aec6f90d571f84369400182ae1be437e86a30d561b4c3ae809b00020e827b7c1970cba09c47b6c32f062d1ace69f86b31ed13dae04f829a9ed319740cb832b062d3d9e06e8f6581363d8e36a8f618d4e3d7e375810e9eb706747974c5181c60482359cf4d1a161acc1388d21045e334c1188c5104f633cc0218f5a9ebb1bb43e187069eb73afc1098c289eb31f8436f46b39eb634fc1948d21032e1acc32e81f319a6083c6798f59058a0c6a7adc1970cba0c5c7acc6b304f609c46798d21041e07cc6694f578fe61f227a6c07b1e993d561e583ae9d9b01f47664f5382963d4601c80629e9f1fd43dcc7e70f713d1e32f8f469e9b09dc11341fb9d3e35da0f9c1f3002607ea7a5c65d058e3d2619583129e8f03ac0b14f458cbe0f947a1ceef1ac53d0604f80a106353cfe0e5820693730cac69f46b38d6626e43288d3e9e7b09ec35cc1cb04111ace35c865d13821acc4de46b9937211e432e865505f62fc435c86250b0626ea35cc2fb0caa26e423c8bf10cba26fc32187d10d721eb42c189bb0a8215b279dc0cb1e7300fc0334bf18c463c5c34049b997e216244dc89bc9e6b005401081f093732fc432e89c10d67160c4dc86290a823cd43fb86b30f6215b279bc03f1d413cd632e89c10caa0bec3404f338c521a04798c7f10d721f8e3f186649e5f197c796c07902c52fc617d8bf10cba195474189810cba35d42468481114e3c3c4cd4e838c463a0a795c6050bf63ca61c483f908ed3c9e1a086690cce3a941c4831587f214e2189c31501560c4a792c65d04fe1714791c0ad062d3c8634785bb0d111cde31f82e102360a8c16c46b78d6e1cda0ebc61f092a194a0eac1d503ae183a35ac1b50161191e221877d0c8e1ad43ed4f178fe21ae478b4f1f82360b6a78ec08907b51ac633286b10fc93c363118f0c9e371f4c394c7e70e513c663ea86b30e8e0c7a78bc7d10c853c56319861b0d320b8c32946b18d621e6429146f38de604b2789c1d100451a0e31586828e871d0c399c7f30e653c4629087770fce1e62787c61f084a125c274810308b13c3632b86828e571cac1908f0b8d661d1a784c7f10fe61c9a783c4e90cf13c161558ed38cca3b4c3954f03853e07fc15e4f018832175a3bcc7d70ef13bfe32e862f0d111bd635a86f48eeb1dd43c1c7f30f053bf6067829a9df71f5c3954ef985320a440584e958c0617d474a4ef785ee19e277ac5210f371f543eb879a9de718ac17e82bc9de30d247554eef80fa0fcc1a483b09ddb19743498eeb85ea19e2774c63b07113b9e0648ee5827e0192771c7c30dd93b861f98edf87123b762bb8edb8afe183a76cc0a900453b5e30a855f1dab19943d28ed38fae1fa20e8c1cf03a2183a768c63b07e60e22767c07d184a3b361fa83b09d971944764c14f09493ae60688eb89d8f0ff40584ec589c60f5a761c5fd0c1211da760c3df08153afe0648ebd8296018a75dc0c91d7305340324eb7894e197474f8ea69d6b050c2524eb389c60f6a758c61b0c5e194a757c65d15ed3ab606580669d5701f41f983aa9d5317ec23b45378a6e14c433c4ea7983612c46124e9d80fa0d0c74e4ea587da3a8e1a083889d4303340334e9f833214b41f785189d3b0f1c1f583aa9d37199418f87e50fce1d1274cc4eb05f219e274bc6050bee3a5617b8e9389d619e2748c4b30cca1e0c747c7f30fc53a3613c82268447074c1114e8b8c2619142ab8e898fa61e8e3f387a29d0f138c33c4e85899a12d2741c6450d023a063e88e7f8fe61fc273ec613090e192273dc6130c4e191a215c4290856008a321c6130c85) (ReplayFast.packedGroup 6 0x33c3e082d719323fa4108826701c604cc64b80470212115c2b381f303ee08b41258243038230bc64d8f8f016a009410f8081200b1c6c3c986cc8f8301343f8826f200a40443e08061025232841648c768f831aec3ef87c104de1b9c62c866b0536174c2e58ca9195e09ac1f185b50ad608240e581d302ea094a802c025005230bc7ebcc97194b0314125829a8dcf1fc415880f5200a048c65081390296053c63b8bff1956013c013900f19463fa40c68fd70dce1f7c35d8ca5193a404c0309011817a4042809c3912023174c6544ca5817601841c8838f195232942c08ea4a01f0b147b79002a01b1f543a35005994240148068bfea00b401417988d702561944655500d81ea19ac334818320173eac7d05005a00a2ffc804c0c900d5401e0e98275045540163f88ca111ae049463b82c90666400e64c82131939400602181829ffb09bc1034ffb8c8a3fde33287d30fce1f927f8c72d0e1f1f1c3874d0f8bf6181409c814f08ed31567ed8bfe8fe3343c62a8c770fe23d26071812f1e7f065409047f19a1e315463b87f11fca2a7433485f30bf6199c3028f3f195a06e4571846908b232ac566847f08fa235c57a81390ca53cfe32f8ad91d5e1fc47f28a9d09de06e45714c5582ca343c33485f30c0a315422c84951e1e0bbc7f84c559e8e343c62a87f11fca2a7456689e101ee06c446b4d0f8fe23f9454e81b11a1d191e3098421090a133c3234ea984de3cfa687ca4d0fe20adc7f28a9d05f6343c7548ca118b232641998feb193a09f47ed820717fe072c10a8c969d5305946878c6110be197c56c8eaf0cba064c0b1801d0372081c57180af09de14646394d0f93c2235c33586690be6199c30280f5024a03dc566845908ba125417783391e7630423f8cd0f1fe6328c69287f105d20ccc7fb47f19a4a042c75486690be618143f88d4708b22b347a481b315c53d2623d8aae8fe3197c42f8d250216064c0b1801d15b23abc32e87f115c613bc6a48519093a02bc17582071e911fc64f0861909461fc41754ea98cbe2b64757860501ca3cbc0cf8d4909de3aa4571814909320bba7fbc9e10cd634447fd8167198609540f289609e9334946718f49066634427a4cffb1e1b083c6614d0f8cba0c4c7fb819d063609ec1388f0d1ffa3384687820f19813c3632e8f488fe3197c56c8eaf0c0a0b9c57a8fff0fa21fcc3f88f0d09da13bc754849b15c53ffe31186449ffb32847b78f5b02ce00740088f7503e13fee03c866b0cbe0a0c0c9816302ce007400881b1036a07c40318251182a08ac109827519c53d4e7a98cd89ff3160410647858fce1e12488c4ed0cbe17ec32e8605124624442778917093211da7fbc32b19411f563eb87d49feb1b6404d4ff399463d1c6434ff1990a3fbe7a38ca08eef1f9c3bb4fed845633ea7f2cfe51d5d3fae657865f0cba199c757867d1f2632b27f4cc991946181c2fd8c7705be0adc5264fe7865232827f2c2fd14993f8e03c8229044e00740558f2e9e8f066c7a34fe18fe61fc478646df8dbe1f8435e47259936165465345b385061c9461e85b319c2083c1098cc118223f7e0648fa29fbb04dc03147258b66181c2fd865d04fe065c18d872505b6338410782131982304401e8f91826e01a2753cea717fd1c9613f865d032e0c6c2d98f4d05a215f42e2820907ba0fc41fe801d1eb63e3c7c8865d06360b4418b831d190a013c67c8d3104b202fc3924fdb807601a27ecc21519653da60728f5a8b670a0c2d98f691ea53f3e2be85c48b6716cc7b4c27f1ed13efe2bd85c49e9706847a54cb78cba17141ee87248b6716cc0c28cb71f7a3cbc0088ebe9f7b3eac75f4f4b858e048265bc9610b661acc7a68f4b1ed2029c0578cb70426302265bc5950426061432f8bfd1836061c1d88bff003e3cba2d9c2830d66096c0288f4d1e961a8c0918cb71f7a084c0a5814117fa30245fc8073038e035c08686ed0f861c642d9821f1f7e3f3a7ebc10d01ba035c62c45b380a21b5c383809b0b6608027dec65d05623d227dbc21f0d57026c35587148e271f7c3894cb78cba2592619ccb7186630da7d0c0c100c53ade32f8b259dde33fa351cf530d663ef47a5825f0cbe19747b4832b014e02bc13b831305623edc3518f750122059c1d78fd71f4202ec7c68c0917fe3adc2ca828b16493e867c78fa09faf3e3c6538c891836037405d8f949f6f197c32e83e307ce0fa47dc8f8b9ab63a7c6b046a38cbe3bbc351821318351a9e3e787048d471974195831305623da413b8f4b00a2097c03a86a302ce1a9c2ca8f8b1f43084c5fe8bff01ba3e527c5c65f01763e345ff8eb70512268a353cc7d1f423edc7c546a380ea014412f8fd101361b4c36a86a30d4e1c543758fd718fa3e847c581651fa93f5e03a825f038e1654109821f04622fd27eacc7d18c630247e9c12502193f4605d80b717e93f3e05d8fb70b2a306a7e6c20f0426300a65bc239046232da7dec1970192018c7d580111e5d1afe3e786be9f4f197c7778c1a9ea73d2c61e8fa71ea6199c32f865d18f63ef40c78f9319e13e9e036807100e6326466a819d1f4d3d4e0598f529f7b30f463d8fbd0d663f2412f865d06560c4c1588f949f97013c0874fc98cbe0f9c7e3ceef19cd3e560278f949ea702ec05b8c071ea630d27dec0d501ba3ef27e2c0bf01353f0e0688533037d)) (q (ReplayFast.packedGroup 6 0x2ac0268fc1032e066481f90272097026c36987e10df20562824cc9501ba056a823cc8719120e7e1cf83a48db71b6c04d4fc1832606b47f48f8f030a02b4055804d0cbe06540cb8199207e409c04d86d30fc21be47778fc1208b324c2588c88a08735dc2588f42a08332541f38c88a07f40fc1318265203e352a81fcfe919f6407c7eb50399fae40e2813c0ad0156197c80f8f45204e31da7a1c65f1e8540f632f8d491dde12c46a04eb79d6e12c4684503b8b2a350281cccfb04ca352a81bc67d09f540d6092810ea04b06b47f48193202331547f6c725195d0e962ca83a49faf098c8124fc78562081a4dcc9b91a750e7e13180090016056c1cf82209f8303740aa42bb845e259215ac2bb056a3a3a7dbc221000e0552667c6d10135330e814825d19f506b60ca81ac994b172c64e4c7998f209a41358ce298f333cc1338d4a98ef3bbc6b0483b8cfa12c427d42b98cbe195432e867d15ba0c0c57b84b1095e12ac2c9858f19ce2fbc159c2b905663a3a382c59515b106b60d680ab014a31ec3828c7d045607341088c788e7715ac1c44705835a31ec3828c950426172c6404705835a0664649819318ee02ac32f865d1f7232242588595179e19f47da8c868d5700240ab41ad9f8e1c14652810b0c0e17ec17d82df056e099c0c98185015a01341098211035a21046508c9d192e0ccc7bf901110761cec64d41ad84260adc1338199035a1aac69d83331a3932967e3810b032602ac0cc8ccf1fae328c038821304223494688833319491c160cc8704994b061404f80ab009a3fb46888cc305363dfc65285cb1f8208b467d8c3f1a96098405a83e91f6d1c1608587050c0e17ec7eb82df1a4a0c7408585fb0c0a11dc687865105d940b63f3901d8f9617ba7ebc10b01563ed2384c7090f261bbc08a4ccf9f6a3522382c31d1f8e042c0c986070bf60bec16f870510820664355c07104ce061404f80ab009a084c1088d1d199e0a6c7bf8ca50b9608b42e98d09189e35dc6b481c7016a0f8c355821c9083066465647059fca0adc80e8267063a064c05680ab0cba06b4382867d1f7e32ba382c65d1082064c0c2804d0cd2197c7778ca707ca0e6c535902d01363e5436a80070f9e1c141008fd70ad640ce1ec8ea507ad40b632f8eef032602ac05d80b5017a32746178ca9201e1c942e68cae835b407406e8071030a197452884f309de3e5452381ad116e016c51f4fc78216064c055865f0c0e17ec64c8fb503320b7c6718cf1205a3f1c818c65f0cba407417e8adca05f197c54a502d833233c40c98c990cbe06a454a8fc789623f1a815c22d20553fb605580a50382071c7f64f6182aa3d8437d502b804a02027ebc1930156084c1088fd719392c9632f807300ea2c92814c26304b23442813c0ad015619741f38fcf1aed31860128027186a05b4630502584d6342a811ceef1a8140860488252a03f19747e74f4587d23d1280ec65f14893f067bf8cfb015a02ac05286690cbe32942e585d31a9616546a083af1f820ec280dcd11056e320262ec0dd030e01cc15b815518ba3e7437d50199fca2a727b8c6d9043a1c6e3c9871a8e7f01ec7b8473b838e0bfc32e873b0e7e1f3c3c987050db2080404d856b07d23d1413985c49eff07347bf46ff81b2062403886fe8ea31f3c3a8501783e607dc80ac1cd04a1403e03b8245044d1bfe17f81550e7e1e4c37f4fff9f5a026a7f5c043048e07340f8475d81361d740aa4fe980f6401a7f3d00d06453dfe03d824304513c2e14a82509dcb05041794eaf809a02d4040806119671afc3644c5d81ba043262cc0730439315602a8c5d0fe23b9462a8eaf18b23d1c03c866b0c0e17ec0b38f7905be07f48038251050609bc1048587042e1c443a587dd15ea32ae3098ffe98bb316402a807903263cbc0b3801d1221316602a8f4718aa32ac63c8fe30fe2181c2fd816702ca31740928cc111ae06c40d78cb305be25846198c59197532ce7b782c51976084c6594cab80aa1fc465581f11dcb3d1c30385fb003a072c7ad82de996f0a1c1914cab80f2197c008819302c51c36785870c98b309bc14d4c5583be015403c81931e5e059c00e89e103ca2584488c66b04aa094c3e0c26d04551b9e3e18718826b160c0fb4055826a1b9c62c8c55026a015464e87f10426328464c82c918ee1f04655812911ad1f0665081350ca20bcc18e87f100aa3274650900f1946084c64c82c918ee063410a8c970dce316402381cb03e208b412e80bb009a21747f5857d04fa32da09ac6e718b2050465040558dce316402a803b01963b9202acbff00aa3f9c02a87f10c0e17ec09a833305b104d602a87f10c0e17ec488833305ad01563f887c11ede04d409180551222181c2fd82d70ca20bca488c7f10592328202ac7c11ede04d402a80590246328c488804d0dce31647f4826f019e0a6c1168f7f037e146c299852b02ea32a46568c2f07c21034037808120271dc43a086ce9eff31dc0c680a503323dfc6568c9b1f1e098c3f882b10cbe3bbc65383e501361b4c36a87e10f9e1c54375821f000e0452488c7c10dce316432e805f026a09c418b81a1034a32b4650814912220bca09ac6e718b21fc430385fb11ae052409a82d88f8332ac80a90130f8140562fd865d0c0a09c418b81a1034a11da3e0ccab0dce31643f886690be6181c2fd86051946) (ReplayFast.packedGroup 6 0x2cc05d80b5017a357c4dc8d6700ee0fe47608fb91d3e0bec27686070bf6356c7d88d1b19d60b7c15b85cb149a16546b64ec184de02c26b3c65f0cba3a7c6244d5f8cbe197474f8d169373197c32e8e9f189212bc681410f8cbe3bbc08748678cba0f8c4dc8f428b1f19746a5410f83120164038804d021e11d42328c891abe03740948f60837b1bac3e786fb02a9043e02c810f0cbe197402d83dd0a320f9c1ef8399073a2afc0de8d75082a35b20dec65f0cba016c1ee851905f613b432f86070bf6197423a846505be3f9454e81bd1d3e235c68d81291acd043e433826303120164038804d01361b4c36a87e10f9e1be438a86eb1d82163c23a8c8901ba119408781291abd3b06433826300e20624026809b0daa1f3c375805907f2341c6ba8c7b1d8212ac23a8c889aeb19744dc4d07809a341c23280dd021e04a46ba4ec18cbe016432e805b07f2146428d886704c601c40c4804d01361b543e786eb0da61f8438a86d10fbe1da42768c7b038e08841cd84ab1a0e3b042e48d1b9f623232683c475192912ae0c480710955163e131818900e2163a677c3ef07fa35b2433c65f1dde016432f865d10ce33bc1f183e71d3e356a677c86704d6062402c8071009a026c36a87cf0dd633bc7f4847518fa0374232810f0252341a677c86700b2164c7db8059031209ac038804d01361b543e786eb1a3631ee026847518f60374232810f025233ba68dc26b009a026c36a87cf0dd60bec23a84650426044e026901b1a36320409481129ff3030c0584fb780f6016402d826d1ea70fe45f7c0cf0161164e13580710312335423a859290cf0164433865f0cba358c5f783df1a973a7c6b64bef9a1601ec8038cf305f631e40c4807108ea12ac64a48678cba0ff443389b984fa3f3a433c3fd0b9613ec3c7ccd5042633d239ec25d04ce336236cc3fd031201c423a84fb19aa164e2558c7c89f7197413c8fbe8957037415b8f9480b3197c7778059095602ec68e80bd0ba635a2257c26d201d12ae27d80591ac212ac6a484af19e226e461e44af80b212bc02d865d04e240ec18b44ab89f601646bb83e700e201340c4826b01361b4c3f086f90e2a12ac7f48d090b1f16547db44ab89f601646bb83e700e20624026826b01361b4c3f0871519e212ac6848595038e0882255c05919e213ec6bb83e700e20624026826b013612ac257c2131a3912ae03d86d10fbe1b1402c807104da403c113902b189d0c0e7a98ce0857301f415c4301868603141ed42b987d6034c05840598cbe3bbc02c42b58d66352a159c0250109016625882b920a212c436c8cff0572095c05084fb1ac62fbc25584af1e8a062c038805b009a195432e867d15ee163c2c9805904de345405d809b0dae1f0c39e879106060c0418e8d2d056a411409c81bf0a3613e202cc4fb0962358c33e86d919fe0ae412b8f45031601c402d804d0cba339c159809b00b20ac415b90451a5a04e446d812108da038c6af812b18e1016617d86070bf6197452882df05ae04e402c88da856712c4673865d0cfa2bdc2c9858f17de12ac257818b0caa1b5c3e1873d05660c0a36cc2b904ae029c27d84b11ac63d140c5807100b6013413b900704da35046738d150cfa02ec04d86d30dae1f843e186f90e7a0c0c15882b7208a34b409c812101aa05522dcc09b0db21e4c3e285b885730ae427d84b11ac612ac2578f45031601c402d804d1ff233fc132902510ce35043c7809b0da61b5c3f087c30e2a1cf4827903c8f1f02ec3c748678cba19f443380d1016140961f682b89ff312c481242b989f612c47a2818b00e201346ad80bd1ff2095c04d86d70f861cf48268cff057241466a0827b04e23d7a15cc667057209bc2eb42b989620ae46b1504d8cce09b42eb4ff98962356c05e84fb1ac612ac2578f45031601c402d804d1ff2409467f826501361b4c36b87e10f861c5439e903d209a3504827cf6f187941366b1865d0cce19f443380b1019e175a81ec05b0cba339c81e8d41209e0c5a81ecce7038e09945f7818b00e2195433e821d04420c0c2d285930565409603d90249ff312c46ad80bd09f6358c7a2818b00e2016c026865d209a33fc132809b0dae1f0c39e8ff9207a0c6c18b904f19ce0b14696504f842634b41948d149ff312c46b18265031619f418182b11ff20ae60c582650571413605484b1204b401c1158ce7039a084466444fba04a13ec139827d1a3a084c678504981620a5c0438254a0770ca469d5027817602d461c502589f609f413984b10cbe3bbc7af4fc18fbe1da42044f5f9a2a3d561098ce68f1f3dbc68a40978cd601ec113822b0162073404b44fb8cba0fec7df41ad845e16ca04bc0c704a9016e0c98fc1017602d405e805b193a30bc6548f550b9a409202dc1ad015a02ac32f81991f72409c80f809700b635843828d7680b7025c8138fb9032e197c32e8ad915ba016c33e903a80b706140c981ad1fd23e3c8138195015602b47e0901f20921bec3e786eb192a0374026865f021e016c5534097815602b40d68fc1203e3fa4685819719f60664684867d032a31f406e9027012e0614026865f0cba13ec3c78b530f9e016c7af50279f8202ec05e8fb9204e356c2e98d14a04f12c47e080bd033235a405d85d31a393f060d680ad0156197c7e08eef203e40927e0c193035a3fa47c78185015a))) (q (q (ReplayFast.packedGroup 6 0x3fa413782d1057216c41ff807d075e0ec41808ec08ddb197c77785cb18f207ec02c8c5500b6013432f870500f23d1c0b182d1003e0354072826d0caa1cec2ca8ce7191231c40e382b7024a1bb4088473b9e8e33fc63e818d0f9519560268c951a1633cc0c682b7038e1954376c6ed0f861c1c39d82008f97197c03c805b02c6039406a8f4700b23154026807507ce165466a8c6318fa049415b810d0dda1f0c36b809b016a1c960b38c368e0b016c6b385b180b240420fdc05918aa197c2d881fb1fd2351c68385951dde0fb46ad42b980b2315402d8ca9195e0ae439241fb80b216c438280df015e02a42e5805b0cbe31e43e58f4702c6007406a80e504563bbc08983ed03f51f2e1f68ca88e0b02bc054805918aa016c32f83ef19de0fd46548d5b02c6165400e822b1a0516c605780a90b96016402d865f07f2037c3828fe91fae16c43adc163003a3e5a382c05907f2037c2e58c79017a02bc054805b0cbe16c47a38163003a0354072822b1dde044e1ee805918aa0134089807301361b543e786eb0caa16546738c8909f631c232ac04d192a31d427d8cf282270f7405780a9009a014c0898cd518fa01d415b809b1f363f522d8c0bd07ba02bc054805918aa013432f8caf1dde1c946538f7f095e089c03a8c97185e08b404d8029076e3eb40424597831a325464485938b2a31f227dc2b71fa50c0e1338cd485a301e45f741fb80b202d405e8c4902ce32a2087c05900b6197c6518cfb00f2043a089c05900b6197c6538cff021f3e940b140df831a06446498f471959025e04d8fc10da1016604b80590cbe01745534097821e025c0fd80df0d6630f416882131f91037e2e4810f01be025c1ee8d171aea044a0fdc09700b2197c32e84fb1e8a0c0c56c8add0b6207ea27dc5c909f5163e118895889f7025c1ee80df00b2197c30385fb1a8635d46758eef1ab60f9468d8fb1056e0b7c52243a5a06240ba1cfc65f0cba07ea181c09701be197c6b683e71dde356a168cf9f1a41025e0878097073e0b4461e830285a30e7c04b80df00b6197413f831b074a096427d85c9056201c467582d1191a03740c38f9489f7084c04b43a5812e037c2e48d0300f6401c089439f81be13ec038804d012e043c1cf8fe919860e921cfc0df09f601c4026839f18f20e9227dc1892036163a1cfc5c9012e037c089c21319d5025e06f810f00b2016c32f8d170226164c69084fb07da025c3828cf4812f09dc04b4113821e0164038804d1a2206242c98d2104d6026c36986d50dae1f843e787c30df21c543ad86eb0f2213ec0898fe9073e33d2089cd111a42062402c8cd9022640dc68e4593821e037c2e48d1681bf016432f86070bf6037c1ee83e307be3f3c7a188671f7e3bbc23a8d4119ce0b7c6448559856e291227dc65f1f05037e1ff810f0cce037c2eb430384260c0a089c47508ca044a06fc0df04670fec7df40df81be0fec6ba40df81be03860c481870b1e11d464340df8b2e0164038804d01be338c12d904a81bf165c2d6805900e2013432f86550cba097404d86d30fc21be438a84fb15b22b7463b815b071a001c07080df043a08cc117857b15ae1504314856d0f5a1ebc3f987e70f421f2c2ac85ef15aa2fa42b38bec89f7165c1fd84fb0b25165e2d6810f00b201c4026865f0caa19746888beb03123bbc1fd84fb1a2a35d467a873d15b22b742bd809b0b2e2b5c36986290fc215b437c87af02b61f9c07080df203931de02c865f154d164e1098cd4821f043c7f4826f0b260f7480f8f4518ed1aae32f865d0d55351e1fd83ed1ad9341e1f68d0298ef016402d865f14f221447a94a798cbe34246bb8eef0e0a35822c9c593021e09bc02c805b0cbe033c42880b08b273dbc2c983f90b1d164e0878fe907f640e42c9458f8312062c6a4410f9ede043c2c785d31a85163e08780590cbe181c2fd865d1abe31dc2e58eef08ea0b7c820858f1f920adc53e85b114f1163e32f858e98ef197c2e58f451aee0f9c63b459380e201341d2c09b0da61f8437c805902b1043e2c983a5021e01c402685cb18f2351a63dc7e10eb50e961d2859387c60f7c2e58f42874b0624087805900e2016c026865f074a172c63c809b0da61b543f087cf0df21c543ad86eb1a0e31ec77784750956411c6b38592a05701ec13680b0a01f01f41d743a587f2043e02c8071009a197c7e78d5f1a92062c7778d410b9631e415a809b0da61f8437c875b021e0e927e7c65f07c20f7c63b4d5f8b9631e40388189009a357a6b3c26d00f6089c61fc29701610e961d283a119f60edc2578c3e9abf026c36987e10df2062402c807102b11aae33e8adc821f016403886aa80b301640878d67017602f480d8f6f1abd359e32e8d672056403c81d827b1f9e30f2815d02b0cbe016432e900f1d3e33ac1098d16a01f40ac02c810f201d40ee02c810f203640ae6b3810f205635d415a83e3207a30f4688825f207540f6815826f1ede043c6b3902b1aea0ad41f1903f207540ae1ff810f0cce40ac15a83e3207a3dbc2eb503d98f240ee02c810f00e201346a3c47508ca321c6a380dd030e04a47b2502b9ace172c8158fbf8cba09fc7df502b821e338c812c2131a21406e32f865d1d3e350a807c65f0cba3a7c7b78d429f6f197c7b0c07d0761359e1fc8058937316bc55e410f80b2016c32f865d021e) (ReplayFast.packedGroup 6 0x1174639843f1599038603880e082b3197c32e8e9f00aa1cf40c4807100b2301c1808ea7184a01440e384af07ca056409c87e10da61ce404d871905162a5238cc18900e20c7417f82b1024203540ad86fd0f861c64144821c8d67015439e818900e219ac32f82510b1e1acc11880b712b220344b084b1073a33c404d81c71ee1163e02c865f1d4e163c5fa470981a2197c32e8e9f00b219ac6068d1d096212bc0a585b1049a32ec4ac82351ea230e2382c65f0cba3a7c68484b10db212ba37cc0391d7d1b6602c8fbd181112ae36b809a821f015408784ab0db200e475f8ce08db3336466a8ceb0cd619a412883d7186a0edc11889548dab1b5467844ab80aa043c32f865d06520ff428c86d909551bb61ef8fc48db300e406481b300c912ae32f84ed0e7a19ac334825107ae1b642558d17189208c44b089590dd70e6c4aa44ab87be1bac61c80bf09563ebc61646eb87be032405c83b7095625541188235190232ec09b86e3807a019236cc73d19ea30dc68180b707be1b62194c0510e7a062415c86d51ad20f7c19446d5857200e425886d19d7e12ba194c0711a3a02fc04d86d30fc2038637c817501c231ca15cc66b0cd2197c12883d705721acc1948d171ad208c425889588d6719ac128865f1872313c2588959186612bc2d8c03d1d7d12be33586070bf6199c16b833907490ca632f83b712aa2adc11884b11a390ae632f8c371a12340c25883b7156d043e39e818900e201646038c1f1812303402880bf07be071c04d86d30fc21be438a821d04622fd40ba8bf901c303640aa405580b217ec30280e1014a02ac0c282b91946329c5ff8c9900ea0144133832900aa32bc7bf84af044e08ac1f38c97185e08b4009802f0b62043c05c8ca9108213b40ca86559d7211da2d8c05917fe0edc7508ca886530a0c65242b981c20ae40ca86070bf60b7c02c8c151a4a052c19982e88573038430385fb0b960ca467382b905be322415b8d630cba294433e81991ac10ca607081990651165e2ca9018873f014462e43298c0e17ec15c82df0b96038405580a5065208ac1cf830380b2197c32e8c0717fa30a47538c25056e0c0a194c3290b2e16c2194cd0b19aa31f415b83288b63197c5268a450b2a410a1d7c2b701ba099c02881c7075d0ec632f8a4d148a0e6c52042b9832a038602c80e100f609b411582b9073e2ffa15cc0e100f609b4115805905720e7c60a42b980e2172c070807b04da089c11684af1efe06242d883b100b20ae460d45b181a6164e1f680b08763038403d826d04560e7e0098eac8573016461483e7180e014402c8c07183e300c5fa8267005e0edc05c810f9ffe0212070c10f0b96038402a410f9f1e016415c85cb00aa0e7c0878c151a4a032c0dec14b1f56018a087c6070bf60b7c087865d037a339c6448d6300a2071c06e82b714a229342d783af8e1208020dec6070bf60b7c0de83b1056e164c6428fe5075d165e2ac8a79074a1aac1998d3e8ab312c482282b719e106f641a8a4d0b2603740de8114876333cc2ca8fe519c20ebe1998a9c873f172c02a86070bf60ae416f810f0cbe197467d8cff19aa31f468582b707ce0ca42558e9f0cbe19741fc851900b2302468180b9186e06cc80543298cbe19746848eb7060719f453e43018c0e17ec16f80590cbe301c5fe8c151d4e156215cc2b90b960ad416840559fda0152168c0590cbe306c614859515b211d475341598df212c40ac42b980b2302415acfab1f2107ee36b87c30f2207ec23a8d0883f733fc68583e703f6326a119c13100c507ee41d8cfa822700e47d0410f821e098c1308ce2821f0c0c67d405b8f861b8a02ccfb9021e016402d8c3d0466043a02dcf6f021d016602c8c5500b6043c08981fb04ee09fc1d886b30f1e16547aa41fb9e8e3ed4087411385a2016e087805900b6181c2fd865d04e20c5c18d83291fde0b6a087c65f0226408c02c81131fe6328c32f807900b6058c0728c6d024a035400e810f0572315403a830119c63fa467d81fb0b2a0ad413e83af073e063c6a484fb87fa35d21cfc04d073e026a1d7c3dd1ae90e7e02686d50f9e1bac7e3810c8603043c81281138cbe3bbc02c8c550602044c7f485b11e8e165c18081131fd216c432f807900b6058c07280d5021e0ae47a38fd7009a19741cf8c8918e233fc0928073075e026c1ee88671e8a3e2a1d7c04d1ec50e7e18081131fd216c432f807900b6058c07280d5021e0ae47a38fd7009a197403a839f01360f941f383df1a9635da1cfc05918aa3fa42c9804d0daa1f3c375839f0b2a1bb21cfc6d50f9e1bac026870482270c0408780590cbe197433383af021e3d7c1808c79021e0b4403c8f470572197c02d8163003a035407281130caa13ec1f283e707be0e7c6b644fb9fc608b403a865f00f2016c0b180e501aa0ae47a3804d01361b4436a87df0f9e1b1437584fb042631840408c35048e3f6227dc04d1902319c27d8cd88cab197c03c805b02c6039406a801f1e8e1f2c32a4705a06a31d2376d03518c5164e2c98c948763345467a85951a41044e057822b02250ebe7c980de86030fec6ba810f07f60b4403c805b0cbe058c00f857b07110b4602c90028573059c81341fba052330c67a410f80b2315432f85cb03f60ad408785952045043e0fd810f04da33ea0fdc5cb00b619a432f81fb0dda)) (q (ReplayFast.packedGroup 6 0x197434446878cba1a1a345c65d0d15116630f84588987197c26144c58cbe1312263c65f098d130632f84c08ad318742b4445f8c3e117a22dc61f08b5115e30f845688bb187c22e46538c36194a264c65f09911b4e1cb816281bf062406f46d180b23e9a363c03d1d591ace01f8eba8d570164612465580b2308a2f9c059183d173602c8c1a8b63016460c459780b230322c7c059181115f602c8c068ab3016460144fb80b22ff227bc05917f113ce02c8bf4895f01645ff440180b230521d8c6910cf10ebe01c8f90874b065409c8120873b1f1c390439985ea0932194c5c70cf10b460ca813702410ae628c842d098d0ad637386fc84671d043b041bd807608ca0b1cf6f00a9026e3ef86f680ab0b44696805505a2349202ac0551e8e0b440c981530c0e17ec16c87f101363fa432f807902c60074103827d0571026e02a86070bf63d1c16882d9037a026c32f80790326058c00881670cd2197430282b507620f5c74f865485a306f402a807900b2197c0c9816300223afc60d8c15013701d40b281671e8e016432f865d181a2ff47e88bf517f20974027818d005a0b4404086c70fc21b4c376809b183e0f9474f8c2485a3016411682311fc630220dec1bd04de015403c865f03261d6a0dec05500f2197c0c98163003a1f0432f805500f2064c0b18011019e3d1c30385fb05be016416881bd18290b4632f80790326058c00880cf02ce054c3f88f4705a2019c17f42b5856a321217fc05918210b460678ebd00b219a46038c1b17fa302415b8595076230a42e683d6857333e42ca8d3e856b0adc67041fb83d23a2a02ac0551a4a015402c8fbd182906f6031814b1a49015616880550c0e17ec17f81bd1f7a0ad416c81fb057234fa0fdc27d0c0e17ec16c857d041906f617f80c903f619ac33381bd06710c060ca82c902410bfe16881fb00aa3fa402c866b0cbe303417f830106522a541438959049a072c181432980b213ec75343018602015217fc0590cbe19743338c291f260bfa180cfe90602030c03b8059181a19ac32f827d0606072c601824d045e25640d48ec71d4d0c0e13e857d04110c0602c8c0d183619ac334865f0cba09445fa858f04623a7c4b0895907ae1baa168c0551fd21b6467c42b98b2e34b20fdc0550b963fa40fd82d10cd60ae4180825300723ab2180c0cf04de181c2fd829b1d5a0ccc0098ffd05b204dc03542d184de016460d8c2905fe16540cc885f1ea50ae62d882b88577065405842b98c0e17ec01e8ea91f220b620fdc0551fd201646048fab00b23fa460480cf00c6052c67c4159839607da070c09b0dae1f0c3c884f480ab038402a8c991942327402c8bff0b62083c64b415780f63a32070c05501c2338c6928d1100b230542d88f0c821f09e42e240e1821e0154333865f0cba3e4c087805500b2038460d8d631ac219f40ab81fb1a59055e02c8c1b057616c469640e181c2043c02a805905a205641808157184a34ec0fdc0c900f6052c2d881fb00c5055e1f3873d0312181c2fd84b10cfa12bc1d282df032a04e415a807100b20ae406181bf02ea146c5fc84f701b21e540ab87410e010ae632f865d110e0ae47e880a1013606fc36b851b0f861e4427b430180aa043c0ac82d10cbe0bfc1808cf11a120ca42ca83af0d650c0602a810f05a212c435542ff80b23a9c3558c2482b334741cc84b102b212ba168c059185234846798d77096212bc2d882fe81c3015402c866b0cce0ce40708c1b19ce34542d8820f19910aee6648d150cd6197467f824d0575038633380550cd60ce408780590cbe197407082d10606301c67884b10cfa221c37c830086070b440ac805106021be47f58fcc86030f9c0ac807b0e7a0624038866b05720284180814b0b620954114801300c50c0602c8ea7184a3f4404d86d70f861e4481b42d182b2016461485b10601056603d8059181a03240a585b102b207ee0098039122208a20acc05900c63032070c66700aa19ac19c810f00b20e641ce81a902b2301c66a8cf10daa1acc07086aa82b301540878399073a0f9c30385fb02b207ec16f86f9060507ee1f38159018601dc08780550502197c05881fb05a2165419483af81c22b620fdc05918120fb4194415980a201541cc810f0e7a062403881590d6630dc05b81fb01350e7602c866b0cbe30a46858d770b6212c41268cd3045e25621ccc059181a336467a870906510c0667982ff841e334a15cc07b0cd63dcc113421d87de175a087c66b00aa043c03d8279044e08ac0e68255018608747c3828b80b23f34603421d802601640338c0c821f062432e810f015602b42e2856b043a339c67f8195075e322210ec10f013e06540cc81591f0e0c020acc05502b21acc18087090571056633582510c0e17ec16f80590cbe302467a8cd51a1231f425882b7095e25142d88c32821f015439e818900e201640878c1b19ce33fc02881c702b200e475f8d2c82b333fc68a866b0cd2197c32e8251188a08c405b8959043a259438a87e10da6026c2798d611d3e356c1eb89550802254a087c0550cbe19740878e9f0e0a1c24359815900721b44070c0390e12197c32e8e9f0e7a062403884b119e2014407087e10da61ce41cc809b0516034432f865d1d3e062417f8fdd0ab10e6601c8eb90cbe197474f8d710cd217cc302839d07322afc1e88ee71aaa) (ReplayFast.packedGroup 6 0xed41e08db69d7f18a43404ebd819e3ae60cb80b09d6f033c0cc80b09d6339841c68e6c9d5f065c138832f06211b8e06486e29d4f3f843e84ea19d1219121a6c42f08e60d343074e8d8a7e1572741ce8305e139de1ac839b1ced3a163098ff71cf53a0e3188197037e126434b8dfb85d2194a6f5c025076e020a6e8c4b10741088611882209b9f036409281549aef011c08442218102401462c400b87ce165413280b9076e020c36287130e960e8c00582209aeb3ecc0414d718eca1bb26b6c0bd07be357a420c035108116de2ca85b69ad301ec13b80b09acf1b8407c4d6382fa315236fc38f087e018436f80f89ac303bc7964d5f809e3d923e7c04b0ace07da0aac1870f9e1bec0aa4d5b8a9218f43074d1d87e634726aac19d04ee0c426a5c49306f1352606280929a8f3bec3a34d439cfe19fa6a0c53d0aad34fe29e8f569a771a6433c4d2d89c219e2690c4e108ad344630d8d109a3b0d241c44d1b8ece1eea68bc09104a9345615683818bd615721bbc377002a0e02688c6950cf1342e06380929a1301141e6834306f1341e14f87310551340e3ad86ec99ff13bc266852299f7136c2138458990f16846434cf98eee1e8c2aa85e9088133d6212849308b133ce213845c99e318fc16c4cef884a116a15fc29f05fa0afa675c6e70ea61672673c42508b1338e1b7856899b31a6c33c4cd58f0e334e3ea8644999f1e642904cc98c7e046c24b84769987109465dc4e908ad12de27784b6995f1d6c3ed8642995b188c3214ca984ee0c5a653c7d30c853296083845c9947151c2a2802299430ffc2904c9d88fa11041a983db07fe149a64dc42d098530fe1478c3e993332643434c7d899e31f264cc5c30b8206aa64bc5c3016132568068320835706dc0d580b0992719942ed8642991b14343454c89839a0892643c07500e63202642cff70c85320629f859c98fb108425c4c7980ee3fe263bc01103e10006258800098eb13742634c73a01e3d841a18eb298e331cc0c38c7098e731cc6e7818f1bf531ce0c6818903223742638c18b031237aa636cf890d89319e30e81f68a17142c21684c098c718dc3444c61885a136427e84c098bb02e401883c1010914d60bc81770a6931560bd8678989f18e43434c498d2e19e2166c5030a710b0e16182cd187b0d3461cc34b0c1d1d7603982630eb930d627183d289f31bf427c45d582fa05ec2ea4c3387da0e22617c42508ad30b60a5806a985317043434c2384e2033c6114c25884212ca611c32f0535307e29681be983718dc34885030d153066012838d078230560308c119966020a606c39100c21b0c38a840c981305ec6014c0783460482601c5d10cf12ffe26686d897fb09947d44bf989ce19e25fac18902a917562ea867897e30be412942d385a60b3c30747d7804a02d43eb4bef8782020a5f6cf890fd52fae15487290e8a0c7a5f4cf5d040129f67e58ee30d5129e61f6841c865b0cb4179488786820de2433c02106f5210621f80f88fe31fc4188483b80b61aa241ac5cf0cf11fce0be86788a6b14d433c47f184fe1a1a3f7c6370d0d1fb60d08c508fd7061c06e8fca8fd33b542ae47e78f0612ca3f2c0c707a2024a3f0c5670fbf0d041be47d78102401410f47cf9f3a3f2a3e6c6650f971d241904345868e0d1430747c983161d623e3c68d1d611f1634886370a061a1a3e1cf891f951f060bc86788f7b04fc3dbc03b00c51ece068841c8f631d5c37647ad88420d5c22047a78e0e3b8c08a47a58c7e0b7a16ec63f05ad0b5616a860105b91e7e01280808f3b037408a400180ea00023caced108ed1e4e1a48ee08f2301bc75746a385061a8a3c7c6571d050ace03782b28f17016475347818cae2fc2341c6570d051df632f8ece80c30134030459f8cb2167a2cec6590b39166e32c859a8b3319642cc44b78cb612da259c65b0965156e30a855a8abb18542ae415580e20552042c06f0109087e039821e82b701c40ad408180de02021d1c075074508060288200822b013c08a4111809e0442086c04f02190e8603a83a0810701bc04142ad8c320ab2155c61905550abe30c82ae888b185c22244498c2e1122223c617088d110e30b844285531864154422180e60882322c6130c8919fe32b867e8973196c25c44b58cb612d23b9c65b1d09192630986488883185c22046818cae1a022afc6150abd155630a85548aaf18542ab430182720c023b8c7d70f611cd63eb87348ecf1f5c3d246eb8fce1baa3b1c7e70ec51c763f3871c8d4b1f3c35246e18f9e1b823acc7df199d1d2e3ef87588e931d2c3a447318e961cc2391c74b0e451c463a587108ecb1e7c3ce47618f3e1e2a3adc79f0ef91d5e3cf87668eab1e7c3ab47538f8e1ef23a7c7c70f651d063e387648e7b1f1c3aa473b8f8e1e9a356c7f30d591ce63f987b68e431fcc3d647198e821e5238ac7410ee11c263a087528e0b1e4c3e244238f86108a37ec7c30f211be63e187808d431f8435046f78fc21d3a332c7ef0cc91bb63f686648dd71f9433246e78fd6199236cc7e90cc917be3e685ee8d5b1f242f744238ee6108a006c6ad00191aa6354800c8d4b1a9400646a18d42003236bc0dd009e3df20ebc63103ad1b5632e8f20875701f41d5409380ee024a1d6c07d075908ae03d822a844b01ec112422780f6089a111c07b044508a603d82288d13)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c3af475783121d72110c0b704411c661ac87568df7036437d402f805e1c627cbc4cf1f2d3fbe2d08fee9fc3187c7f04bef81722fba75ec2711d79055606e8154896f133425b4c1981723062858c26318b11e4601287908f1f184c3c743a187be0e82844c14d2011067e0cf9088a07f13ac81f4e8d8b423a322bac6370ae9429e17e8682856702d4159477d80b21df27c0c0710cbe01d47c04ff98d26429a2fac5790be93f1634b8fc49f5b16ac7d64fc18d1e3fe27a2c0391f813bfe1738f4484eb1a3477f422384ea088a857c0af044d42b632b86e6a157195c32d8888a15303d415750a7860e4012852c1e70b523502851c26f041942863d1870aa13f007400881f6a13b072c105509b987a30ca84cc60d05b53a0e1958e82a12f0ccc8435003838e400a84ac50d1935424e2708458a123109c26143458c1e0d14847c54b00453c5e3118f16a11b1a742eb43a1867a0ed41d0508b8af60fea627c317189e0c42844c3f5097e1462843c0cf037e0a6c842c4e505f233622fac5fd0bea180c30481d504de0822841c03f00c942062d385549ffb189429e8ffd0c8941fe83384a4a0fb13a422e507b899e108422050718fa6133c21090709e2f3c5c33f507981ea33d26b8cd710a4d41ce06b8d7520e541de0f88568a0eb13ac1ec50738dd23f2a838c777088141be3478678a0db05ec41a506b81ae3f2a834ccfb06f1419e274905aa0cb053c179506389d2339a37dc02d01f11b8637086faa0c3182422e505f894a4176273905b884a11726c2c25b04c2361282cc4eb08b91c6611c80848de31f6432446db89ea1c64378440b8db61c542054f1b8c8a3c6c15550578b5207ac15790559f3e157a753cea71955414e2128d20835b06b42c746d38da617327c9c4cf1f2541462738c2ea09f1784155504d8c861ab43e8504b8a7e16842ab50478e520aba822c4e719cd391e71382131c8d410e30e8678a083188c33f503f81220f6a7b3c1871ecd40f63e9903b8e520aa281bc1eb0b52157a81ac69d1ded3f362d48fcca06303dc224502f89a611026c5c20f0422362a814cf9f0551409e34c8f548f4f1e9c1004d4385ee06fa3cbcd430f2d409617e868320470c7c3fec7490ff9407e26f8678a03b1a340eb501b842608447024c678cea319a65dccbb0211406601f8068a0233b641c443fb87f60e22806c68f1851402e1a183aaa00f03640ad50058c721a223afc3a30b6a1c143af422184b208823cec1870f393fd6027818f1fe9400e13082008a1713741d4850a9f83030403345758a061f1460d86910cba124c67a8fc10a723d2416784250c3e115c2ba8ea49fff1b9c3a985989ffb1f4c3d185549ff316ec31a86869fe716ac1e14fe1884a3bae31f860e9a2b169c7f0477f8d3e3baa222c35b0efe11142f485ed0aba3e7c155477f8ef61dfc39d87311a290ab62f582ac9fdf0d6c7f6c53f0aa93e3e2ef85e11f1d3d9631c83071ec93f962168d1d09813f861ac85549fbb17843224fd9832e35a27ebc5e9087215723abc53d0b4e15541e187570f510f163738741078912ce26684ef09653f5617c809104a13f1e17e83209b83387c71485951c6136f6785823690731b6477d82a8846f08dc4318613107220446de81b910a637047e387d30dd63f4e32c885e9f8f134c266884d1f06214211bc811107208dc00780191f8e161c42d858910ae07d40f381ff1bf93a3e31685411d1d3f4617d86d58c6a1b526d6c2391b593f360f3855e9f931a640eb4fc7814e00641034fc589323d526dcc4e31b713f0621285030c6e11da7dfc5ef1f7b1d6c2204fb580ee005c00780790212060a7d8c4eb07ad20562d58814903b136440e4faf85561cc43ee86429f5b168c40b4fab8b5a1a227d3c077001e01ec00c81f704a53e9603b807b04a13e862ab8f9f8e761cb2785c2f51e153e6e14f82aa9b83189c3224dbd8b4a217a67ac4e119e908de11b8f7c905b07940f3882c9b7301f403b841507ad21d629f8556903b01f403c84ff098920562d28874846f08dc0538019040e20e440e807d05ce0bdc195805503720ccc34c861b1e0e01dc00b800f00f6006403c81090306132c26f825103e23e6c43d8805102a03dc0f28db91b7a0adc6e04f9b853e200c426885301ee0aac7c38f9788fe3e4e21084429f0701f403c84db1f053e4626a86d89f1f110c7c5c2ab1f0f1cc43bf4f83884e131a7bec1b105dd3dce03b807b04a53dc6007801903e13d96349868a8aeb15d43074f63893a3d7e34a8f5498cf319c1294f578dce1cec2aa4f43801e00640fb46b78d6e1912785c07700f63c2a264c07d00f210b428684c8905f202c2d2882e9a6b1cc47a146b78d6e1f7225ac4ef096932ce03e8079077710b426343a5804a018465982b2846f3d2400b80a5024204ec787884d0c2e20e403b807b074a06cc42984d3077619c417c88111eaa218c23e8e7b1b6a38ec69a87d3046e1baa1ddc07700f2060c33784eb09be2124428865b0776218c7aac6310ca50eee269861700fa01dc23e8e7b1b6a39a43e983bb0dd53d4e68184409ea3184c32187d31e8f1e8c37585e30aad3d16318849d0d32194a7a1c7dd0c89074e13a81d304113cce13786b89e4301140494f0d8cae16942d78f329dc319b433381db83b2076c3074d0b85f2342a768c0cf06660a6a767c3ad1ec23b1e26e8c9a9b6f) (ReplayFast.packedGroup 6 0x38147008da71afa00941104bbf89a6133c5df51f3a3e62c5251cc625147147de143831ea3eb2efc2108baca16742cc5008a3108f6286a859d1f52166121c4fb51f593f6120450a51f3890e2bea8f8ca6f0902295a48cc4cf163d242648c88f308f62422516ca2f146628c45168f16a3df169489f4775899e1dd28f6c41907ad47ae31186270c4a2a3283bc021002a151483b4a3b890e22b2512ca3b09de28928f4c48d13f5479e2748103035e3c840c14a0d8b5628328f2c4d5099a281a8f1c09d014a06fa8f0c07900ee060a6b6c0751ad93c1630c8f04a3bf060c06181be979b196c32c8bcc99271f74649512ba2560f628eec61d20dd3fce1b7834307591ec63d88ff2a3b7476c2d185a5131d476e4df85ab173147662018ff2a3af122c2438f0f11e92e5e5cb85a30b4a26325cbc9bd0b562e5a8eac9a30b562e0a87bc41f0bda43da811d0230d01474e0f282a8a3a313a48dac4252369473e65590cd0fa239fc254c4a922f9445e88882fd204543de88b845c897307440f8415382a612e238fd0f70e3d473632b865b179d472e0f29150a393189c89f517b8cb645ea7fecffd136d0d1631a8344a38f0d0c755515d8d1a457286bd0d70bb6179c7d751c59956470e74587d30bd640ea8e0c5e120511bb62d386eca37f0bec78c51bd88f246ee07a8ce6a3733e7c6a051b789aa13345bf51b5892a115a8d9d1b309a213345c651b3977e13545c251b19df60ab28d7ca7b164e0bf45e851ad8c7a152c3074a1f9412134450f412d80be04b28d5c6131fed435e30990d69617100c2904b0996122c2c2688b1e9613133426a8b08a2cf184c642515f9d12190a86bd13f0db2178486b4e8d86a603d48b38e8c8d0716848af451d85fa436c28e83210ffa1a0a8d4cbd709aa2e4a8d3c04b008e11725c7c619171d46961438e9a96eb2e842688b74a3472e9c2688b7aa343168c2d08b72a33f403c75583eb07ee43448a4519d932213344c951858b4246128b5c61922d5466e30c86ea9e333c643224f4f8b4a3d3a8ccc5ad0506175a8cbc1e919793a862d08ea11fd9465614183229e9f453c7a7917ca32716a43754fbd9f7a1ea278ec4eb1e39464676a8feca31f07ac76b444381ee110a8c6c39719a9462e23d835b088146263fa917ca2df0fac8b74b87899e135c5c351878ece1d1a8c2c53f03d2155a8c1c04b06f94606272853899a7334c8a7517f8c4a44fa8bec5af0c5219fa8bdc4211ea5413614f904ca2f30d7467c517783ce3a2a5bec4cf09ae134c5be5175899e134c5e0517381ee3e3a8b8c091193945be20a900ea2db11f453f516b83d644e28afc5a512e13e2e271915e9073186441c44499f1611228b4c29f0c5a1ab249ac5a10b4a24d28b3cf9f055d459631e82daa2c71d2465b4f538c2e3d4a81ed03d1cf5458631f811b08ed457e20a8538945b28cc2d78a2ca2bb18bc3435159a29245628adc6250c8945668a583aca2af0ffc2d685d69ff7184c7fd515588fa44fa8a9c1eb22a30a7c154514d8b4245328a4c021002a45228a5c0af0146452a8a7c5410b5e1662683c5a50b4624b2069c0d305352e3e683866493172e3c2d485a713152e3e4d885ab171d45362d285a31311452e14d9142a2930d441a19076a28f0de42b450bd88fa3e3e7c790bca28b168c2d08b88a2870fac1fb85d6a28307a46a050bba176111a89fc6191909340e6818448a27b0d241f983aca277168437550fb884243ea89cc6590a7e168489bced50aad40f614f903ca26b09fc2eb4fff8cb214fc2d08ffe9db7150c76d513389ce0f1c1f584570852109c7b051298cba44a2898c101004544be8968b55091a244a896c487091623ba895cf6108220f6a894c6370c1d329627383711949449e17a8d3aa24b184c30a8a34a2471a3486050db85fa436a890c01d003e08ac0578f60a20b02ac0569104a23f067418b511d803e0054084511b8caa3b2c17f510d8c3a024417c84eb221a19e4863c5d1218d44666bb8f2d0305445e07a82aaa22b03dc1554c498c363122323c0f70c8d32062d08c80993b11f464e8648a2270bcc65e51118c560bf4340510f834e02c2886c61d01220be427590ec993b13ac3e987db0eee1d9464e510b8d261a1a87dc6590a82189481690faa2131d6c3d4510787ee09e4882c22b00423d8286cd0d90fed440e23e848116b142f632187d30e521ddc85e51018bda110a87fc3530ad143f681e8648a19b195c86650fb8fa61912669c62319a61eea87cc7d30c91413e37586d90fa63bec8278644a1ef3bec1575047a08e1f4a259c4210965335621084b30c46335287ac4310c1d43ce317900c8eeb108463e8775088143c608e90ef886203ca876c83507b5025e05f80969d633ac46ca50eb802a07da874c29304a934ee30d8d3aa1cf011c12a50e5815606fa3cdc79b0c91438e61f8254a1c315042cfc5af0b3d437e6578440a1bb1cc415550db992a39ea86cc7d51955435e77d82aaa1ab184c30b8a1aa1a7064c05850d1852a4232867c37307b5433637587d31955432e23d847d16c1432623d847d16d1431e2b38254a18b1cfc12a50c388923e1c1574ceb8c2a33aa860c62f0d1542fe57085af15cd33ae32c85a119d542f622190bb8bda0aaa675c53f19d542e632b90b78c4632127fbcff70c9142d61758d32a16711ec23e8a008ebf195c32c8a3a8ebb)) (q (ReplayFast.packedGroup 6 0x18741bc802102fa4b2c12692210456336413b8054a59717443698678a4430114048837900420be4126822b0156021c0df50df89da4a42484d0df121248845d647f38ba21b4c3f95025a58640945344f319e1e3cc2964c2770343068418b52c199563c5c3ed8765137242fc26a92c10a413cc60228091110d2cae0b384c693e7195c9638b3513e62cac5998b110c3245f426a85a31e614b1e78b92c5953a16bc54d52c399563a9c3e882fd1cfe29348be8a4aa17f42fc57152c18cae188c8b389b90806168c55749b993722afa95fcaf50b5e2bc2738ce710cfa395a1e2c5a30c2e100c1e252bd89a613545bd47418b461d0295dc215041e3602944c40307290ca6058815f0332130a087c2f92512187413c810f045602b41fb8021195201541948378a57318fc21882a50c1d4ac6958867e865313a419452b789d210ac011810108b14ad623d8ab0a50f120423e8aa8a4ef2df49438b2aa3fb060c0d38f2c966f2cdc58ecb1d23f949d693a9276a4f349e457352b3a2c210bc1c452ada55a2b3a941ca31144e13bc94152b1a222291c957c4ef14894ab6560835715614aae4eb89d506ae274a93bcb6d06ae2eea78fc63f1e3d49d656190fd24ee0d5c50150718c9249d48389276a3f74a8472c51f381223ec258dc11b05a929d68fd8a7495ff2bfc5818b1b08f62caa57fd1f3090211f457f4b3796da2eec23d8bdc963b120423e8b5c960b2cdc58284811639468e8d18caca5531ddc953cadd20f62b42943cb27250d4a965498cad0fa61ddc83d8a949b13388480d8d88a547012408452a185fa293a94fcacf15b62b045728f1115612c9e59384ef16554a7654a84d1152129a653d8a6914ea29747888a82a5371cd43fb51a3a3461f4c3bb8a4320f6291294cc0e701d2183a94bc0a3015a06fa94ac067035e01a2887c1af221d4a4e0cb8316a523137c260528f853e291a946ca8f152a2a447888a92a4f32acc561927915a14a2e8a88a509e133c2488852898b960932943cb11164e2c6c7888b02a50b43f45ee5283a5064a1486c8a011436283c7888a26a50b280c5148a111e222872941ca311e2e28ca940c4ef174a2d4493c8b84a4ff194472f5279880649e293ec6450fa61ca48a88a47148a294466a8a4295432a5c54a8a9319aa2a8266cc4e519b149ee3228cab147149e61ab847b1cf1436686c9040a4ef43f450e5275a1fa28a28d1c2fd0f011dfe272877e85270be4043829304a12e1e5c391a2874f0e9c762527387ae0e9e63983a71d9949c69388481090a2262938c979091a2272937d26f09021214478526f969212344834afd9626120457e526d86b64642935c9e724d314fc68a526794221344514459d84360e5c2ce4e039c0638642ca8e1ca4cb14fc2cc431984e20c62931c2fd063d496e1ae925aa4c3140c7e042cd8d220b3292fc4e51a211c8e3918240a4bb497426784d116f149765d284d71709496e1ad8b4099330d647e644178d223262207c417081e02c292cc4e908b1495e2778522a4ab169486651c185f60ce249ec93d1335423e8e085568c7718ec30785498a92423a927c0f5249d49462d49250a493185492451778a7e16848bb52538de2155a8e2c6230b5207ac8e252518c2a07ac36c92398ece3bec15782a901ea17ac91c845ca49f0d4c22f4e898b423a224a7c47919cd24f64d384210c2624f4826894ea49b1c743a249bd8b5216844de524b817e1022924c1eb1925491e34786888de31cec37852458d1e401243ac8750c914136313904c9d13190c43ace8910e9490e2e186b48fcf1f9c3d0517581ea48fa5d7d175175d445614f9114a483134c2668ba6a47f1254673523d83d224f291dc4e9236a0d4c81b4e8d892a46d47468ce6a20311fc07b86d91e0a1de4880523986a615723cbc7970a4548de269919c9e133c248a852358206128422c52338b5e25ca2cdc53f0b351c7e0f5871f047d48c61728652a32319648c847238e461eaa917cf9f10e940a68148874a45b133490c4d478642351c155456f83fe15ba915c353236948a61ad89f4931745344c551398c2a44e2913c47707f21462912c0410211488e2a08fbe889303dc224522189122d2a90fc0ad083948762d684ed22b9486e30990b8a433458c332521787ea403a8e7d1cf19a548561cb835307a50f0e23d83c29e230d5c201847b1e2241ea909c7870ef241ea908c4df1a21483e1ab8f52a41b13ac688520b89aa134c50252098dd61fd433f52078cae19645f2520587ea0eb2901c4d521993e5e07b8f968e2f0a7c78246a5838a1a9438b8c58a2e726ac85c4d07890a45ca657c4ed0d152e764c390cc96fb2df45ce43c388420d5c20183c320f60e6c3bb8a25199d1d06210839b08f60f0e1ab840308820f0c3a0877a94cf189c6574941928216ac2d1894a9283299c2d28940995f32bc83d4a0d86ae41ea4cbcef50c85260e4c185ab0b46265a4c1cb770b4a260a49ccd07141a24e28eac0c301251e9608d87a4973b2e7426a84cd16dd2e765b884d11739473632c91cc9927324c39882a90bce178464249aba3aa168c2d28984896b108425a49879356168c2d2898693572e2c2d589aaa40313bc4b651ff8bce0aa27eecfdd0551437e8ff8908a19f17b42f090de811f13ac04790cea3ff11fc2418b5aa3fb2ebc2438b4ca3f72a0c23d8a5ca3f30a7c31382bc8443) (ReplayFast.packedGroup 6 0x19f472c4b5d88d649e2194c313213a0a04194415f82be130a5a0cb7d16ba2f445618bbb17ba1d045f243c58a8a03542b4824b03be160c30e8d1d07892cae8a1900e878b0be43038cd9053a1834043809100fe2d0453c85d70cde2cac1c98b3721660aa439887dd195637521c9cb7d078a2f641c992bf19564b043ee867d0f95289651284ef0b5e288a5a0c2f902fa171a1c9c393255a295e52b8b4097b32a4c5478a97152a2a743a08a90872747341c98b4117b64a0c5ec8bad23ea18643149222968343f44ed439394ae4a0c1548b410e5a1cf41c984031581295e78b90fd09de27621e2d285158649d483883c494ab295452b847d14b903562c180d496832d2c5b48b4125aa2d42638c63d0fca183a62aca03207a297a627ce7d0fa61ca494589e48bb3009c03042238b2a1d7206ac0d5045a01147a2861d044603142e8809309d60f343698c548ae72cdc5d78f250bb2177c2b98bbb08422f422b9d1cd0c9232143e985a50eee2ee483d8bce844703541168c7101aa08b42b982230d36175c272861d02f6171a111c5670ac203541168f45044634241a183cd1e4202840518fb7189e0bac1068d8884470354111836f21e9088e11182eb0626159c06a835325ba37e471c8df71c9f4a8454f4df78ee638fc276867d25b637da71fd2c3258d38e671c8e0d045e39126fccaf9045a0bac02283531bf20de42758e3f23d619143e98b37255137e62b38f451bf2362271fc1670775385e05783889bef468c9524d899b1235f480d8dfc8447088c03b804501aa08b41b78f210ac20db49198055137d37762139290844737dc111827b2525088e02a804501aa08b46fb8df900ee1f942b3856106a64b4c1114dd983ca085a111c0550c3a18fc307841f085a088c3b98dd496cb11ec8648f0d16c937565678bbfa56a2b923b9d287158e121c5524223a39a08b41118e551e4a0bcc16481231baa37645df864924821f4c3bb87850ee537667278e17045e38fa3b9c1550ee537566ea8dd9045e3772969c077008a08b46fc87e50ac2187431f92cf88c6183a5dfcacf177e4b267a992bd8b4a2bd2817cba30b5e2e823b9c67d217e1dcc81752418c921f4c3bb8f1724824aee563907b15a54906277902fa05e2b12792d1cd175e3c945f292bb17753c9630986491e4a1f4a5d7d241175d3c963bb84410dd616945dc4df980420dac10480a11e4137de6fc8077008a03542b08567045a48cc049836b0ae63c9430e822d1e9a37da792c6671e4a175a919c0a1013e0c5a6fcc0451bf248cc275836b00ee18fc95e82f30fca0b5a95ec7a502ce18341dd8460a57716947a950fb8c7e1e9417992c8a1eb08b495d4e559c96384c1178e3a9bf312940a78b1a945b07944f1475f845a476c30986490fa60794087c75f145a4af437540d59e8a043c02280d5018a024c1e686d309d618746044df78fca07746f8c0231bd318fc87a4de78c2643ea63ac97b08fa25e206ac10f01aa31c61e692ba989f011403b89bf8fca3f8249ec9c11e2d1f9615192d28b8f171c6fc867881ab043c2b989bf0bae19c434d80d48ae701143f240d5937e043c96e85670ac23d1430e923309d60f44671836b0bae199c06a8de9189e01141a98f4500ee4b6c2b9831305d624f457f8b371bbe4b0c738851f12b524f66f3893c8ae74b6c8b08c750c1a10c44b2802303ba31c40fe8aff1bbe32ac3ee87490ae619f4190457399561f643a786230ae6257a627c167189d37a617992d91b2a392c10a8e129bcf270473a4c719382387472882151b39313e6388175189d31d6230841f12ca31d46ef89c121b1377e4bf89ad08f6266263ac9c125c131c60d383f90571118631f811b244e02b41c440d5808a3d14252846102ce03524e0c95f0b5e258206ad2db094a048c23c83d1008a3d1403b814f0712118c235846d015e02b41ee860f062e31c44e080d503aa0a8c6f4893d0cfa39c47228e551c7237c46ef8259017e01d47b340d58046082406a82a51bd224f433e8e711c8a39546c68e391bbe09646b649c19bee05546f3446180ee119c23084690c1e059c276812308f213ac63a814f034e0ae40578317259e075415189c0a59f008c10482a5138337a449e89c1259e36247065233821e4aea4e0d23312e926fe087861d0b8e011496f809309d6270405780ad062e26fa970c9630c463c5c32187d30eee256c91b84ef088226424e0c04525be024c27585c504fe26fe02a8c54927b47344e089bf1376150449e52df8142028c2e252dd821e089c0578ea2a5b710b494852d9a4e2242296bc9ad09de269295dc0c31e41362695d8d88821f159c08752d58b4645ea969c2a500454b461f7841ca59b09f41044df99e4a01526f4cdf91c7a38c472e839f1bd12d765a68b5d16d62db45a18a030c2e134c2d18c92a50b4a1451943c597ca2db490383c517753cc632190fd0fb6280c3b28b0a821f02440878d09068613a47f98eab07ea109c0b384c2821f0be47a2861d1e62043c910ccd923bf0bcc17f410f821e488479882f91e8a13a430e82f318070bfc6014ee189aa4b32627c19923bd043e9108f31008a024408780870c3a439417c84e9010e024477085cf106a107402a80ad07de313a770c2f9049a175c11584e9084a3b84235817519cd4b3e96192a0a5930b6c96482d6a59b100c29352219e62011404882f91e8a))) (q (q (ReplayFast.packedGroup 6 0x10ce4d58b9c873f06c400086e302d605e40d48333065e2d0418e82891efe12941cf82b11bea38ec6e685c71cb10e7e75481211b2a37d47168e3b1b9a39646f28125073d066e0cd80eb02410f0e20e85d68513007463b40018d3a0bdc06a861d1736000433c81b1036a1294035865509e6156496c8239046a165c2c78291044d09761a18022843f175c1ff8527130e486a000c16b02f206d40d884eb09be132c06a82f71736173c2198b9b239a173c5dd8b9b0002160c10f869d0b96470449c421fa33e12942c191cd0b9e1a7449c82fb06720a44113821f04ba2e5c4d283c303ca387433e86b084bb32b43ed87651812148a10fc9872436087a000c5cf06660bbc158919f0002057659b890919aa2e72000c5cf094a12d40ae85ad0b922f6c5e891cd0b9e26ac5cb89a5250607947058e191b52386c6f68dc30d620a2412e83e5076e03640c4800093573c5c27789ab2199057634e831d0bae0ffc74f841d215e057225ad1cd0b9e2eea0aed1cd0b9e2f44513815d096a2e5c6b849398b9e2f7459b8df11306377c49c8b6517492f762e78bdd17a3173c5ed85cf190a2f426f8c987219a2b9266ac5cf17a2260e23e898321992f768e68bbba3b63fdc0a4cbbb02922f72513cae5130e173c85c43c39436283c51383c3140132167538c0989de45ca5f2c0130042451a5edccd515c92f4649c8ada97370a5412a4b5b91a2295e23e88cc935b2eb45c6835716b505265f28b6d17361d045e840d581aa1a7430e82f7029213a433c865f0c0626b4671919f00aa3d1419582fe935b03540a48f4509d205d452b493989de4a7a10fcbdb135a380a0a4c0d5029205f410f46ff84ee08aa219cb3725b210cc48444b5a39a335449c8cab0fa61e143118263190a260c4d58f8f0dfe12d24d2c98d134a266496b8c08935b26b40f28a30927324e485c4de99382256427790d899ab261c85c421f8d3a0bdc7a2861d0cf2180c17f85691a122a0a0d6cf4d0359052606a81b9029106062ca821e82933fac06a869d05ee3d1430e858319aa06040b6867905fe163c0a484a51aee007c0718f2a8293197c2fd8605095e048c17081490272427427d857d073e489c23b81a50801335606a8f4502fa295a3d6c77715a22b7455987ad1585334e20e90d094af3fac021869d05ee187433c865f05fe163c52b81f10122467c541c32b00a9295e27b831d039615f41308a39095e06c419582ef08020ac437f4a398042007432f8f2d1eb602b4517cfb700a90d3e1a783aa944b184c52b8a25143e28bc50485a32171046626a90fd14723cc206ac0d5023213a4212817508b929568f8848714a929a693b8b7d235e0bf454184ef14d13026788897e8e571cac1544b5d9b2a392c1098e2c8233046430e8f45036605ec91045cf8c3243522e3c2630dfd05c613d82088233173c08c80d50b0618742e38b5d1a3a05c22e2c27f0b892ebe65587dd0e9247da0b8c42d02e12d7602191d482e3137c32f84c707a605c441a4b3587f20e22599c2df05d50576721867d1c8103ce0ae819501e5173e59980d50b0618742e74aa1a58a1e3a1e2caa10789173e04484eb12a2173c1e58411166a0c4c5938b5d08f24acc5a04b5d9e8a065c0bd81bf0cf20bfc0a7865496831dcc484495189d6254215fc62b057d2cd602a906c9667171c021811923a9250659b894092ef0794900896e8b8f03542b4817d0c06187460480d50b06171c2b4854712ee065c70b8316964f069428c80af062d25de3058f45071202bc94b82090f4a0bac6c449519a3a0f4a4a0cbaf239a476c8d58af88fe732ac3ee8749196e256c4ac8cd512ad171e08c80d520ed164671f84ed25220e5c9628cab0fa61ee44a88a9b153a16362a085a50b3111ce17e8941149a334c5254433a4aa49ba1e2c977164e2cd47a78b328503188c6558e812561046606a85830c3a0be404882810232139434d8cd90c06197c2b48eab0496171c2c641198232151c140808d012201dc1e2839300450f1608c856301220a0408c8eab0a8e0be42c18f450c3a0f143f9824c878b385c115439389be0f1208cc0d50ad2092c0f681df0502023404882f90b0618741c98aff166e10cc08c84730cbe10b430783830c7e13b49614473886604648598aff00ee3aac0be85c708e6199c2c6cc330bad046603b8909004604640b380fd21dd11ce65587d30e5245441548df1251e4abc9614433a16611e47a28077053a0aa439887dd1956242401187e5023203f41758150872703542b4824b03da0a0404680910b0618741c9838918660fec80880af015a0fe42eb8431062e199c3078de908d60bac93c8e591ce619f473a43c5886605841c19205098d0e4e06a856903be0a04048858300fe0a7489e838907f24b6c1c9438389be4a4426183ad02c23b62140c2f91e8a18741408cd906970bfc0d982f285030f142a280d50ad2160c30e834b085e0d24140865f069a4a42140c07705f202440438247049642cc1c18a79069218642178b3703be2df40be85c70bae199c30786210c7e0c4c175909d050202c40d3890924de433493e858d0b2238f21a5c3c50a8a03542b4824b03be021c04882f90b0618740be8349069629e42e385d70cce183c5a0847325212d065be8b5d16822f6431f846b06260bac8fd4b5d96fa19243e88e7f16ba2f6496086210c7e11ac18982eb2562) (ReplayFast.packedGroup 6 0xb2c1b6876323ce4a5c1c4476386ea0db403c8479256e007479680ad1d450dae302845913563b9417f42cb96fa260c165896283831874876408f8b061874047869b000203540e084151d663b141b5914b18e63edc66c84fd02d23b3a0e0c08f038216348ed869b0002456457c8c610c261d8c9338ff68ec72b0c5798add09a245fa113c22712c505be21384c702de11720e0c001011e1a6c8ac81c112c63184113cadb1582134411341c18002023c34d915903821d8c63087b10c26088494e90b88ec724f42768ddd0b23184c4b0895912aa16444af45b38c2625cc4b6897512d216462d191ce8383023c34d80010382456463043298b2e16cc27941c1838200043b185cf0b220ca43d8c6230c861e068b187dc8653088419490b8838307043b1d25d1349070604780010d36456463086230c861f743a486130382188c32187d30eee255c83d89588ebf1054759459192ae25541ab8952838332dc0e083299526135c54841c1995a1f4c39490b90b562c1c4f490cf23a5023e2c180010382023c51380d50ebe0ca42c88af88ebf07040478af906de16468ed858d0c262b0c7fb84d515cd163632c8af68a4b196c56e4473885211720e0c583038110ce1ca8ad309a22ae21cac4cd09aa2ada0e0c08f144e000406a81c106de0ca61ec83db00fa45241f584192256109c22e8ca50202187401185470ad210cc2e985c904520ca20e0c657000207041c1c963172e2a7c57289e31582186426a9218859746cc113c65715ea278c5608adb0c320e6c4cd41c18382023c51382271f06109c22e8101020e0e0c1ca84731bba13b478b86130cae0b2a239c61d072e45240118547086611cc5d74395811e0004113913d1bba13b44f94383944e07040478001044e109c22e810702023e0c30e893d09da37748a480230a8e10cc2c887f317b5070632b808f06a607044b18b9707062ac457289e31582100c3d8861909aa0e5c37585251bb90e0e32b8af515ca2b0456d839b0f61070604781c1044e377427692c0859726e485f85ab09aa42da113c75f2582184c113898715c62b4c8e78ae0844f25bc2778ab6844316ac2d28b0e8383000465687dd0e92023c1ba836d06a6035430e839700fa3fcc7559205015e028c10f865f084e0e0c11380670382151c2b383950ec616343f281dd0c1e0b2c2b98323045e08823b1c89713821e021cac7d90e7a1f4c3b183948f632ac44f18ac1080618642d584d50f6125be30985ab24051d8e3b18a91152e2a3c26a91d8912f1fcc3f28fe10fe50e564b4896712de100c1ca805f1e1e225a292c4ed199d023e0478af90a4a023c9038a2701aa160c4bb83d9072e258c2e78acf15ca134c4cdcaf50b4a1f8c39c914f15e125de047920706a6258c51685cf159e2b9426992c90bda25dc15489e292ef1cc495e86648a4b023c2928af8927324e45d684d516f124e626984d7171915ce71b8dad1c0114962e7808f0cae258c5588ac115ca16ac20184d51ae10f167298e630cfa399212ecdb318323632087c07d04b9023e51380d50c3a19243e98777021e023c1e2865f17a20f5c41a8169077510ce32f8b64878b289c06a83c507b20d4c2b9899a878b289c06a914922560d4c953408f821e19243ed87650b06289c06a83c5086613b478b893d258642fc49c808f07ae0ffc29084d3159616bc566408f89da01f48a4808f07fe1492047c65f0c3a0f6c047856116c924e678b8613127242e429085a507fe2b3456c918d07ad24e626684d3205d10ce2198bd125b5163632487d30f720c4c71f82eb12720bf433e8a4d0b1a292a3f9c2fd127d10ce0878583144e035421990328ebf37a44ad4433878a0e5c3f943c5821e00042c18a2701aa0f145e8875f25b50f1632487d30eee1ca42c183c5072e0f641a9843312ee4b1c55082a90cfa17b4920497792ee079449e443393d641ec4f641ad8b2e01540d68558821f160c2198a7b173a476c4b28b850c921f4c309810e973b29ec2198583173929ee2199149240a29ea5edc781175e27024d3cee50305266e4cd907b134d2f462c18d1c97930274053829a977718742e985d10cf2197c7db900f06d60f6a5d2c2d70f4a0bca3afc4ed258d043e087875f1586324c26b8ad0973b4b045c2c4ed25b52d963f2842d1dd52d468a483ac843f02bc10f4a7b885a44f4948443396fa10ca513c4e909ca289c27584cb1baa260e3098b3713062e72513c4e509d613a426f84cb0867160c21949ab807e4a524a0c09f243d10ce4a085cf17a22694960867d086526965cb8acf255a45ec56d49399c8a36cc11c8e0c92132d445e48ba5170a29ec1ab81ff1c651ac614382188a4f02ac7b5421f81460a6a000c1b90d3a0bdc06a861d000213a433c865f0a4e0a547ba821e8a4f1a7430e82f709d219e432f81b1036a01ac27985270b2e16cc02a91430b8f45247b045b39e9a16cc118858e8a4f3dbc02a84b5872e1b420aec03117dd000634e82f701aa1874000815d0cf2197c25a82951eea094402a9105224206c488c44b5836212941cf86e30caa165c27992d90462163c114c1cd04510e7e32f8f6f043f3bbc02a415d80020bdc06a84eb036a057414a81ed04a208ac057827919a5057600081b109d6137c265839f0ace173c34e815d239a173c25284b5043e2e5c57286b11ae20ffc940421f995a1f6c3b2821f0b5a)) (q (ReplayFast.packedGroup 6 0x121c5d543c59b9a36540928de48777021c874438380ee01f41ec4373823a3ca2110c11d05b507be08d916103db183467841c1a3ca287a08cc4cf09ae21c206ac4cf22f5023e52a8a748003023c17c800101aa046427481ed06de0f6c1c184190b223e8c17f82f906de13a40e041ed8b06046404782f90002035430e82210b2207bc1c181ed19b206cc03482fe83db0354000808f05f2046411083830b2207b40f784e90c3a0d341b9842b08ba115c0818fdb05fe19e42e8825103a60eec1e1c19719510eee23682d4870713a41798103029e117a1b9c08f01aa0be4110859103da00041758119069a07bc274861d0856117422b810102063f6c01182a705fe1514235860e8443023c17c811901aa13a41b68220869b13a48f0810323c5088630e8567218e095433c8f3b0cbe3aac36941198b0604620a4cf7900a9046604782f90002035408c82f3044213ac1a681ef00d20bfc17c84eb02910d3630e8255052e01ac601422180020464179808f05f2035430e8221070607bc0f6806905fe336433c85d104a208ac191c0a121c909860c1825d83263cb2110c00102320bcc04782f9045a035433784df09ca09740f781ed00d20f0c1218f3304c212942e58b410441098694b900e84bb0be43b142219c7639a47168db51b2a39d413081c70b2a1f5a08cc0d50002023c08c822103da13ac17c861d04ba094411580a11f460c8c83a83db106a197c17f8ee5224247f2191c08f01aa000408c85670441097606a8001011e04641dd82208293159c0e0411981aa023c17c83730366097412a8251039a074c08c80010456028405580af04ee09e42b38fa302922be47f28acf08ca2efc95f8322829324e40e981490a320d3458d90fb134e0a94796434d86260d321b9c0d5011e0be412e825504a2073433784e507850d361758a69078a242472d84ef1359097604782f901aa0dcc12e834d0b21097608c8001127a023c79986c703da07bc1b9828f01aa132c26f84e5253e13b4091843108c209749498b1a88c310bc1758ecb22c110c627284df0996048c218825d1e3e2c6c3f280a5062d09762e5814924ee0c4c534825d1cb910c627284df05d61184218901088c33b2c23043738ace023c06a82f90ac22f9416542819c4a08446c6422189d60be430e82550b220a5c1b98067059600742e886790cbe0bfc77291fc82330464275808f05f2035430e828103da08842338251045602847d184b307b620d43b9911a896704642b3828088cf046414083bb89d60d3604780d509650886275849b04410a06275808f05f2000406a861d04a609542c881d3052e0a3c1b980670596076460182eb112e269a08cc08f01aa0be4140838303da07bc0ef80010c3a158c2b384b303660be4128822b04f209dc05780ab0142074c03d821b07861074333811916361eb4216846707764a440b082a7069a008a233c42d0ee60eb400f82a70c1e167c27684671221167e3b98c9b0b3e2b9c6278c548b3f0e5c32487d30f7216cc87e829f0bd629342cf8a4a8f5b47ac3b986490fa239fc3e9900f16fa14643d683c517b24b049588e710cfa36dc4dc41198ee60bac4d387a5053a0a947968fe509da4b04561811915cd244696092788b67067c95583c489670be430e86c70ba24b2c33c8bbb05fe0fd468743838b22094c03d82550c3a15842e88be5122219e2191ce511b3a084c71a42818646000427284df099619bc091808f05f2035449e81ef03da0e0c2d983c30d8e3ccc2b382811e3e2c6c30682a5164e4584808847909650a0600080d506260a0412ec5ad0506174c81284ed1ce219f412e83c4927b023c17c80d50ec70b2c2a3c54717c90c8e27287730002132c26f84e501aa023c17c83230b220e0c3b182eb096715140ef84e509be19a430e84b3053a43f451292c08787094411580a1015e09e41e147638002035404782f90646164417585630ec5225e88f87a48ec70be42c881ed03de19a430e92b9202116ce54b8a9509de4a322c8c25304aa15a41478547045512ce31f8c388647139426f84cb06460e0e59b87ad21f10c8e04782f901aa0c8c010856705950c8e191808f05f203541bc81ef04aa0a0c7f38caa86d746fc3d243238002139426f84cb17b10b2e1298255051e08aa113d2130965023e2c1808e84431a6c66c84150cbe49cc29c408f85961a6c0478479144e000406a838304422be430e82cb144e225c113822185961a6c0478479144e000406a83830002023c110861d0596289c23c836b02ee339a110c00104420b2c34d808f160a16348ac8c6123b6184c5c386eb0e8a06cc191828724e10886165869b011e11e4513800101aa08841c1c4151d8a14e48a584fd0b8d0886165808f08f2289c000861d07060dac110817719f508860008221127a16421b5ccd906d6181469042218b660884309929d21990e0e30e82cb144e225c165808f00020e0c3b1893d8f0232aa44bc65f19b21fce0b487b189fa326a3b1c1b324e10e0e3098afd0b66088486684cf09a22c1a165c2cb011e11e451380d507060dbc1ec913307b50e0e1658a27011e375423c877306de30ba165c08f05962cdc57c91d715cd0b2e32b800107060b2c0478479144e1dcc2138cfb1a3a059426342cb811e11e45138763185e0b2a3b1c08f0ec60b2c338836d00020e2410f8ea52116175a3b1c001011e) (q (ReplayFast.packedGroup 6 0x21ec268886c8ffb1ff4853426384c624225f2c6151ffd2f5605380a5046e0c42599c1e9208e32aa518cd1d18660f5a153c021003e0a9a4dec4e905ee25ba3f7c4e706de41846714707816e3a843d585e121b91b1e8af80b68c23198c64b43b18cba0ec22c9c65f15b1124628687ee86cb0d7405b4019803201ec007807718ce08da0e4c7a3036f40ec2f5855a8223169c57e40fb822203ec71c81b708f203d42f8861b0c3e17dc8598d0f08ee0fe427683650392186c30e866d0b1616042bd85d701a2107423c80d10c3e186c6d485931b6617e430881b115fe0bac3d282fb17ca0c347ea8b370b1a3a9c1908b4b137a1d1421e86ea839319cc33a80cf23c217c42fc861b1d7a0ccc7608b32822306dc07d861b1c72187c85984791a1e17c42fb847707f20d9430e86750b1616043638491072204446748ce501a210742e987df07a2012c12a8cb11c3a11ec5184111836e06c407d81b70c3638e430f90b308f2343c2f885f708ee0fe41b286c709220e4430e858b0af616042b581230bf22bfc17582b10f4a0bec5ea81c90e0e3b8c1098be901ae04425f4cc8b0ba631fa0e4c211040207241098bea97ab09a468f85d31ad51be666585d31971124630f8e390c3618742c5857b0b0215ac0db814b02462fec6028c27182e035c13484910fbe0bac02582b1180204440e18be88d8f11e42fb85f10c3618742c58581029611dc1fc80f506a60e3c1c58c05183a034420e85d31816083c60081f3213e261c0488df08923052c30d861f05c20cac04782b718250d9623c80f50cea05440648f450d8e019c65e800f007e349c21f90e3146103ee0db8139026e303c71c8bd51c760d9469780bd01f638f21b2c1b7027204dc6078e3b17aa38e470c80fb017638d207dc1b7027204dc607802702460cc4030800901b21af43608c9f0dee3d6437c816706c20d9407d84911876169c66487909c33187430d861f216638645a24e3b981e187430d861f07220e3c2c58d2f1a4e174c1c387df144a012c6c44bd5836e04e471c861d0c36187c21f8e3b1c7a12048598e1917a938f630d861f216638646d94e3b8272187430d861f2166432c70cc1e91c3138e60d981b69c6b174c6864d358c4e34d48a84e339456079c4994e1d83d207944d44e1b8ab637e62f582a89463079430e861f1461123e24780608d8f187401e81f7039a07cc33a8f450d8e0942518c1e9132906de8048df9036e1214245812b0c36187c60782f303722b1a0dbc12b036e28c430f861b159d06de30e861b0c3e06e40db82f3087e303c50d8bb30dc6465a0dbc61b03720bcc6938c0f036e420a6fccdf90c36236270cc61d0c3e349c65e8e17809607dc701c02106f937e66fc861f119937e624088c89bef16a46644df5871e0e446a74d1f84d2096c68f4df18cea19cc0c184bf23f937b60c6906a9bd314f47ab4de5817a225a6eac5a12321373628387c48ac7189c2b14dc38a2a40322c9cd0f0b2536de30d861f216618746ef81eb1b6b2ecc8658bd49b3b12046ce4db38c3a186c30f8dad96aa432c5a24da98ce6187430f800f003601dc04e80a919660df4895841c9b3b121c5d44d718c3a187c3ef4a318c3611fc07b8a309a1f17c42fb8199032a11da681c63d05bd15be316856e99f33fc46ec4cd58c3e0be47834ccf83ce412a664c1eb15f932be93f8e78993733e465348678026219a604cc0919cd325e0f48afc992b139c1b7845684e70ff41394c858c6e145c345464f8cd609340d6432d8c9e0cb263bc61f0cbe136c33c4c7389de410262ac67704a1313e4ae81e9124d30e6517834300a930d62128cc894cf11f453347e7899e108429f835d21020e6c3f34c2f9fde12048af4c1599ea13842498c098092115a601c41518692fbe13c822a97cb03442088fd897bb1a4c230868a97b7139c22f47fd8ffa3f1a51ac1e503ce28d25eccbd9139607944a44bd983d2079c4924bd180360dea5dfc0dd02b52eee0ed8224891f1b0437c848e975f00940304bad872e13025c6c01117192e76025802306da07e25c6c01f06f52e1638486ce96cb03340354b27807604222fac5f51e6615a2587c34324090b060278051058109f613e820c960b136c84a4afd95fa17748474afda386191257bc61920992bce1ef840883f3012c0fc4aa18c2a3d442ee85db226d131e31285af0cfd0d4630484c3098e0d449024a7b8cbe48421d5c3f5075529d6306860108ed1e3627a815b1eee1e323fcc74f0ff1269629f873b0ea626942ab4a698096043a52ac50d25b528b60cb8f6c944f07541054a258b023a8a50fc18f20d51b7e1c783b918290cc601386de864f0cc4193867893e7136c84849c185f632ba4dcc4d3217926b626a86ea935713a477b49a7a2224a6c77945fd8c1617f416d49a58b36077c10d824c933745bc6394987812241d24c1c5a124c925de27492348b3716842cd496f8cba477205bc5a11fd900be05b802e8b3f1a342cf47b189b21ec22c6c6570b1924f630c9124927318cc34b82e50945244632c8e8e9213013c7cc47c185ee1f0244bc38d005601823ebc0711ecd1eb630a91928ec7185c68146878c2a3d1a2d9c4d10db115d627085748b3f18bc343827f2181164669986788947128c3294563992a1912283c5c1192d12ce1d484c088cf141c806427384e63ada230c30b061202c2218d1031692) (ReplayFast.packedGroup 6 0x1a6c6964bc18b4e16845c14ba7944224c48528a2296a70d748404a298bc63a2a1a2c65d084a339c22b810501fe0e143f28344910b28a444287c49453188c2f085dd17822f2c5e28a2903d20aa4396873b0ab62e9c5a94bcf9f3e156a5d3c35b174e309a5e5c6230c4a160c5e54ba7884a2e9a442c8850c4618945e58bcf0b06188c5148bc50b4217840f49028984f0d4c1ad8ba709263482442c5bb11092ef61ed83d706863d82442c625177a189428188850c42105a480cde31b9604946c943c5878a24046dd812b1af5240609481271af123ee47b88fb08fa2402609c29506712fd6213862319f6117423c83530d8d2c9e2128c9495e7125c673498f9da6472a44dc2fd23ed225e1b4907c84ff09fc75c47a7a06a0a6a3abc8b711b60bf446346a7808a043a261c1d504110e8e1a0908a85773d841d684dd0985081e28f8206856f0f8c1358fa884cf04ec7e1400384ce000a0edc1db0455080606782ba800f0f7c19e83a2800b30f41c44003831a013c15b80031f523e5435380070401000e00180050f4d1c4e1008f5d0f391bbe0cb90868daf02fc20645b7897e3bba287c68f0162141c10e900c80531964014440991420f762d588fc874b16a42d3898e86ff169c44d42b5890a122c5d4426995320bf4524426388d64b3a129ce4f15f1090e73d8a888447143c0ac420787c230320e3c7e519e1069e08f815f8c7e11da0acc4df02bd04fe3478c848053196c56c4017852a00a400b8ccb1b6600a460780178c360a5400b814b05e5005e00b90891a65005e6f880170c3e04fc59341559be234ca0a7c61d02b1050607d8d32821b00541c440fd999a03ec62d406380e6098a014c1a70c360a5417981390282048c07e802918a6059c0aa8c568053069c30d829505e604e40a782eb0562048c07e824500c600a402680fb1a0a323c03981c501ae38d408686e90d420cec30e861f011a02441bf8d51067a44f46ae41a781fa091414b828f052a05d40d38e03038e320c0b38dcf193d071e67b8077009a0aec0ca83dd252e104c0b38dcd1a5e327c18b80bd01b21d5a0d3c12301fa05d4122807700c60a5c1478295045a33dc0e28c6902ce069c64f80fb01b234cc09d81c71a4642c415a8bf4838f320c64f8cf70be217e4188831705620b6c33d86d71d821bbc28383dd201a1c1469e83f50b6e34aa07ec29501fa30ec129814f038e30ac07d8c4a838f186c77240fd81fa09a433a80630c360a5409182f3042233742c08d1e83030fa43ac40fd80c6187430d85d30b1603f4108858119d103f603182950722186c30e858b0422160430d8cdd20ca33b2031c61d0c36071c07e806307fe081c1c685cb0302162a103c063017a071c07e824318ce18747a1828f052a081c129812304460e9462088970d861c5420483dd07c23adc62643a581fa187430f8e168447187430f83b30446012c1bf4223876631041da913d1885081e03181c701fa090c633861d1e86005c14b828f052a08b457983a50782088c30d8206874b02f430d861f074a0acc09186cf05e635dc3894af3817a187430d861f00960dfc1d983a50566048c36782f325461c4e7018715024a102464183dd0575018e0e380fd048635c403146df816a0e92134c22d0f21018e07e8243038e19cc30e861b0b16174c2e5856b0302311c68083db1ad6099403142538c360bcc61d420785e6349a07ec1c7052a08b4618820701f9088e0918790840f071c61880b500de19d4129804d0ce6187430d861f052e0a0c116858b0ba6172c37c8cd1071a0f8c66283770b020ecc1eb8cb105660fcc13486c5205606143ac41c78496088c0e3838d18fe33120e3c223038e092c122861d0c3e023404885cb0fbe331465a8cd1227a0f8c663833d076a081c2ca876b18f60e8a111c24b05061be20e3c24b050602f437c41818ce608b41218c271a9e0f6c67e8d5704ca304c2c0913d0d8a33946a68713038e060207ec7910c3603f2103c3b515e5018e89e80631ab103f6091911281e700ac36f4063867a0ee411140178c360a54079801701fa0bca00bc0f300c6005c05a81751875005e00b8207187e03cc031861d213e32f40148297052a08b400f801101fa0f7430e861f02ea06fc61d851b0826020469786cf0e2a10341c6837d1a4d081e031861d213e32f407980e3002e00742f885f9051e02b475e82d9040e084466e47578eae348a079ce390bf217dc0794e39802e30fc30d861d070e162a71ac18d042235141628cec9c33186c85a4e038c360bcc6344c0d817a30326f8c0fb18d1018e0088ead052a0a5c0314db3829e050408bcc2101f62fda031c01100c636cc30e861b0b16045c00b85f10bf2160416f83871d7936ce30d82eb181d018e0318cca9b53404c2044d718c3a19d430f825318ce460a68fc1d31e66094a665c61b05e6303a633c021002a319a645c533094931fe0228d70984f19cc30e861f06ee012c1eb834306f9304e1ff83db188244f415983b71a9916de13285b68a6314c43d949479392251c0f58a7e97f70bf45234beb85fa28fa5f4c0cb00d507e61be802103f124260098e02911716842d48816904b209c41284cd1b7220a2441cdb910fe222c266888290ff139c1b7838290f713941d848738cb62142438c87b10e61334438487b89a2135443f4825904e1344412486d80ee01ec5f841198232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d406a4cb59b8632d27f3c2fb18753efe7bd8d009f5318bc28184991b753e2e1ae88e881ab03542868a551f8234725eec6370a1a13246e181b517b92cfe2d385a1167d374689e8a549b6718e420b4d57903a13fc6d945df9ea6177c8b34ca789ae0d7464d85dd0bbe3ef48404b459ba2329a552c4851f510b3617b920c81ab2a94166861b01aa1a3c6ab865d1d323dec5558aa712a6161c26785a9155a1b643b390a492f32aac55889530b52325c4e942cd859a2d145a58f8b12f237dc4fb4f9f8aa643f27c5c0d51bd31a3c32e8e990be2005c68b8fd516c707345a7c22b17de09dc344415385f202444c38183072e054a4bec5a90b4225f2166c0d515562a9c55884cf169e254c2d482cd0ee62d8a166caab01aa2d3c4a985a9154e133c20a84e3059a2d8e92489d2969f2a9c2678421169e45c45544b4f954e133c7c589d2859b11e416640d595462a9406a8d5715562d8c6ea8b4e96c70d742d384d70fce37a42c38b6281ab03545514e498e7e09425f2c39b1c9103565558ab1154e2a941ae84d70b4e2abc1cd80d51f3e2f927b0c1b51ec11f9e1ae839b0fce48747244dd586ba135c6ea4f9f8b5a3e7a7d4cdd121f13e7e3e287729bd33dec6f44dbb9b761f127cccb4b24b62d827c7c50d22453e2e6838f87836623227bdc659155d3a4632d8e909a9f0da46a746ef865e1bba1d4c0911a2e0a3c14b84eb0306368420891f307520b2c00e825c9ef30a7c07a8f1a9eeb169c2d94f6d8d3a2fe2602c69d19a91e6e1078c048a471e6c2914cf389b633ca7b5c5a31ff516ce32d85b29937169c64d4f6788a64a8a6c1c2151b053d862308c9e9ebb09dc0ed4f5b9c0a19447054f518cc6430a250c633094104fe187813e996b32d42308c3a9e9f0edc1594e49816e38ce68d89829c3b38747194da78b2a39226d0c07921a51ae633686730a710c6e1178da686230be412a41cb8622442c18d4135807a019c05086b9039604d225ec06f00ea36821a7c4bd07ea0d3a7a3c3df076e101c80980849e63138422f418d87c61032031c18d00c53ca60cc85389b771a446dd43f7808607da1d6c3f707591f2603887c89e4b14f40f4855a97f3187c5fc4ec3966a3b0a78bc48108fa25ea789c1e724793c4621684769e1b1a24139868a8e4716a414381e70e453c1e7838b910b5626ca783c5a90b4e2632739c4ef1ce51d0e3a183209dd73e1c7c94ee58c2a37525dec677177904b6244812c9da7109424b8ed29db318dc1a0810507113b4e22b8ed318693b56309904e9da70d0459a4ecb884a2bcc24b80ff0682115a5f5cbeb15653b063098dd497a3003c5e84ebf8a7643fa4e0c7990e8a0c844e085228a0b18dc281868b032e1fc20d3c505034d3ae603b824e862f0c5c1389134862b19dc33883ed062907be18b81ee9d67168464b41c7814e1f940e347e180961f82756c07109620f9407041c78c7e3dec0e34ea98aee3a8a6ddc68b1b760b32753c2fd13853a7e73f8ebe9ceb07a473a4e8f956a11f455c4c2989fa39420cec50d160a18dc345819d0fe109a61348aee83b718042fc86070c1a076a082c515185103fe07f8105004537462d38dd09b7703446dd4e8b89a6462a60fc199183d3a061f1924a872700741c943bb85ee0eea3f9c4e50fe5001e1da800698831a7462048858a3622120a3c1470f6d099e0ca826686533dd41944baf816a2eba1ccc295073128b61388a2c9cfb049c50f4dc38c6e370a60ac425182939e630b8fbe9ceb16848144dfb8d2a37ea649c61919250e4e00883928e3f16a438f4e7389a63c420b7c4df02dd2e6e17a8b9a9ce3146c91b4741899e1d02734c2a3235911ce1a084729ccb0fb469746db8db641aa370d0070dc21bea72ec0471e251e7e118879e9cb701141a183cd06f509e613c8c888bff17fc84c45b9832219f42dc4e55820e04042a44e518d363e2a727c27b0419326e26a835d08fa326a721d01704a9390624a8d209c7f05dc91f4e3d8a1a3f9215ec735057912862509230993f1a4c64f4e3b8b763fe271cc9bd000138d614a9017173531de17b869d18ed380e17c8d109be342948c38cb69a2f0be468b41dd840607726e8c4d722f1373e26b920e9b9b184c8664a0d890228326e5c53d0add36ee1f8827e9b6718dc20b4d158c2a14f42d38ed51a2935c629e8d149ad71a6c8c04bc58c3e2f12609c2f50d3a304a6acc5a10b5225d26abc6150c2e2d126a7c4e708ad35362298c7e9a5f14cc3d94d2d819e06fa153c2a71879194e32f901e88d318cc172849d0d2a194a16cc6331e2a0b8c7b28ff9060e161c23482d905aa0a8c966409787c6025a695c4951e292d4e29e8b52993f327c3454d21884a339c22b80491a3f0d041bd47438e860af2680c6271ff533f60f4855699ef00c41b08b850105155e30c86e70cca1cec398855699d316a40f587a30e52155e6fc855699cb134c8aa4cd189a618648804ccb85ca12747aa4b0b89aa2c2a663c2e11e3d33162d0926c996b118409f8506993f1a4c19c82730d1131fe024911d06f9319e03f82310ae5316e4fa8c5786ba27da3f8c7f10d15314e06c8330989b0f946e84c4b808e4002623c6d90bc61552621c5a70b462f82620c2f518ed30ee31b92468f2f13bc3cb4c3183d22f3c1574c2b88fa459a391c7230aad309e0d286d4855b1e8c39482ad0aad2f2e34d8e86978b) (ReplayFast.packedGroup 6 0x16843e887330e52196489f9153095a0032211c659235507ee31386430fa61e8c3948afb0c820bc40fd8423162e352458685a312d1352621282f90122329403482ff19aa174472149698c820bc40fd86270c861f4c3d1872915f60be44b48b2913de19648294c5980be4a220fdc6270c861f4c3d1872915f61ee42d0853f209602dc0ef83530b3a189c29f85a103f649ac4f44afb95f625c48e589ee95f7412c494c1e903ce24a23cac22318c213f46288794928f134c4a34969978a124c69b49198b4a168c4b4471ba2ce30ac48c46a98c4e12b432c8c2b0a0a276a28bca37222a247a256c5a11cf61f4432c8627053e10dc89f44238c4e190c3e9872911ca44544f742698cb2340431386430fa21ccc3e987b90e521e8c05b904b13ae454c006419d8c4e190c3ee87490fa61ca421189dd0cb2189c7cd80f519ea06748f7895c833b3524190819d04d1108e27486270c861f4c3d186590b4202dc57d8d0106a62acc4ed84cd0a3a27944ec819d8d1e0672006c037190e14fc32c8627053e3e6c0f18af705820cfc06d800d0d521c6c21184ad130632041328c588a2b145c28a46c78b421b1a4a1c9c714e237dc4a14ddf81aa2d32363ce890a7e1b1c6ddc1df06a61672659c4d51a01154668084cb207a0d4c2a8900081e702d40794ca78c6e36ea1d4c47d194d063617c83a8817f02fc0c6479f816a1e7a514c5db1451041631b8104983f034460f4393803e0e4a25ec0710979225e21488968077004433586690cbe00e401d8260993b134c64e43458c3e0d12623c615188d1e5e26687969857134c615409784be025a3c6c18b0f1928a63308a2898cf0a0c6334c538256314a441cf83110531d630c9168866304ac19849939326377a2cecfed0b3a261a57dc6490fa61ca43d186590a7e401c05b499398ea3c5c243899291bf237c242848111b9237e46f848d15f52df61ac8b76921700a45be91aa91ef0d6c1ac88f68d5b1204246890a886f184c29f8ea1086e1ab231dc65f196618ea83aca7109a629fa6a4cadf099a2b524e4cad3158a133456345058d2214120a9c35302a5092e1258d4887e3272423e89c683970fbc1f881caa0e328ac23e8a16a06b06d465a501b9592135c55d4d599652134c58b4a8184461fc628687f094e72dcc80d8b8892272a0423e8a72856b0ad44894a878c3a40d2537d20b142a135c504494b9296298c26b8a6e929713542698a608b730fa42dc4949950e25242d0894a950f16942d48a868d0735643418b2ca0cb15d4000496f92de00024b9cb310b4a25ca830c4252471414e26a91c8a09f031c128501f8c3e407a826c4e723d9411e56f84d51575177e82385de9de71c9c3998ef2a08f1794220463b885a18ea7d7c627053e03dc2428faea083123424089049fcb19644b04e719ce24674267899c9def143426d8fe4861b0c342e192448d3f139434f8ef6a07744f46304bada29e13b45d65033884a124c0d3502f86520152814c1a50a310dce31f8372a04b125c59350218c8200025cac419082202c24d6c5a70b422e52489c91308fa241226cc5a71359130e26c867883db07b4261501b89ae2ea2111c42d044538d617a8e3496bf187c307866908b12cfe30f865f084e183a194c6d30651117e01d845c86e3310c5c940ff89ce0dc422c845706d203fa1b8c4e7085210ac07f837108bd2cf659e8b3f16bd3ffe27486091caa11621fbc24d07ee0942569c4cf09a62b4a293c0170a4d24d649a89e09fe73f6c17f4b3d967e168c59e4c0989d230227f8c485090222b24cbc623099a13bc4cb4fef982a124c1bd90529fd73d941fe8ff89b77140c6dd4fbf89a6341a5b9c4d509a62dca780c6570cb22f82742c65915d50c1618280b0999344448cc9262991b02341bd4beb86a62ace2499052954713f47884a5995462aac557853f0b42188c52c49a58b422692551c0d51565259e55484d51545054e275815291332fac54740d581aa13a44b3865d11320b347204b618c2a3d5a5aacc3d1dbd259e44c80d512ce136c2c38e3c92cf3fac5558967151e25f430a8f7b1552254c9168aa6960b0a647804b018d1e26aa52cc1fb13a526ae30f89aa9133226434780d50c3e19744d5489991322ac24f3c6d50b1525fe32e868f19a922667f7889892cf1a3c06a865d19a922664b3868f01aa197447788ad12fe226464b85a711d20be45fc497f915a37dc477497b85f618dc64649679fd6259c06a8aab15621a3c32e8cd512a6198c664868f0cba3fcc7f88b0502d22fe24b3cfeb0d1e035432e8cd513ce259c32e80d50d1e3354274812312fe406c2128fbf12f525fe32e80d50d1e335449e8f7b14b2199437587310fa639ec4bf9153140129667bd8e8516c1259e32e80d50d1e33544b389e792fa2aaa4b3c65d01aa1a3c66a84e90246259c80d842512f6122c554497b9ef625fc9288a0092cf035449e8a590cba1a3c66a84e91ef618dc212896712f649448d58a0092cf3dec4b3925113cd25ee7bd8fff12f529663478f7b160229645aa86391ffd166e3d087390b35407e212863aa0372d848968b548a2b14540584ddb8d260cbc7864dd39bb6374c10a8d7aa0270d4c6775011a2a240360ef8ff6a00f0d4c800d0f715ed3ffe37589c09fef465468b4ff393f613344fc4ff193f613544fa487590ea27827f7cf0f01a93fb617c90209fd7)) (q (ReplayFast.packedGroup 6 0x10ec32c86271a0230ac537800d171110ee32c843a84d319648d08d0114de0034134470789aa3fea352c86d2091158e787803283c719642d081e31d41145e2d085058b462aea132cc871306320413286a488af18045f78f5d0d1110f67c188708877168c26b8d0085db36446cc85951b0d0b0649784d3126507ee26a8ab483c710ec7fd412d93ae134c4ed41278cb2184c89d40db81223272019c12d0066036c462848d14b5036e019812d0c4e049c47386450fba1d2406d890708fa245c0f18fc71245078e60d82fb0ac5049e0968485091a00cc5a480db825a00cc3138479084a13a422c8f7913c100ce0938033025a036c45e84811171036e01981270cb204b423c80db164e22ec2d18479164e22ec21284e919ce115c45480f511720db476a848709a223043ca88be81b700cc093812d08f2230c21284e919ce115c06d88a8824f04b4019848d147d036e07a83530e0d00ce093803301b6189c09681e30c8a1f743a48b5b24e214143ab91f683c7231c093c03303c604b4242848b158e189c32287d10e661f4c3948485024d078e09684850066036c313896b0c8a1f4c39491cb13d500ce01981e3025a1904274906511bd00ce0f1812d0c4e19143e9872908f213a467380f500663e6c45a4033806622aa0f1c12d0c82123424581e320ca2aa20f1c6270c8a1f4c39487a3025a12340f18ab319ea0d4c07a80b71f3627f20f1c1e3025900ce31386450fa61ca47cd8d350fa21ccc14f82c10065078e245865911ba132c27391451a01036e096889903f6036c7f888b081b704b4176889903f6145c31386450fba1d243e887330fa61ca417c829f22a23e6c80882c10066036c30e887b119a232c46d843d0b46373206dc659120a23f421e85a31a0100ce01986450fa61ee432c86130a7e321c75081e3205a036c19f883b1081145e28b88b3916211f445945178c4e19143ee87490fa61ca432c86411f36404447d85a31a0210f426a890283f7189c32287d30e5211e432084e911be270c28b81fb1169270e30f8f9b01ea424c302908491bf237c4baca3b1165237e31386450fa61ca423c88de9133189c17686450fa21ccc3e98729025a121444c812709161214563412793ae12147cd8127057e14145684899825a123431382ed0c8a1f4c39482f90c3e13a44ba887b1132158a4bac48b091a11e44fd88dfa3763e6a46ec48b0c4e19143e987290f4611e42128ce708ae03d41a98f9b016e28aa176c12d12ea237c32082ed11ba187c4bf908506261d5c69248dd91c6121c46e4975825a1214549864103f604b42468a5892d30a7c4e8451797d63a82096c12d149a04b428b88d6927f10845338ebf15ed145e28b86270c861f4c394812d13c21bd68e589608a2f04b428b89e08aa30c4c69245178dea189c32187dd0e921f6c3b287d30e5204b43209011222a154428b81fb17562d247708b768aa3189c32187d30e521bd488a812d0aa2108c5d845518c4e190c3e987290fa21ccc4bf855108460bf45f046f58c4e190c3e98729025a1bd44ba91cb13c11bd609686270c861f4c39486410dea2cb40fd89e1222a2c6237ac12d0c4e190c3e9872913c2108e0f49150825b04b445b8423025a1bd23f7c5a5127d1bd651e86490fba1d2465b893e88471bd4096864103f61fbc21185a3123227146838a6092330be4457c4eb12dd108e32086f508461fbe17c84cb12dd1bd609689c3149214fc2d081e924a5154631391511e32083c8fc43c597d602da096c641025a0f1428b80011b861f1460d85c317aa06aa2a3d0a304fa175a28bc4e5095b0be44b743c5825a19041788517095a077c1448d351156151c6bb84a50dc63cfc1e245478c3a1904000865d09d2109431b81d1234e07c2256c12d0c820bc42c18551094a384c2a384eb12de12b4716820d014202ac6a146a98d1e3b622a3c64105e21294709812d0b06151c10584ad1c591546096864109d225bc33580010b06154430e86270c861f743a482f1084a18dc51386a91b123f6c80c907c8d530a0c2e58fe7063d154631386430fa61ca42a881df22a227422a8c12d0c820bc42c185510002129470984ad1c5a083413e827b1875154628b812d0c8200042a887ef19c6041c080887f1945154632c8919235637445844517825a190417881fb0aa2077c69a84a50dc6145a2a8c2f90c3a000432e868f1bd2151c6b182ca8a2f160c84e85671c5a2d740ff85d31d6227fa256c211041e36545f48e4a83f70be4274896e833b0e142c5410fa07e043c8f9412d825a27740ce812d03f6189c32187dd0e921f4473f87d30e5219048a884ad0aa21a6c354841519921bd428b8bb48deb49842c546a98c4e19648a6901b227d154670e88d31f7e2b22256c6592022406c8e485a32342445447e426996e62ea20cec12d13ba04b40fd86270c861f743a487d30e5219647cd80f519ea06744bf901104d247242d18fc7172509a686d91a8825b189c32187d30f46412c2d081fb0fba1d243e88e7f0cb204b400684ad235609a45a284d313aa387435484150d36332478944ad825a003431386430fa61ee436389d7168a2752096c6270c861f4c3d180b706a616840fd87b90e5219642128ab30aa241f40ce80f50d8e25fc256812d115e49a4456412d8fb61bd409690db140512b64fd92691411003631386430fa61e8c82580b70f72) (ReplayFast.packedGroup 6 0x1f4c3948a42938725ac0dc8a0b138628aa521c1e5148341e415749a992d6406c6e64989931206e44d484d51316373251ecc9b06ba38742af48bd86ba0d646ef48bb8f4633a42af88bb2452281245dcc9918ad20761ae855e8813325c6e6892f09ae24b219cc2f71efa0ce21eec8bb11790dfe20483dd06fd1bd617b86528d530be437a44ff8b0613fa305c4df1c7913fe810861d09fe15a42a2860b0c1219746e18ede89ff1aa48104417903a13fc20b4a3b81723d1a28ec0af1e450dce212836d06e60dd61ba836d0a39289e2748011020e09820eec2a303b927ee1c2802293d70c1c31c8c9e92eb3c3c4ba49c59daa46f48d549c389aa37324dfcac501ee233a065c0cb04a92666504848713e925ce0f28d3489871a6c26146ad8d5a2d3424288f492d72aec2d5895c85030a0470646db831e1b6a4b4c2fb2489252e63c840e8b371974837423ba49a08ea125c59b2095010e021824a9293122c52b4947890a234248dc1e71181103e2078ec4826b04d448d80649287230c7cc47e98c2a1fa249fc65915e9055e0ab8f4d0d11144e0cb868a82b3144c0ac491ba4660b5a24dc5030935239e312891a8937126c95943a5874a239a491cb75099e135c5c049178bba2302489c4d315bd242e54b84d31525241e26b8ac69207169c33248fb95ce2fec54b48e7972616ac4da48df91d63e2c477476394820bf454845df9a02177a340c6e70ec63d4c39d8fd6857b18ac34082bd0fed23766d68d9d1b69231632b92089187230c4628bb2902b20547d68812918b0d5c1ad8b9091870d641ad8b7887bb16a41ee44c38cbe130a460c615226d22f65d48357171122ee1ac835b16e121b6334865f00aa30e443642ed85da37022bbc465227a3772131c57704c5229693889990906229245cc01f06f922c627484eb06ed22be79e8f33067122a627383d8913338b40948dd690f721ec6c58d7f0426382a43dce231b0637fa438c04906f907e62b381f885db21c410982ec90e338dc6d38e4c90db0f6c807483b9c66412a3f8c0af1f751fbe30a8cc48f2b1c2c10c45e98c2e1b9c39d835b0aaa17a47a947578c7e126c08d8aa28e37140c6d946f58cbe137c821451d994626fa21dc7a30f7202dc90a8982874f10541d38e5087e3356c2a48c708067198c8a7917d072e437a006c00d149a00cc0d983f10a3a10ec00686f51486134c52346f5801a00cc1b7810319e629142668a4687e31474331800d00661bd438d8f0f20ea0fc44a1894715f91c6e37a851d0cc600340198f0f20ea250c29f894724a51bd628e86630876003401986f51e1e41d464b83f08deb3c3c32487d30f721e8c33190750a7e494c2b1cdbb016d14762b1800d0cb2190437a851d001a1fba37ac2f90dea10ec32088ae8deb158c00686590dea177c1f885a119f91bd62b1843b001a196430986490fa61f7439486eb0e9216844a48a5314fe272c53880db0bda4034154443b801a00cc38d843b0cb200342b187570dea168c0068ffb0c4a160c4894757801a19648d585a3148110ee006803308761c6e787894a8deb298423e8a628bbf45b4538443b801a10ec32c86410ac6147604791aa887716842d18a64801b003421d89e10c4e19143e987290de9142e32287d30faa1e8c62344478bd2111a21dc00d0c4e147432287d30fba1ca43a4843b2022278221dc43b001a2afc0068ae30bbe19843ab8033001a19044f08d3503be1c6c2858ad909be1fc22efc00d00663c3c3ca8bab09ae10c42ef479580663c3c00684d5159a11f42efc6270c8a1f4c3bb800d13c247242ef83571ef51d5e0068abf00663c3c00686270c8a1f4c3d187d50eae2f4c5d585a706ba135c6234757801a1d5c2d38aea8eaf00cc787800d0eae11f4566475789aa00cc00686270e36326c742913f13c11c6e7878acc8a3b003454e450b88fa24fa134cf9320f603d40a9400d8a1600cc134800d0c4e196432081b3115e147433880010d8e160c38d8ad31ff616944ad471b8c4e196461585a5124e0a7c4af8de712b11476285803304d2003481281b30c4e2b1c32c8641115e19c400086c70a3a3fec2d289568a3b1334562450b84d200343208918801b1c6c00685a103c716944ae400d806606cc78786270cb234042858c2b15be189c0f1800d0259142e01981b31e1e142c563851d099a2b4434786c715891c6e134850b0c4e19143ee87490fa61ca480889dd0b4219143e987b90f46145e29f8ea11b76412a285c03304d2145c812850b0c8206cc457800115fe19c42c186c712d2196431387570e3616944b98de712d91d5e32c896b162a2c4c2d284cd1a011b1e31b8a808a2f142c34186590c4e00cc78781b30c8a25a47fd87d11ab210dc549450b8c82142c48c82688a1709a401986271e1e06cc28586450fa6145c5948b21162e108406d45178f72190457f86c68a170be47d386270446142c61f8d1703be19143e987a30e52412c8a889ee84d309a421dc1b3006509a613480331e1e145c563843b1d1d145e74786590b4632ca134c0331e1e145c32c864104d21d5c3ca8d011216132c3f8c22312de000433886370fe11e562d289548eaf19642d1843b1a021354563426993161d5c13445178066145c17c8e7b0fa21964313864112de132c26f91670b4627542c18f0f0cb22ad455e8ab70a82108463a451780663c3c13485170eaf))) (q (q (ReplayFast.packedGroup 6 0x7cc35381f7039a43441498fef14f1043e30f8591020e040422580290a9e19042df85bd021e040c17985bb0b7a16fc2a7838502c3112c08181611fde478a0b0c101020e187c72a87e5004631c41018a2f03424592087c21b1e8607cc4b586a71c6a28bc04383048053187c014865f084e31dc7c18ca5001a043c1c28c70821f00a47c18c77001a109c65285491caa05845044029821e182429d894900523ffc72a905906a611e437880b70ab607a44f0402989d236e41c1834d06a60be44458029104e2d82087c4e90a9e10940878415035a0e140ee807b07060d4c7a18fed14850776652861f18e216420d6cca50832019c2e984b500aa0ca404881f30359043e2128ca509d2153c1eb859103ba14440878eef23e63aec0fa86d30359043e27483d7084a32942a7859103ba144423c861f0c1e31c414e82a506d2225c08783db01ea05fc5e5859b0c921f4c3d187290556278449a904b11ce28142668e1c83bb187c7348eef00aa47cc7a681f303b90f5e03b807d07ad290e445850b104f325c41341c18c22070251ec31300a928ce30e8e8687930f2433c41938326060a45cc011117128ae08980cb00d509d6727827d04e91c0e05a8d750e05117e032908308bd28a67998250838f047411081c70411289e7a283d48327064c69642218c7e088250ec61b0cba1a3474c4a09854a43c24f5c49315663c9c1b948c58b5e1694462493985ee27aa26cca091da50ae65ca83da844f185426c41efa07e47cc1a98397044d029649c80a9014e029403e8079093a332c3e386670cde0ae40f7492b83d2079c4954a1585f229ea508c1e92271282e17a89ea8583079c0f482c0941310947348eca940b07a40f389308abb18541ad855c83db18cc30d81ed05a9224e0f381e911250886152822093fb127c78a49c58cb2235a414c35b14091a0624190308bcb31e41284555905215522aec6810bc617947de855c905317944e287a8904f20a4266882692eb185469f44b383d627f492784b28e6f25d424591e886073fe4183873706062c6a259c615096527f62d4918e93f303341ed49c58eb63a2a187c30f1729270e0468a2693530d6c1ac8b06934b003c00d837d0705266689c89e0932f01ec75c498985f2405c68b459184fe0032288c429256d12ce36c91b111810cae2138511096509fe2c8827f05ee06c40da869d17f231dc74b8ca51312019417f832b066601548a18c38931313ac82c81751dde0f624b5c6a71cb9252634e8e948b2306e40d886350d3a09fc0d881b909d60bdc32082ef094a34dc2c849478c82246e2a7858a916722cc242848b14291a9e01090ea8c6b25244a38ac68673219c5c686a684ff19042a7869d04fe086c48b8f43052a0ce4184830b0c6a0a5434e850f16c60a4a13fc69d0c82153c10d89171e860a5419c81b503721fc413f8cd2922f07cc10d49058b52246a47ecd411d3e1e82132c39704c9142e309850b0bba176c7ab48ef8cb63452473d21b1e262a8246fc3f920510ea65198a1d0752284245ec8fd120a0d5c47748bb91ee237a2f3ced50bb6179c78d482d8a9e22f222bc1d908ad0ab67b782ac9017197458041dd8a9607723c7c69d160910a62148d4e8e0f0bd47b046ef9fc62eea2dcc18b1d5909ae13585b8868b125c1a244db89b62fd22efc5c124850ab613886ee8437086c17b85df1fd60c3415681a90d490ab627f821b0bbe3fac7fc85ad1c7606c40dc87070f1e0ab409f9242855b262c64b880b13c220b4156478f805213fc4c58adf236e46ac7fd848b11cd1c1e17b81a909be490c7c18fb48bbf13fc10d86930c82177c14a8f0b07760ce418583090a1e18d631a858a8bbf086c11b90348733177c8d542ad907627541cd89d88437086c27f82ad03720e64383878f1d662e623c7cc43192d1cf623c90128e0f13a45c98f012352310c4e24399855a086c1cc8ac3078b169c64b42ad855a1a7414a81b907760f1466a8c411656015417d878f0b5a29e42eb43c5878a086c0dc8cab0fa61e8c39e8cab0fa622ec31186570b4e1c1a45dc7a30cae22ec55c840989ae102245dd18517550f1615681b1078a0e661568b9b0362044c0dc8399052a13fc32082b51fd2129443d473d83d2412c55f44098b4e466a10dc21b055a13fc51b8a11037228cc1d48a1d1e1e0f1634e829507322e6c66a8fe902260a2e145859686cb0f144f0421b855a102465587d30f46188c0dc89e104360d945028c2f13e90d96934836513ed17366399157132d086e65587d30f721e8c3ec82f50d3a0a541cc8c41134a086c2d68c810bae0ffc2e68a09140e26644cb45cda4d20e6c4fc4409855a13fc505840913c21a7414a8b9b188233540d8811314422cac1cd85cc881313fc5058cab0fb21cf450b81b9145641c40d888b513fa0e961ab8c58855b13fc4b582ad08120e9464b440989fe25ac15683a514223c4c0dc8a3309aa28a448b8ffa855b25ac20488bb09fe262c65587d30f4607a4156855f01ea0d4c83348bb92d622ec65587d312671e8c66789e0917732ac3ea86570c2624b42d381b91f2224ca204c96b09fe22ec8e284090b4e255245dc98919561f4c2d481e71175262665587d30f46188c496892f0b4e06e451e496b89fe25ac1d28a37136a07940dc8bd72352324c24581b1123d25ae27f86570c4626244b589c31ff6411c27f89a91956) (ReplayFast.packedGroup 6 0x2efc0708dee83370094026806f1f0a1b2c2558285010103860678e210192360407780e102ca1e440928dc481db030471780d11c56147c716818f017f11b46eb4099818636ac06080ed013202fa076c0b301a238ac07780c11c5e0f8427a86fd0ede1032070c0070c0218340508cdd045a08c40d740c181a238ac0608e27033603246c08de50d763e2423a8dd701da1fac7128def1bda03820cdc0c91b0211940cd4201874638c20d7c6ef1c3d03b600380ef0146027c0508c791b562ebc35d8f8901da375c3f58def1ac206d4286911e81db001c16780ed035e301a060c0a3014202740648eb7018103860b28dc48183001c6c481cf0f9d001e13580c91b020304003819b01c20274051800701423adc71080c91b0203bc36f822d047208c411e8dfc833711d444c40e1800e034471583b3076e0f047148b0f1c4d0306232800781a238ac0518cdd19c238bc003851f1c5a022e235846316a9001e717819b000e38a41a480e11b5603040628e2104be09647188e1f075a022c13c8d8881c338bc0688e2b07c20804367871501c10806717819b0582001c71484db0692097c71883ad07660a14159400781a238ac1f082010eda1dac3a88c7b1f66136c0688e2b04be096471880071b5605741ce40078182360471880ef01a238ac1d18e2700560ed419e800706c60854125420181de034471580b3080e0edc6d580c50dae38820cdc0bf04d503ae2368e2c81c303bc0688e2b0166103205fc0d11c5638bc1f080ef016601bc05f8dd7009e063c07040bf81a238ac71783e10166028c050809d019208046c08e21009a098c71483490a921f246f78d81004a388407780d11c5602cc04e8d8901d62ebc35e86c31f661c5405f808281d703ac66e8ce10246066c31f846d08e238b472e812b1b89152607780d11c5602cc3b48407017f02fc1e08e31073b0e8c71342639b02009471080d11c5603bc0508a3b045a08c46c4823d9912387a070c75901c21da4253840707660edc11e40ef81a238ac0778e2d07220b0211ecef11c5103be06880a301de15ec064823c81df028c66e8ce108ca0e747138ea306823aa42b582630afe11b42318dd7019203bc26dc0cf1c4103be077826b818636aa077c0d11c5638c412f82831c5e013c1f180b301463374670806f1fea09ac3828e250b6a3d746e08ecf01de36221cec0d11c560e34160c0c91b0109062328e2e847b3604715838d1d46389a096c12d0562136c00689c90c9e1a54363823c825b04b411ec23d000216f412082c109a62b42160cae704831524327862322ee15da11ec5870b12152426d890b0cd637c42bb41fba30e4292096c1fb025a1624327412d825a136c2a48663058215dc6a087ab22c6242a096c12d0aee19ac2a48ce90e8a136c2a4890b1fa247da0fdc12d03f60ecc26d85491216079433182870f0219148ad85e123a61cb4387839d1bb2086411e82412006009438144db89b61ae44e4865f0a92132c5438a731bee29ba26dc6b90c82272417b8549045a1cdc378869d0ca607cc1608cbd05c2136c2528ccc8583152411682c11c3a134c08747378d3a1ae413f89c90cbe0bdc2bb861d1d251bc64e4865f09962a1a35cc4cb05ee272432f8d3b0c9d19ae56584d315c116f656684d315c515de4898ac88a9307ec2bb864f0a9216f43318c97025916f62de844715bd16f626985bc8c9f2b3c2698ae48c130c3405845bd888e2b220fdc1fb120e2ae20fdc4d303f515de30d84cb0d2a15dc2de8e030cbe27222dec6531ce115de17c854992ae134c4ad44c78996198c5d684c686170c2c64242dd8fca0b72223c589123107368828f2e83471d6c22341578d3a3fa418684571fd63d945a7815705be068c0e68c791735111607b8f51088914e60648c2c85871a5c29c86690d720b0a295c58901a914462c483768587422c7aa8631003e10bc23b8139032a0b0c09043ab897e0eaa285c07317f913f606c84b10f19136e45982b51bee4b6225ac4b5146a07a449d44b5946a26ca225c0150042128c7dc80550da61bfc327844b0d4d128e32e8f4500ce028c0668f4110d9112e33586690b1225ba221c1a51ad1105e34b84a28793139432f8c6109fa1fcc1e4853887b713a47204383853e0bf46a3432983fe472c1438cf8860b134c07b847f13820776394877703b90aae171893883eb16bc2d088fc83bb0aac2f684428383162400041ad8c8a32ac3128b6683431a7437a40ef8c1e07440778a6882c324a44f781e512e104360868068821f26540f28a168207164431e8f0f0051029e0258045059500a6014854f02c2029c10d804b0d4e0dea053c1030c820bcc05382f90c3e421426182ff138601a2053c029020625fc0b08353014e043c0d084e90aee339a0d0c6490fa61e8c05b87db0eca070428585a717822e2c92b8b9882c3029c833410f89d2253a081c54f0052262c053810302c2153c0878659034213542688e1d140a136c20b8f128343142c39e91aa82c3325c0f3892c821f325c4f041038052153c4c580a702060d4c2af873b0fb2043c57e87370c91043e0538cf4820733bc23c8afd10e9029e053854f0052041c68f40a79986040c01485910a9e190408781a105e606b4081801b014e02a48f181610a563f020d6c1070b22040c08786410a9e00a422581a105e63fcc080861f1cd227ea0d0c1070436)) (q (ReplayFast.packedGroup 6 0x2e46eb80670105038668e8ef113e6160c1bb40cf800e119471683911c563a741e384bf0f624b42017c0251b8a036435d86bd01363ecc0ad8007031606247178e2507ea3f6475e802e81932fb436e40c1943e375a049c3b3076e0de40228daa80570534035402599c2337401580251b56001c0208093004a36ac015817f19ba33845e54093a10a024a05fcf391b0100be70f879f1c4100967738d81004a00bc71380490056002c0b28def017e375c3d880c11c560d04061808f07660edc7558e28818738ac6c0839101d503060d980b5009a146c005852d1d3a38bc71485b90962095c40283ed035502fe0058187017e14b471787eb0dd23ddc5df84a709623a7471440bf81ba061c00587c31c56360401280b500161b1435d8deb01062ebc71483b307220d0c6a58e2c806338c412f8e20805f00c405a802e806300ac00380311c5a051c0058d81183214cc7154031800e02fc6eb8165018200c4015800b071e023c07983b31c521ec477840c1837a360205fc031017e1b2c04183b3077244f471440bf80160302047cbaf016a3042033cc6d0fd500be7738d808057002c003802f1c4e019c0a38d81005638ac6f286bb1f1211b405f8dd68057019c003802b028e161c2c485d31b121a9c619402b80ce00ac75a40679c5a00ac7af802f1c4e03846c0838f00ce035459b80f501862bfc064808f21660a7c7798f9a819300ac7af8e2d005e389c0708d81071e019c06a8b4119ba3384110863f02362c6c2ff8a2d019d030e716802b1ebe06c45a0406780563d7c71690b301ea00ac0178f5f01c2389c7168d81071e337c03380c3132616942188b68818700bc7138e2d01c236041c78f5f045a0be46c0800b12de1e440be8daa80cf2d040968f050e2e0a7478f808e805f019c01740819b8223c2033c02b00921f7c2b080e901ce01243ef8cdd19c24a648948631000100be01580490fbe0d041bc80070212050c03384eb088e1f846c48dfd1c5a001c66e8ce10f4e02bc751858513260794859402b805e38ac0708d81005638b40618dd70192002c0b28def0fd63b8c360808081c3001c3de40c9800e0e2c1c88e271b02012403340c3805638b40178e2b000e030c1c583911c4e360422684550262117a061c02b1c5a00bc715800b08ea38bc28f812f11d9030677180bf8fd605946f7402b805e38ac0158495092e02fa015c497005e38ac2298e27018210d4005800711da1edc6c0802b1bca1aec35e8f890dee0d841b380090a9e035423288f508da38bc2788fcb1bad0306003838d028e360205fc4531c4e11e407a800b077a0f041df8dab022636041c688ad21ae23ca017c007005e29e203dc5d31b1100be0178ce100f502065d781751b5501ee0bb8bf8805f139c338802e8017001c6708123001638ac0648d8100f638b444c812b032a37147a48081037e350c78a8b4107da3db43d9408199c2002c715807b01923604716812b1b8a05dc66e853680f701ec6d580c91b02009405a804d00de002c71581230b92174c7188e2104be02fc04086c50d9a1abc146831d1f86307c0c281811c5d02fe11682310472387c1148dfc80f705ec0be800b1c5600be66e8ce11069002e00581230226002c01781751b8900be0618d808017048c66e8ce1005e389c0058dd700f602b405f8d81113204946e28453068221c477483890a864a647b340bf805e389c0918007210501ee005802f1c4e048c003807b1132420c6c0407b805e389c05f800b1bae048c66e8ce1203236040928dc500f614d4696407b817e0cdc0058dd719ba048c0178e27203236040928dc519c21f02005c1950246001c005812118a200446e2846d1c5a04ac0328d80801700bc713800b1b8a048c00390831b0204ac075400b817e00bc7138dab0246001c66e90830682030403d807d1c3e38a46c0802500160802060c049055a0b7205fc02f1c4e0d040038123005e389c8418d81017e38b40958dc511323d2431f80e319ba33840608871089a033e6c48f4312d502fe05f8007024600bc71390831b0204946e284530fc23622060c5671b11025e05c8da9010500be0918007005e0e340358d80805f36ac1e0835307fe00bc04b80c1078202e46d4815c812f01f41ea8848805f03246c08dab1c4200bc3a880c91b560f041a983ff012e01f41ea886a805f0f04364876d056600bc740822d046237f471882791c3d025e7108d81078200c41a9806f024636240618dc5008e033c04b847108da32ea04bc04d19ba33846eb889901c2025c718908b067610bc23583630a9e25aa070c18f0481033e6e2804d003e038c0728dd71bde061c04b908b1c610326091808481830f8c1f08e3104e638ba059c3c119ed02660898daa810b01ac003c0070146027c0508c79019e36ac7108085045a08c470f81d90449021606086c9013e02840518c791b5603246c080250132034471580b318ba3d3c0428e271c520ecc80540c18182371404f80a1014631e46d580c91b0203bc35f8baf0187049409580eb1bad030604f80a1014631e46d580c91b02009400386010c1a03bc0688e2b013a337467080e70182030c0e78e5d067607dc0f8854f0ace08b471383c118ba2e141b140c38192033c6c440c1819e03240238d888133129c0688e2b018238bc1f080b3018636ac06480cf1b02388404c851f1c5a03b42368dd70336) (ReplayFast.packedGroup 6 0x174c6af80bb1c41001e0188e2f0012389c0128dc5005636040058cdd19c2001c0608ee30d8237942ec8baf1c5602ec04a8daa800f0024713802d1c5200946e2800b000e38b4677843f11d6009c1d981b3076a29e47154027801600940048dc51c4e38b421f802b005a38a40188e2f067a360401383610e9a1c243a586c3189a2ebc0738dee80630024713802b1b0200946e2800b08ea119423781511c5a116c21f838f11d500260128dc500563604026802d1c5201d40058007074638c41f380311c5602f4004846508da38bc6eb80c101ae063c3748f9d1ada0adc2858fb304ae097c7128e1f1c420cbc14d822d048a3d3c6d54009807200240188e2b005a38a41a0802b1b02002c716839100b638bc28f8b3b11da3c3c049405b806238ac0158d811c5a0e4401c8341005a38a4012800b08ea11bc0a888e924b2024a01cc02b1b0200c471580bd005a38a41d18e3107ce00946e280270016001c1d980391c5a0e4403086c30e2a3a042038e210a3e38bc0cc847507f205448158080807300ac6c08e2b017a00b471480251b8a013403a800b000e11942368e2f1bae030406b818f1f3a35b415b825704be3894710832f23e60a6a004c031007200246d54039804a146c0168e29074638c41f38dc519ba33846b181670a5e37bc27e8e2e806300ac0038031012e29e2018c3ed004a0ecc0188dd708da019c3f0802b00f500c66708cdd000e00c46d5802d1c520e8c71883e70056360402d80391c5d016e0158d81016a00946e280270016063c839403187a20114018402b817e00946e28e27005a38a402d8e2b076a00ac716843f071601fc5138b3880ff00ac0128cee8057001c015405b9e6e016a033d04519ea1eca02dc02d000e33746708085036629e4275906d07b100fe1fe86850b8900e6005800719ba338401a83d1079e20d40178dab016a1f5c0b48dee806b14b4968403194f2342c66c402f8ba61724018402d805e00d46d5802d07d60f2c697402d9c5600e4713802f001600b435d8de51b02053401f402d805e3e24016403f813200d60178035007e002201acd81016a00240128dc50072389c01a802f1cca11941d98e2f01c2020a01fc14d16c900e601780c3019e36aa017c025005e36ac03f803900b6389c1e6803e80b701fc0338def00b638bc0128dc501b200bc6d58e2d0016210436e8f891cfa0ebc6eb407f80b638bc0178dab072e33746708d81011e01fc05d8e2b012b1754710405b805e36ac04a8091004a3714716802f1b5602541e68e27087e00d41e58e2b07160ecc0338def01b2002c42086e50e120d9c2a781f3004a00bc6d58095079a2f6c7138dc500ce37bc06c83b3079638ac66e8ce11ac614bc096800b1c5a210402d86c11bca360401a838b087e1b943848361067e0d9c36e809b09da0e5c66d8dfd0aa63a440ad80b3030e375a04ac0c91c4e0d3c1fa80251b8a019c6f780d9005e36ac716800b19ba338442086dd013605f4807839306a2129c0ad8095030e06241988dd71c4a360416982d0819300bc0618daa80ff360405e808e80cf039c017c39700fe03a47178d811c5a00bc2db8dee805f0d2405a80251b8a314c01780671c4d01fe71680251b8a002c05f8e27087e002403f80b31bae03946f780c90df5039612e834907e63ba407885b708ed02fe0038f38816704dc042407f804a37147168cdd000e02cc1e38e27087e0d241f98ee91a3a01fc21680bf01ca3c42074cd81016a023a072c0251b8a38b4713843f208a1d7c2c38583168223748b0859116960e3c09b8d80817f129c0128dc5001611d425f8dd71bde061c37040b387e63bc420e87f30985023e7168e29004a37146c080270016023c1038e2a811f38b46c080b3011e001c53c408f804a3714013800b07660f2c1e38dab1c4e0e3c04740b39b02025c28d8e2d004a3714013800b1c4e0e3c21f848e812f01ec01280070096159c2098415012e0ddc5e88867085634bc22c4097879e10742708376807f0d0c8348ef0805b11940608e2e801338ac05c80251b8a00b400580e51c5a00fc713838b087e057405986c90012359a01fc0e51c5a38ac0128dc5005a001c01f8e29076e0f7c04b8391017d00fe1a080e51c5a38ac0128dc5005a002c03380e91c5e147c1f08097181a0ecc6c08ef1007e41a2074c0670682001c05f802f80fa00946e2802d00162ebc04783b31de20eac253802f1bdd039671580e5017200946e2802d001611942368e2f1bae030406b86e91f663d640ae808301f2389c1d98435007e221a072ce2b004a3714016800b1b02306471380e5011e0edc0678e2881cb38ac0058d811832389c05c806708ca38a47178deb01c31b247ce80c1804a3714005846d0181030e07080250185038600383cd1e420be46848339092a113c4b740cf804a3714005806708ca11b47178dd7031e41ac77186c1175e1acc6c040c3a0c63422033c00700ce033c05f4067800e38bc0618f3900cd030e1a183f31a3a009400380e51de2129c25d80c31c5610742c18cf506ed030e0128dc500160ffc1f080c31bae1b6c20280e101cf059c6d540c3804a11b40618ce7007e0de2072c3f3000e0f1c1e68e2b1b5602e41f080e11bae3ce406140e180de00946e2800b000e035c0c78d5f04ae3682033cd81019e00946e28027001637bc07083b3078e0f3471580c31b56)))) (q (q (q (ReplayFast.packedGroup 6 0x232c46b818702fa236c04d83591dca02dc26b84d10f4223344678e7f0e72109c019818882fb05f401c819b0aea23320cdc17d0072232402188d31aae233c26787ef11ad05f646b819502fa23520cac5870135062e3b284ed161505f60be88cf099a026c2c4809b11a6062c46587e707b623320bec09b0cba200c26f8f8f05f6380c44a90350b12231c0be88d28317026c50e889522d622aa0c4c58711a9026e04d88d300b600020c3c04311a5061685d80f5031a077c70d409b8136168446b409b91b2325c455405b91b222ac02d88d303d2026a09ac4e5194d04466e1813f0c11026e6fb8111112a37a4465405b91b222ac02d84ff03be1f5477d8fdc80b7026c45b88ab00b6236204dc8d91156026c4678d57007204d446584ff09aa077c0c288950b56179c64980f508f233ec31a41858c3a0be43478652826b04d40c28894826b026c46788d7138a143476384dd1aae236430988030b4a1b64096836f026a088c0b6830d0571026e46c86130cb6010c01c84cd0136061444a86d90b4a235a0c2c65d2219026e46c858311aa189432287d30eee010c01c84cd0d1e196c32e86131196026c44a804319aa233431a907b06ae23220c0c53d084607a47d0417d83f647da0b4c2e305fd05960b284e50ffe186c2a78587114607cc44986311f52126445390090cae18a42ac8d111146153c68e831518c23a8c1c4889f18062acc61e837f113a0a74210897482cb0594270854f1c82127c2708697082a10a472880c309da33543be91f282cb1a5c30d854f05f2421432984e502ca1054048903f117231fc13041658a9e232447b8377201216c20b1c1e9055e30c40d1872e82bb0bdc688415b83d222aa0abc589155505462d384d519f9051e3d181e9036d050e2448483158d04de2d7849f082a394421d84ed231104d61b7905f17b504c67758f9a805b18ac01640ed8cbe0732052c2e5014902b605680ec806b034401a412b899e3092092c187177d048626e832a821310f409640ff86920fcc7db8792807b00f409a40f98cb210da079c6151ba903c624483a481df0be435240ed815e072a025c04b03f103ae64285de81d306d403540e78cde199c26c40e580862aaa070c5a10a2d036660982ff09d60c9a064c2e31415019e3bb878500cd030e089806b203227e201cc0d901c22b8401c80d915ca030c3b980e115c2189432187d30eee02d44298001027e370c18680b10192182c95d40c981862b1c554885306a60d5c55c8b951e39030e05a80d915ca030c0ef84fe8187030c4bf80d9000202d2061c9db01b22b9455480c90186038457080b512b603941438e39152d039631286430fa61ca44ad91d3053a1f643878217043207f402f88d101ca331c54b40e591a2189432187d30e52474c14e836a81c3160c05a40c381b22b9406480b5148e189c32187d30e52030c27f40398072276a064c0c915ca03662c480b481932aa42468f0f11a102d64298adf016a0324572859101b2234407084790ee603fc30f84e7002600741518ed3023630d41a2863b0406237c68140e195be276c05a80c915ca036446881b1152e37dc324895b0fa61f743d187491fee077c8258ae281b302d456f89db01922b946fb895b01b237a457340d9816a2aa456f89db01922b9424686490fa61ddc06c84e70f4607a459990fd01ea17ac2ad835320b50366563812d06b61a02064c58715522b7c4ed80b515c20324273922b01b1037e0f4828719d21e5206cc53d22ea30c2064cac7025a1fbc57140b593b602d45238aa915be033c55c40b581b202d45728aa915be2ae41ac89db03d2032478a82e31dfe11e446884451f922b1a064cab90b4e0d6457381e90abe1a5439d86570c2a2a5c37384330cbe032206cc0b515ca2aa456f8ab906b2169c4ed88530cba1a3406c82ab152e03260f4855f0f561c4439882af0192332c46840c980be03dc10c8ac7050e13a406440d995522b7c55c89db148e033e1ac85a703d2415421140b59572276c1e28ade807300e40068ae480732b94523803912e6256a01ccae5148e07fc31386b723f20bec429803901690326701895a8187077c8a889da81731ca421140b595ca09fc0008ade816744246b8405194ea15ec84d4043816616242b3804309c61d7c0bd896e808713940dc80430b92162405a40438b120004021861d05f20ec2021c0b30d36010c2eb8f352115010e059869b0a36159c7ef8f7f0b96160c2fa804300a2410c124821f184607043448f351dd1014632f81631ede40e42d885f30802163c279857d242e0f047e780df00e602e4028840a8167162405940c19b0e38dc10a8e00817f15142b440bd9c9a385410a8d98816702cc05ac7c5000102ce27f80010b82170c43181aa813716ac36c40998c7e2e9204bc61d1db5025678989b503ca28da012c8930049024e6259016811f3a844f04085882a10ea041c30d027e2e52040c30d0d1e175c187900480ff07fc0034067884209a2030c6e31455016e27f81df1a6900e660982ef037632d2018c29505ea0c1c7f58f650c720c340cc81570bc900be30c898e805b0a1c17e90228057161c13a4027871e0e447038ea51c11009645081e51169002e2ab8998801336fc6e382151af1001e0158d81005a38a403a80251b8a002c0048e27006238bc1f28007071e0e347168e2b08da375c06b818f005e) (ReplayFast.packedGroup 6 0x5b417c8255020e040403c808d00460944053803f1aaa025c34a84e912de1a9a04bccd501da0152009c0970026007c053cc4104b9004e212907d09d248fc17c80ab002625bc1bd4013884a41f417c8013014d02ae04b8295084a329404884471311025e0f884e91e1e33d417c80ab012e02440c98323218a3f52055c4e9247e12b204bc4e91e1e109483e8cf505f20dec0af91a703260c42046d01504a900fe0a4803f019500f632e803d05fd00fe274808d0c3e18fc01f842503a205248d381f6811b19a432f8f0f007e10941c283871dde023422e86e302ea40ba046c425007e19a48d3814905f20dec04683d70ba63e92046c425007e19a48d3814906f628bc32f8eef00b2197478782b1011a40a404b8d4d08da1b8c27d86d109ee0bfc35580d700ea0b140c783e5205e15f4369824707a236142cb8f8d1f29025e21286031e1e02ac31f8b5f08ee047477381da811b109424981a7129609c413b8fd4807f3c3c01f8149012e0be4212808d0cd2117406e811f04aa3cec8ef411f81ba044c8ef40dd852a09540898e5b15060bfa046c0dd0156109430f8d5b05f200fc0a4808d17e2093408f815f991a41f208fc2f90ba22fe2046c2f91ee603740558fe10af2109430f8e6902be407c046826d0dfe18fc16f82d7023e425a046c2f9011a09520afc63f023a1bfc16f40dd8292032e04b858a807f041c17c8f730c7e109430f803f019603740ea913081bb032c055803f1fc20524212861f01ba3b742a640dd83ae18fc05582df007e3f842fe80cb05f2187c2a58ec308a20cb433c40cb815600fc31f861f187900fe0eb82f90196057c55982b10ab216c427d8037009e00fc010833b059605b47c084af0f3a037437486a1038607142be8fe90b1d00fe32f865d0cce06941038ecd00aa40a401f86d30439081e27d82ff0cbe0fec3558eef031e015435186d30b2d069627d82ff0cbe0ac42b58eef00aa0b147b4857d0da612bc0e1859704b61c4a0afc2f91ee60524055842508a6057c1a084ed07f22cd41bd82070cba197c1cf8a2f0efa093413b9029034a252a103ce551fc1076e32f8eef05fe3d2c02a41d785f2041c065809703ae076c14a82f283b70be410341d7823a0be47b98149012e02ac212861f05fe0fc42c5414989d20be44b78097892a47440a4836f06da025c333865f03ae16148e38055058e3caa04bc14923a2125405582f9084a3f8404b85651ee60dca0a4c4e9092a06fc32f8d2101223bbc0a441bf85f213a46884197854618fc17c8111169e0a5c1fb40ab854602ac0cb8495092e305417c80a7011a0b2c023907e832f109460440ab8156181c66a40ab8c0e0be45e282f901561f947d28337069902ae34e866f0546006c7658225054a0be4114822302ea06fc055811f032e076c16a89fb1451088e3378472837f06fc69680a1044508a633782a305f208a2112c2a505460be419a834d044a008a114c2cb02ea11ca112c3350cde0a8c00d8ecb044a48fc1794225803619bc1528607044a0da41ba84531a41089633783350546006c76591b505e5081e0ba825483e30d0483340cb8226019606580648213042408885831b861a3c31c865d0c3a3b641c48021002a151461e856903e20be41128457040d089634781090b06370c1c48021002a3b642a2856903e20be432e9043027e30fc08885d717de021c62a422383b60942084c85f0992214408482230b06162443f812d1fa608943b9885b109a45fc32485a50fa6019c408422590fe04b47e9865d216646ac886882e8447162443141099fa616242c1810910b6218c42f88490c4a3daa10bc6650e620abc0f28962840f174c82742018a7a24120fdc27f0569061e6348c6b0cf101161be804504a903a610381fb1e2a409c0dc82e701d216241ed85870402080c1c481f3015e083410b887b030e050c5ab847f168d088631687210ae1085e1999026840f15ac1009027211630cc199908c8407422c61990d0840318c478a861b08960a9a0fdc6990c360b3437a902703f33bbc54141d9a01219520e7c03b0945073630d877e83973af478641bd8d22142428941058a0e02c434482710bad001608280048377194428187c50b9235aa0dbc68d0142167c14785c30bae14a496841afa0323f6c67741a386b611120cdc6650fd206563988df88317412c4f04189850e017c10c870d196d05f61638e82826f065446a81891196062c0cd817d11b618a40c38479026e00e427581a3119e13bc33f87f50ff61d9429083ff035e234c21d88d6835f162404d41a38312232c27588d5033605f446d86290136197c70188ab112a186421688d70b4a231485684ed0ea613041cb914e8337061c09b809b092a04b20c5c8d502fa236c2d788d6831323540c38479026e00e404d84d51192100c2c488d30e3235c41cb87a90316061c04d8495119a04dc01c817d11b6232473992db119d061e04d858711aa162446988ab03d204dc01c81870cc604b42668d41119e1eac67d87312151061e50888d6826f066c09b809b0932026c34b861b079104de0cd813711ae23240c488cd0fde061a0c4c8ab033604dc46b84e301361a5c0be88db0cae127c0d188d30b4212cc0b24137919e235c271809b0d2e05f446d84cf119a127c0d188d3026e06220d1c42909c60dbc64a8f31225618140bf8a3282cb059404d419b9192)) (q (ReplayFast.packedGroup 6 0x37e55384790f8e0b9444f84890376267205cc02b015614f44a280b90c5a07fc3d78570800b1a34317865d0c360012055c587144601440158aa70a9e2c8c4d081eb03e6037c1438027804e3d6a045cc271f81014631785870056153c0f980e905b209d40a490891b7a376c6c4402b943a00ac02881bb01150146015865d039900ae028865d0a9e370c17c8fa71a2206dc887802a813f370c32e80aa805719ec2a782f91f4e25fc6e180ef013e04fc65a802a81df153c7d3868d0c5e041461f808781de021c72440518cf625fc068816b1282057c028802a82d7140c2e4915c81a305b4068816a82db18bc0dd841682d7107496890f280a3370c02887b281171f1c33d854f203a370c24e849900561f1c346865d0c360be47d381970115057e317861b052a3bb478581b70a1e028c38381498ca203a2015cadd0c5e047c09684790d1a00ac5098ac714da2c4c05c89c080572a9c1ad812d005604d677289e080572a9c0158add0c5e047c23c812583d2068a015cadd0c5e047c45f85870ca200ac03f890e823f03a46fd40518c5e186c32e8fc51836126428187c5058e0144161411d89061122083c35b0bc619842aa40cb940a068a050c483034501d611b8cb480e7028405181aa80e303dc0ee406f8ae6319c11a8e0480cf019c0f78799194101b642e81070196321c3dd87d50ece192405b847906a601b4661807280db032c0838c870f761d9c05b83530faa32ac3df876100de01c403a806d156640ec0a4406f820e032c037831d001a01c403a885d190e1eec3df87d50ece1d8465586450c9202dc23c835320a201cc036887d18fa12144428757100d01ce03a8073025a33aa083c10710aa4084065410790aa032c037831d001a0406021810880db032c324847900da04d2037c0cb00de0474080815f023d0406065812500de210c13f81011956041c4484125823a032c421812500de210c0658cab02be07a4083883282bf032c0378cab023a210c44781079c76041a08ec06f023a032a0a4c88918fa21f2092c27f00de047e41e86270c8a032a08ec583020f456c42c406f908601bc3e987b910aa321c42e406f8c3a1f4c3c2807100ea041c34e8043007201bc018811d10c901be40d871d00de01cc40781e5047e169442e4107820e18743c2807100ea219434e80430072047625b86f5109d041e3948107101e206c8e58836820f1a4c3c2807100ea202c354884b18fa213a080d04b1a36321a076c6151205032e43080cb0202210c076880f00de01cc40d828703ca08ec65b40ed81da041c03a806f097a311417c816b1a21041e083806f01da01cc61b8a1505f248347784107823a2854883915d023e32a4083811d22ba03b4038806f1b4636946cf867d10c9047e50a9104823b066450a80ed023a485c318807500de01cc6d784bd1e5a00741fc85190d1a2d3a08eca1d0a320fd41f78fb081db03b47c0811d09be380a08ec11d0d1a03b47c08091023e3354096884b109e01c403a865b18fa1d8430a86ed108d047e2c48854823b219417c8a7b215603b47c0869519aa04b40488039023a047c43788790c2e1f8c2d385891101047e423884b1ce6211208ec84f0f0601c403a84b710c903b60b980ec8203139408080ed81da380a083d10522423cb2076c07500de01cc32f8f81020e30dc0768c44820f3e0451c865f01222c9437f822b00aa02bc807410180de01cc0808f811fc61c92080c0cb0202207c404806f008620ac2c388590a7a1c8a080d25f03662004083880f00860402083c84b09ca38fa080c06f00e603dc38f885481db448407640ff893203a2065c1b9019600e44308eff109e03fc0748495109503fe038807500e631f43c4875301fe0bdc080882309d634ec4f0865d190e20cc41590e10b0a2162080c0e908f201d4038877506ae208207fc07500e231f43c387791f2e2002065c0cb10c1037677f88aa81970bdc34c861b0ca5025e009812c811b12540744033811a37dc4f286230c8a1f4473f87d30f7216a432b8ffb238a025c01c84cd020627644ef84270066278204bc12d011a16a46fb8dcd13c902366fb8039012e19243e987dd0f461ee43a480cb099604b4266808d0b2227840c580b706a603741cb8c81130608bc2d68969063d037630f859b02de2762046c08d13a1032e2d48097235619644f040978072122c455847d1e1e275a046c27f007237dc4f08659011a19243e987ad101604b2046c48b11560b84181407983521ad2011c61f094a2d04699401389d20be4011896f002613a417c807903060244212847302bd01e604b82f909d23c3c773807901ea008c4bf803f0c3e3014178800d011a0c4c1298e591b1a0e4441a8e56812f01e44bf803f012e301418940ab854e0e2204bc079180a114c2498f0f00261094773807901ea008c4bf803f0c3e025a053c7631585025e178800d04a6394c6c6808d071a395c0688a7907da11ac23282a70576261a046cb0316da29741c18a0080f3008c0098f0f12fe00fc21280790926114c04682f1001a094c2a8408d80f206d477385b1095e197c23684651dde1b4427d878b130e049453c87010be608cc1d040798cbe17ec77780550fda0c4c3f88477037240a2011c97f007e109430f849501d206fc303831301fe0152009c01302023c3c01f80a700460a5c3db82e905fe174466a40238026) (ReplayFast.packedGroup 6 0x2ec0158ee30ce619d4336821520d6084c65e81870032001a09ec38f1a4d045e2f885f7022e11dc0bd814f181d045e0bd861b0c3e045c09e8c8b184104f600b8c0b0cea186c30f80fb17ee038c9128d7717e609546008239114a00a208bcc0f027a04cc08b417b802e19b42eb861d0c3615ec2c5416f82de05ec6008213196105ee10a879a82df005c6058cb90422335a0a7c61b0c3e14cc764411b802e302c1c78d12821f083c62f40478052187c0558db68033011c0a7401782f6005c2fc80190be205ba00cc01702f617e400c80170592043c091817b0c3606e4011410f802e186c087811b0135043e2fc817b002e0066199832f19e1005e0bd83330052172c0bd80190c3a005c0f9861b0c3e32f469e84b504fe043c2408d3302f6187400b81f3197a0a6465a809508ca34e433e832f1a4505ee0bd80170a4e186c175861d0c3e07cc65e84b502c22f640848319012a0bf4691417b8be217e430d817b04e209bc5d2417b802e3bf20b7c16f065e0b5a0b7c01705223b4204bc0490fbd019e2778066805300a404b8aac82bb194417f40298b0e00a204bc0290b122aac04b89d314222aba0abc62903fe0a7c17e874281cb0bf43e640d5935640242ac409782ba03540728097154e133c0098b4c812f132c014865f012e0be462440e58a5600a206ac15701aa0404072415781ca05744c082b102ad03960ae802901ca14ac52f415d93a6057433180290b122aac4a991410f4239fc39c80290996198c701865f155e2a9c254914e82bb03940abc0290b122aac0f3822d099607cc51f8df1151e0b8c660815c81cb00a40ab86630302274a014cab102de03942a780290b2105be0bd8aab02de2ac45558075000105ee55886131ef6164402d87d50306065c36c897d0b422d642c889e100b61f4c3bb87290f4602440c98b49137205ec64e41978a9e25e40968ab1032700fc2c841839562164402d87d30a9e184c7bd8b3d12ce1baa0bdc439030905d667f8ac680532aac0148f8682e715d4084416f820200020afc1e923fe33f208cc591025a0e62084c07502be046408440ab890202aa0b6ce850dd5057e0af82f91f4e021e18682f9010d057e3098119025a016c3e98101027e1bac0af895d02d716844b0415f823200cc2d28aea827f3f940198e84822322842d2891c810f04446e1813f052e021a08cc07500b61f4c08c830d0c6e119c02182f91f4e06aa08ccd570c261c6c6dc811910e6205437540eb9b72355c63c899b081d01d6018800c80df15cc037831b1b6100c603a80f3006101d601884ff1ee240d2018c693061603ac0da803100e903ae0af81b900621a4c0d8816b0c6e05bc056830901d602c40b683ba82df0ffc34584ed002604b401c8ef50c9105b618480ad0e7e0a4c230415f837200c4349815f036205ac31b868b09da004c09685230071057e0188eaf036a06c418482f702be3f642308c7918aa004c7da415f836a02a40af416b802607ea0afc50721a103ae17b8fa6806300c440581b11ff20c1c17b8693122e13ac7da80ea808b460c02241498d261a243c78460820f07040798043020e0424006410783821a3c223858901de1aa457a8043007224fc5608ab1159e2b6c2d1842108f6373a082c1ff139d03ce0e08f0b206903be4bf802e81bf196c5ff402783d6009a05fc0430d1e0424363402f81de370c5a88a55137a010c084800d01de16245cb91b3179a02fc41f8819005e20c205fc0df01e60db405f40f38b06370c1c440df884a18dc32e861d03a20a2406f8b9d20f903be2c1865d0d1e2fe41b78dc320ba3bdc2e3817f1151037e023865d097102e602d87d30c261bac6e685248157121c563405b815606e402d40ab8156016c34d864908f2191431086410172037c27184151ca230a41d38f29062e140463c85bf040a3d142eb8ba51dde1b4c2fc817b1795037e06f80ab195602e402d80430c9240ec0818b8701de2d0c5b580f31bbd03be2408b7b177220b476040df8156016c021864919562aac24681b3123d02e6055805b008619143128cab17be1914312864919562d9c93d84811bee2edc01f89ba8157016c021864908f2191431286210bb617742338d5724c2140c2ba849b01aa3944820848d124622ec4d68b6080b7016c81080ab007e192465580b9090e2aac019898081732f5c01989ae815719246558b1c80b7016c01c81090c9232ac23e84871bbd016e32486410072122c787805a811f11ec08385e8807b181c01e8cc080db01b453e408580da1a82015c06d095500a601480b90a9e035404280ab1406278465586230fa6023c1a9892b01be040c01540df8f7214fc2d0859c810b00a427280df03d2153c06a81ad0fa6280c4fb89e113fe2a942d7808513e9037e2a780d5035a1f4c3d18365015707a4014c54f01aa02ac01487d3035902e64a381df005318f4091854f01aa02ac3e98cab0c9200a435640ab8f46412c55740518086162a015cc5b06b220a2013c5a90aad0016002805100561a343178bc9043e072a002c05100562a9c2a78587000a27b449881f3140a2e9c3d582870e22009c10c40058b0e00ac50280ab017216a46a087ab0e620aa414e8004817300ac05c80df0ca203bc7b1889e81df19440158a050a9e07cc553805f211235f206fc02b01be28142a781f3154e1f1c172889f00be068c6bf81af1321))) (q (q (ReplayFast.packedGroup 6 0x2dfc50380e908f200a477f812511f1002e0468016800b005c2c480a1002e010402382e300520b340028a21140e35c43d487550176284c7e280dd01e200e2002c0170082011c1668ad5156e00140f485a7239a033456289fd0866002a066c017008203a423c8029024a3bfc09b40bb808234ac00b40a1802e161c56b404781d242240b44041804627b40148017008223840508b1f091202ec0238a92817700a4011804111c2028458f8489017627b4434801709d24744009923f092a0d4c80c896d01ea195482b83731641028600b80a1004602ec4f6886923a2004c67a835312da03d482b89eb1641028600b80230052010447089ed1526120c023c125008d01062348016804f00e4096847b0881008e4ec8041004e005c011800515ba281406540418082132c05040418046005c0028add004e03340ab80230b4e005c0028add004e0bf4158831d008213ac2c38b80819b195c30c80e48143005c011800515ba009c17e82b1063a010670183130057073c2004027802e009c2348a44804f008c0208027005618642d480a109d207ac2d48cb720c21d1a050c51b0cae04b490c4041804600e400b8587026e009c0f58041019a0384050802881c342945d040cd8f561cc44df82ae8083009c0f580410f561cc45204041a476005a013c1370082009c0098023019a2b1c01481430249033607080270026005c17c802b0cae04dc01480610912054432a81250199038600b802908f204dc0208027002604b417c802b0cae284409281510b2603369068b6e81970a7c17e872a818f12240144027804e267c09b8017018e11e424a802901962642063c041133a009c09b899f005228140f9848900be40246bf4041804e010409b8017133e13940148a0503e6017c24c90091afe120c4c88e8d134502ee2c38016808300a409b801705f2139424c80131a2207642418ac48057005c56e80050045009e2c480168047008c00bcadb002e2b7408480ef15aa005c56d8add021225fc077802b0aea009a015c01715b62b74084897f1bee256200bcadb0056003456d80bb019a2b6c4ac80c700822b5401c8447072a005a063c0cd15b6188c02d87d30f721e8c4ac80e10cae004c06340cd819a256456d80bb817647144ec40bb8cf602ea066c0130006164c8428107019a2b540968adb00b61f4c3bb87290f46188c32b89d900722b140c28ce508fa036c2f68f9e819b041c56d805b0fa6195c56a80c793b22adc2048ac48057031c015856b123500ae0668adb018e09fc02d87d30f4600c456e86570056086c0ef904b178e2e0c0818409174500ae0158adb018e09fc02d87d30f721e8c0188add0c46038456c40cd80562b6c063827f00b61f4c3dc87a300622b743118a230206284c0d888ab154a281c07089e080572b6c063827f00622b7402d87d30f46153c502904b0056062a063cadb006202ee0008ad4812f169c32b87e9032a03b2049c55d005101361ad8028808f162459040458b1229da020c04315a900ae4d191c51785009e49880331441008e2c48ad48033079c35840179b9a168c4c2810716fd000e00c801708f2000c7738154802f000c0bd80cd000601ac0a580170005006629c8002802f05346994003800600a40118027002e14b400c4017802e19b40154027800600a401180170cda009c015c5d7074637d2013c0030c3e186c014802301f6187446e90b3071e009c1bb8a7918de031c82b899300820112013c0030052008c23c861f00320fbc07d838f002e009c6378c650fc2289408780fc804f000c0148023071e187c30d80fb0c3a23748599057008d008e01180190a5a000c07d8bf7005200ac60b8be70c3a186c30f812d2166237405588c3004e011e4c980410122011600b861d0cea390a020c0170cea0104873402b8006187430f80fb012e2fda011c0030052005c33685d7183a0e2c1d18c168007000c0118c208007006430e861f07f2000c0118d510682011c751402388ca0062001c019002e000c2328d18800700a41c6804500320fe400b86730c3a19d430f802b134a10542328023000634741e5819f0b0233b410780931999000e00c8029071a0114015846508ea323c2e48d7304be10641d980bb0c3a186c6ae833d0b160f9c00c83f90ad616043ae8ced0b2a000c68284431a89008e2e48022808b00642328d64805700d400c40238be205240418e188033011409d80230052006408b817b0c3a187c08d851b082a106c1bb802b071e17c42fc861b0bee11dc68780fb027231bc0be80e318a20c040dc8ba48057172405d804d0be217dc6b9825f07d211dc09c817d1a8a064433e84f90055046e022817b022e04ec08d801907da04bc30e861b033904be01485f10c36187c2fb838908ee1604097838f168203ec0998c6e825f084c676411b82f6187430f8ea50682011e8c1812e808b04ec014817b07fe005c30e86750c3e346408d837706821f8437c8415008a011a09dc019029e05ea097c58102dd008e00c817b00463244097846d1add04be014811702f6187c1c78d5307da1f84512816e804717c42fb810b029e11da00cc17b022e006430e861b0c3e00a40978023082a14cc1bb813d1a6504be33986750cda04bc09d8141030d00662f885f708ee05ec08b8d39002e186c30f8c831a1a063c2e48d3d04be0fa400c81231915006602680171a1a) (ReplayFast.packedGroup 6 0x26947a18f83132e001403a84cd120901be34785bb0b0e022c2eb84110daa10646b4807706120c3417580811f4601bc127805a8103161c18686d506120bac13d858305f207cc6c440778daa022c2dd868f00ee161c7a2809f0102175c5ca83cb061209ec13b82eb05da007a04fc0770daa3f0413880c50a29004607580d900ca03646ab8005003e0e6c06c801f0086002c3e280110b5a20ea008c01f0052153c6ab87c50aea00142d6801101d6039c5f2809f03d602b2075c7c50b8618dc6e181bd01d503ce201802881db3a6c04c4061837206c434e82f500262d0425280610caa010404d802901e6011c45880ed00be366a005c00b15d903f6005810481f7002c51a40f98016085a078c00b15e103be00584b481db002c4a140e78016230a06fc00b240d036e0058f068187002c12940bb801646ca05cc00b10ed02d6005888c8163002c54f40ad8016263204fc00b141d02660058b108123002c4f140898016286a03ac00b103101ce0058af880cb002c560405b8016258a028c00b149d00ee0058ace8067002c43140318016253200fc00b15e9007617b801789d602b2008c65d0119003600e8011003e071a005c0310382005c309800b00b61f540198005001a01942d98aba801b005c42b800d001600ec0288073011a190420a903f1e720d2a01dc1b9001900ce005805b001a197c046803b05ee00ca01dc0bb001b00e4005805b0fa6003404481df00ea005c005805b0fa61ca44ee82a90bda036c01d4075802e184c03a40898016016c3e980170c2601d4005800d05f200c432080911fda2e6c1658fe907860a8c04c407580ea2bac55d85a302d901d600b904680cb1414575403b80262b22006c0170c2601940968075001a016c3e9803b02d901d6032812d002e00c434e80c300ea00ec05c4075802e00c4780803b0231019600580170c26016c3ea803900a231dc002803b01bd0146019805a8077078c5754033802e01444ae4031806205cc01c4031821225fc018803300761a0c03a805b0fba1d24320832105f6279a01dc109007601d4186868f00b61f4c3dc87d50c72005c30980df02da0014441842702b204840788ca501620da43f28089209a2cfc1cb853b00ca26c42cc85ad03960202032c07500b600c4028c0170f022a6201dc51b00ea016c3e980170c26262c823816c806700bc08440178066004c00b40338b22016c3e987a30076077c8258acd00b61f4c3d1803b03be412c01980e7157d00ee00b82f900a2190404f808d03660bcc17f81130076019204fc12d0066027c6e68c9702120ea204fc5a10b4e00cc55f4051805200cc10d81df00b61f4c3d18033031607241ad87a320962df40e440338066184401480330b22016c3e9801700a2004c0f48acd06b60722028c59100b6049c3e940338b22016c3e987b90f46005c4f0818b0b4214fc2b14017806605ac04f8033002e16342c8805b0fa203b43dc87a30c261bac096896512c2203449389570c4602dc825840901f20d4c1aa835f12aa0a841328c02806703b46748932802f1904081801700a200ca00bc10301da1e8c00b816b17d603ba00bc09f0206164402d87d11cfe1f54076861302d602d400b8004816b109c2c687b90c261bac4b28961098e257a04fc59100b61f5407687a30a9e184c08484e9013e3f4c7c18005016a262c3758f75104a33a440940b580ee006c6dc912b00660d4c05b8816813f1644186810900b61f5407687a30a9e184c04f871b006602d44b085a1016e037c1a9800501e313a4056842719e605640bf82b881df02dc7fe409f8b22016c3ea80ed01e2153c4c5861301de16cc04f40f192aa33a44ea40ef8a9e00cc09f8039044e2552076c7d300b61642053c2b1014d039e2d3881c81cb0d5c01440e38362038c17b829504aa044c07182f7052a09347f4828a81c706c437182ff0cbe07e2070c69d008103760a28fda81b312640dd87c6813f355c00240038006027a067c003054d033600180e68187000c37a40bb8006130a056c0030b3502ae00186528143000c34f408d80064212023c0031d3101160018d628083000c33c40238006183a00bc0df0071002e0068029002e002c0d8804104fe00c40118a89123e3ebc5da402384fe410432b8623004604448b381b90259008e311827f208200c401187db0eca01140028647037205d2022c003034101060dc827f001606c463b8005225e00c401187db0eca1f54309803901be33fc4da85a517c1008e6568242801709fc005803115dd002e0dc827f0c82008c02082ef225e004c65687d11cfe19040148377094a398400583dc808300a40dc8f0f0156000c01481b9195a1f4473f87d30eee008c13f869d00161bd45c48ac7141a0012011c1b1000613ac32082ef0186036200bc27f13b9002e00182f70d3a0a542e68653000b00140118a94800b002c0148041002e03a424a812d008e00142c4808d173e01145108357053e0472046c01701d2125400583b30b120ddc0148359011a07cc50286511c1d0236014800b06b2005c0748495076616241bb8047011a100c318812308f20bdc00280610b62449c3288caf182602b4298408d808200e2023c047002e001477f88be808f005c2c48047001600a445580cf1219011e77f8016808303fc00b400b8016005c77f8041002e03a4166900902b901065b780170b12)) (q (ReplayFast.packedGroup 6 0x2e6a021c0010b0e162434c86e303e622bc6c782951c8d00ee77f8000803f402417f401d81ee01c4379401b9b1a383410a8e44801f3d7c000400b80be0862000c0130076024400580f70136024403e8001003e0b8400e800301be04b42e7806100f21b6477d80990551002e0488003003e018406f807d025a173c03c80f88003000c00f8061001600040f9400b803604b4021805b001e014400540438086016e00f80610131010e00f8cc100860bdc27580e0808732fc00d812d001e007c030807900ca00ec039805a8037007c021801b1982028203ec1b9003d01ce00580fb0105014604480792166024a00fc09100e6007c09680510b9e000c03c80df007600e402d86650e6201d400180df1ea617b48e94073803e04b402880790006037c083800b003601f200fc03b0122010c0058051000601e4040872d0e7601cc00f903700b50206058804300160144001807900e6007c02d81eb22c60aa43d58380803f010c32b800b011a007c036853f099e07a43f44051816200ec0488051010201941ae80868103111c04040518b9e01e402880990022002c01c81b3013603dc157922f003d014602d800301be334404d84d30dd61c2c04c8b8f1072014414e8287234a0bec3d281fd1bb1026600880ee811707fc15e4087820e002a03cc00f0016168400f4049802604b201ac2f700de0102017c0e500ea41ea011c29f0c561d0a009c013006a07cc787802f00460bbc017804900c200d404d80ef2012023a024c023005e0bc401a800301860c4c03c8e0c807f378c73681291dce364a01ac00f005f12540118631023e10944bb402380461624007802389d200bc42b802f13ba022c8da8035007e00bc01181f3203202642ac40238116008c34a8bf91c81008e2128087011646d4024817f004639541a3808b1462390204cc1e512b9008e31f8022805f00bc29f809d13c100d601a80988047008c1a087e4813b00bc04380f5011600fc29e853f236a0d4c82b8587136d00be04591b506a6021c07a8c3101161a5472091b506d212540178f0f010e3f6c2c380391156031c32a8bf902fe28c204cc0cd094100be04584951a42022c24a8087236a40cc34b80e91ca210540bb802f1a22140461c408b81163c3c04d8087007e03bc0f982f31fb6023e02f8d7c8117021c17b803f011e0374045408f85ee3c3c80482ff01c1022e07781f30ab20382043d23f0016021c2d4842515e600fc045809103d648e43a38cb70161022e34e80ef03e60352043d23f007e016a041c35d00f901fe03f8e66810301340054027804e22f203fce6f096237ca03ec6150335006e00d800a80f3004c0774029871a00a202bc0570051017602e802880bf017c0144077890600a203ac47b00510016262800480df137c002406d8cbe001201ec5fb007900d677f80a48067197451e4031809e01b2017c003062d009e2a788ba8023000c0e0400f8002000e0198003006200bc2c48027063a0044347898b09d6003c04189a50942478a007c033005e1624018898b001e1a3c76c8950806700bc2c482f91f4e021c00140318006004401c8027005e16240148033006a1a3c008800f0062128409b807500de01dc493406f805e00a40198027006a1a3c008800f0b1200c425081370c5e122403a806f099a001421384e903d248e43a3897b064101d64ae89dd03ca0622037c06f00ea01de6f889de80eb33a44e0406f989e1a1c4e04031825a275c5648acb12ae00c48524035805e00a42c4800f0d1e197417c80471c0625fc53d84cb156a2b2456588ef000900ce01780290022009c2c48435025a00e4047868f13ba18bc1828ccb026d00be00780030202162a013c0270162000c1868feb006601e2013c58900de0be47d380270192000a013c06f12fe19743478047005200bc4d482f90156001454984211c06132c0078011000600d44f889e90166009a01ac0351d161a0466588e2806b1dec39d8a9b16a62a42017c06f12fe2a4c34785890cba380c4588047005218bc00889ef165200d423d8357080632bc068802f11c901be008858900060b640378a99007227440b086831a821eac39887a90eb600a454e82a90bda3a2c54984e91d1901be0078a9a806b02642c48b0c80631eac398815e805f0c1454c4017819e0e22001c0170c5e003c001401d853e014200bc00f0d1e005c13e8e4f18c5005e00e8de9002d007600b800f01e200bc07e801d000d00be00f8637002e003c078802f006201fc00ec01d05d500be00780f10a82014400780f10d1e18b48e5872d0e4e1d3c3998f0305f63eac2b7401780ca004401c8017020e00bc01d8029003e1d04002801717ba02fa00bc00b002e006e0f48090802f002c2d3800f01e246e4048800b08460142007c68f001e005c2dd85d6802f005c01a8fc0801f16ec34784911b86003c2c18587127a002c00b801101761b54002865b00520a0c17d808b187e3be406d80ef1dae0d64076400f8052005c008800f003601f404e80a9083a132400285870b0602d400f80b900160dec2018e76802f1a3c32e80470daa01bc13880770b761a3c00b8325043e034c2488bbc80df01dc36a808b0b760044347865d0bae104420c85870b0635a4005801f0cb2168429f806f17f2094409680ef118101be34785bb0b0e160c005808b0bae007c29f8659002219dc0378b95016a) (q (ReplayFast.packedGroup 6 0x2f8a005c0010012002c0118013001a0a7c88b8f09041e269a009c0010012002c0f48029002606cc0244013800a44e4545400f80262b2a006c0050049002e021804b000b001400b8011001606cc006400b801a0004004800b000a003c31480150042004c041801f14e229fc277867f0fea1ddc3c2812b072e00cc023802f14c9003e002800f00062f5a007c013000a2b2403a8013000a2b2400680010012002c30c8003003e2a24098829f01ea004c3168ac90842196c0968be10a8224442f78e7906e21d840a9400d8026002400580050006004409b800d025a003c5648bd708fe017c00e400f802608b43148015001e2b1c06387970089003e03b8013025a01c43cc803919fe007a006c1370022002c0028013011a00340ec80771591002e00980050012003c00c8001000600444da891f1592018404a80f7050e0abc396870f0015006600780050012004400189b500c20ca4544400f8022003c0028a490012006400d80f7004e00140158745196e2572015c0090e520abc0f28c4e804f0044002805080430a7c17e808a8033001400980111591001600280210026001401380190b4e2ad200cc013000a006400480270cae33f455a84d1003d009e0418013000a006400a800903d2009c0238acd03ea20ec17d839700a9009e0028021802601fc6f8895680330014009800315a1001600c80010012001401340198006006452880150c52002429e804d028e0082013c0090a7a0134618401980320022010c7af0ad90066026853d03d20082004c01113ba000c4f280130086016c00480011156017c013802b125e286400c90a48057009c00480011156017c02d804d124e3f3400cd0a10031009e0098027005a275a013c01313ae133c00f4009800600240188027005500c6009854f0046016c021803122221fd43fb87a30ee2372c50c804d016e2782018c013138e00b602681348013004c2a7802300860024096803500b600b48888031126d00d6492803f139900260d98008803f01b400f40318ff2372a011c0430046005457440238062005401180350b4202040118031006a168401489e0806b185432b803505fa1f34015c67b099601f4015809e806b00540254031802a008c0188079053e005473a8080806300540148937113624cc3a2402983d2032a012c0431509008e00a8043149500562d7800f002a293200dc001026d00562d78013000204dc00889e115d62b3429e804d01ee30c2007c015001e016a00ac00f002a00444ee40158a7a07fc17e86290ae21f2c3da400f8c52195c30c829f001e14f4006808700360bf400a82bf02161ff419084ed0e8a40b420f84768037003c29e81ff04421e8400d8f2480432f3c8a8401b8026013403f400f83fe003c00bc01100a1005639a87470641003e17e802280030244000400d80ca0002004c0730003000c01a8000800f415c002c0f7026d00060218005001e0094008800908da1194006801b000e028c000806b05fd001e00b82b100820e2400a833b00d2363c6bd8d971af200dc027818f01ae045437480850386071400381d31b0d006e00b803d1afa0004086400d802e077c353803d00020e22004c017001a00440078025002640647b38e1712120024054809b04123622004c01300220ddc70b818c800b016402f8057001200140148011001e0094455846d08ca00047518041071237847318dc906761a9c0c780d71c1e07840184009801e027402e805f00a6005c2e985c90022003c01280130562119468e8c3300424474353806f001202f46c48dd3018205c406b801b00c60fa41f38e6a80df005c0448fe905b63d7416a4001802e02bc0558000803f01bc04f4017808600d400880170d4e003c1c480250125005e01a80a700f602646c485d3000a003c047800305fe005c3f8801f05010266106820b015e00841c4401f803e029203dc4eb014e0bfc0418011013e07cc03d85471b120264050407b80f6082c0108c3280f700440f9807b014f422400740a19a3a3a8c1e9401f81e6007a013c02713c9007e00f80a114d5007e00f80a6807b007c01e40ab803e1472054c01f064500ce00f8032800307b400040a5803e23ea050c01f0ec5027e7018000813b007c133409b803e3bf204cc01f043d024e00f929681230b94000408f8c960002044c6330001021e318800081071a540004081803e2cc203fc01f152501f600f831280f3007c4f84073803e0ba2032c6510001018600f8b2e80b7007c4e84051803e2a62025c01f15350116000806d0b1226540378e02807f000432b82010b12272a013c01f1d4e2742012c49d000100160008f6300023d7c0008589004a397c009803f004e010c2758d1d08ca00141ea40258002004c698864d004a011c288400582ce0012012c001007e012c7088589004901061c480132239001603f8004807f00040228051120205dc01f81791a62193402040518002004c7e2846d1cda01dc0638ac6808b048c804401f800203a4328801e8087161c000403b809a058a01acfc50001007e0008035059a3bfc00f40358002161c2c4803b024600d4804808f03e61a9c101403580021624001803b03be010c04a812301d21a640dc900908ca387417f804509de00d2022c05f1b2d010e000869901c6011201dc0010b12004c1bb82f70d3200ec0138d290086383c0128045808a) (ReplayFast.packedGroup 2 0x22010c0008005001d00060018009000a0004005804d001a24840ad800702ca228c0248915003e025c03a806711fd001e0038008801b002c026800901ee003400f80050012415c4af400d801203dc00584cf0075002e0028ae880030024002800100162f7c546829f1cea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31180 : (runProg 6 (evenMask 217) (s31180,get4 s31180 0) p31180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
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
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h78 h80 h84 h90 h93 h99 h100 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31180 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3995 u29 29) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z943,(R (R Z5361 u90 90) u100 100),Z943,Z943⟩,⟨Z2031,Z5974,Z2031,Z2031⟩,⟨(R u121 Z2957 121),(R Z7502 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4627,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1177,Z5489,Z1177,Z1177⟩,⟨Z2256,Z6192,Z2256,Z2256⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z473 78),Z4857,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1577 u29 29),(R Z5592 u100 100),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u107 Z2432 107),Z6474,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3449⟩,⟨⟨(R u78 Z696 78),(R Z5257 u100 100),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1764 u100 100),Z5727,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6808 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4267 u90 90) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u29 29),(R Z5391 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2089 57),Z6014,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z7578 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),Z4778,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1245 57),(R (R Z5520 u29 29) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2284,(R Z6256 u28 28),Z2284,Z2284⟩,Z3319⟩,⟨⟨(R Z540 u67 67),Z4897,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5626,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),Z6532,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3531⟩,⟨⟨(R u71 Z748 71),Z5287,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1893,Z5763,Z1893,Z1893⟩,⟨(R u62 Z2777 62),Z6926,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4367,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),(R (R Z5420 u29 29) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2157,Z6070,Z2157,Z2157⟩,⟨Z3071,Z7682,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),Z4806,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R (R Z5540 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2342,(R Z6364 u28 28),Z2342,Z2342⟩,Z3355⟩,⟨⟨(R u80 Z584 80),Z5211,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5661 u100 100),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2518 57),Z6580,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨Z811,Z5312,Z811,Z811⟩,⟨Z1937,Z5822,Z1937,Z1937⟩,⟨(R u120 Z2859 120),Z7086,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3818⟩⟩,⟨⟨⟨Z163,(R (R Z4415 u29 29) u93 93),Z163,Z163⟩,⟨(R u7 Z1141 7),Z5454,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2216 107),Z6120,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 Z3181 62),(R Z7744 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4830,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1426,(R (R Z5567 u29 29) u93 93),Z1426,Z1426⟩,⟨(R u126 Z2386 126),(R Z6412 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3415⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1734,(R Z5696 u100 100),Z1734,Z1734⟩,⟨(R u116 Z2589 116),Z6664,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3670⟩,⟨⟨(R u20 Z866 20),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u7 Z1986 7),(R Z5859 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z7249 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5366 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2053 u56 56),Z5984,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2961 121),Z7517,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z288 78),Z4647,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u20 Z1194 20),Z5498,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2260,Z6212,Z2260,Z2260⟩,Z3259⟩,⟨⟨(R Z490 u90 90),Z4866,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1588,Z5600,Z1588,Z1588⟩,⟨Z2437,Z6484,Z2437,Z2437⟩,Z3505⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z5732,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6829 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4288 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5396 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z6028,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z7591 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4784 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5525 u29 29) u93 93) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2297,Z6276,Z2297,Z2297⟩,Z3323⟩,⟨⟨Z555,(R Z5195 u90 90),Z555,Z555⟩,⟨Z1637,Z5632,Z1637,Z1637⟩,⟨Z2482,(R Z6540 u28 28),Z2482,Z2482⟩,Z3564⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z5292,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1899,Z5768,Z1899,Z1899⟩,⟨(R u62 Z2790 62),Z6955,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4380 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,(R (R Z5425 u29 29) u93 93),Z1113,Z1113⟩,⟨Z2162,Z6084,Z2162,Z2162⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7691 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4814 u29 29) u93 93) u100 100),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1375,(R (R Z5545 u29 29) u93 93),Z1375,Z1375⟩,⟨Z2347,Z6380,Z2347,Z2347⟩,Z3375⟩,⟨⟨Z588,Z5216,Z588,Z588⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5668 u100 100) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3619⟩,⟨⟨(R u1 Z825 1),(R Z5320 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1952,Z5830,Z1952,Z1952⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7129 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3833⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z4440,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),Z5462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2222 107),(R Z6130 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3198 126),(R Z7755 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4838 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5572 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6430,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3424⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z5236,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1743,(R (R Z5703 u100 100) u117 117),Z1743,Z1743⟩,⟨(R Z2611 u118 118),Z6680,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3689⟩,⟨⟨(R u20 Z879 20),(R Z5341 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1997 7),Z5898,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z7256 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4200 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),(R Z5372 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 Z2059 120),(R Z5992 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z2965,(R Z7526 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u78 Z293 78),(R Z4719 u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u120 Z1217 120),(R (R Z5510 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2266 u43 43),Z6222,(R Z2266 u43 43),(R Z2266 u43 43)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z517 u43 43),(R Z4879 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1600 u93 93),Z5606,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2441,Z6500,Z2441,Z2441⟩,Z3515⟩,⟨⟨(R u7 Z725 7),Z5269,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,Z5741,Z1836,Z1836⟩,⟨Z2729,(R Z6842 u28 28),Z2729,Z2729⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4308 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5401 u90 90),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6046,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4789 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1341,(R (R (R Z5530 u29 29) u93 93) u100 100),Z1341,Z1341⟩,⟨Z2310,Z6350,Z2310,Z2310⟩,Z3331⟩,⟨⟨Z574,(R Z5200 u90 90),Z574,Z574⟩,⟨(R u80 Z1642 80),(R Z5643 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2495 80),(R Z6552 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3570⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5299 u117 117),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R Z1923 u117 117),(R Z5775 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,(R Z6982 u28 28),Z2839,Z2839⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4392 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5430 u29 29) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2175,Z6100,Z2175,Z2175⟩,⟨(R u116 Z3117 116),Z7729,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4819 u29 29) u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1384,(R (R Z5550 u29 29) u93 93),Z1384,Z1384⟩,⟨(R u62 Z2356 62),Z6398,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3382⟩,⟨⟨Z596,(R (R Z5222 u29 29) u93 93),Z596,Z596⟩,⟨(R u65 Z1704 65),(R Z5685 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6614,Z2570,Z2570⟩,Z3635⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,Z5837,Z1963,Z1963⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7185,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4524,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5467,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6148,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u126 Z3203 126),(R Z7762 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4845 u100 100) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1445 u84 84),(R (R Z5579 u29 29) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2411,Z6440,Z2411,Z2411⟩,Z3430⟩,⟨⟨(R u78 Z686 78),Z5241,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1756,Z5710,Z1756,Z1756⟩,⟨(R (R Z2637 u35 35) u52 52),Z6692,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3696⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5347 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z5950,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),(R Z7353 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5377 u90 90),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u120 Z2072 120),Z6000,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7553,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4772 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1228 120),(R (R Z5515 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2274 107),Z6244,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u107 Z523 107),Z4887,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1604,(R Z5613 u117 117),Z1604,Z1604⟩,⟨Z2451,Z6518,Z2451,Z2451⟩,Z3522⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5275,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1873,(R Z5749 u117 117),Z1873,Z1873⟩,⟨Z2740,(R Z6847 u28 28),Z2740,Z2740⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4316 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z5411 u90 90),Z1088,Z1088⟩,⟨Z2145,Z6060,Z2145,Z2145⟩,⟨(R u121 Z3057 121),(R Z7643 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4801 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1359,(R (R Z5535 u29 29) u93 93),Z1359,Z1359⟩,⟨Z2320,Z6358,Z2320,Z2320⟩,Z3341⟩,⟨⟨(R u80 Z578 80),(R (R Z5204 u90 90) u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1654,(R Z5653 u100 100),Z1654,Z1654⟩,⟨Z2501,(R Z6558 u28 28),Z2501,Z2501⟩,Z3608⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5305,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1931,(R Z5785 u117 117),Z1931,Z1931⟩,⟨(R Z2850 u56 56),Z7039,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4403 u29 29) u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1132 7),(R Z5448 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2185,Z6108,Z2185,Z2185⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7737 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4824 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6408,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3388⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z5227 u29 29) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1724,(R (R Z5689 u100 100) u117 117),Z1724,Z1724⟩,⟨(R Z2583 u52 52),Z6654,(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3661⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1975 u118 118),Z5845,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2936 57),Z7234,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4559,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5484 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7808,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4851,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5586 u29 29) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2426 u43 43),(R Z6456 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3443⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z5248 u100 100),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R Z1760 u100 100),Z5715,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2643 116),(R Z6738 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3710⟩,⟨⟨(R Z915 u90 90),(R (R Z5355 u90 90) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5960,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2953 121),(R Z7361 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3996 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R (R Z5362 u90 90) u100 100),Z958,Z958⟩,⟨Z2041,Z5976,Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z7508,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4628,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1182,Z5492,Z1182,Z1182⟩,⟨Z2257,(R Z6194 u28 28),Z2257,Z2257⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z479 78),Z4861,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1579 u29 29),(R Z5596 u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2433 107),Z6476,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3500⟩,⟨⟨(R u78 Z703 78),Z5258,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5728 u117 117),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6814,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3733⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4271 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1070 u93 93),(R Z5392 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2105 u43 43),Z6016,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3019 57),Z7584,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4779,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5521 u29 29) u93 93) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2287,Z6260,Z2287,Z2287⟩,Z3320⟩,⟨⟨Z546,(R Z4900 u117 117),Z546,Z546⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5627,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6534 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3534⟩,⟨⟨(R u71 Z749 71),(R Z5288 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,(R Z5764 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2780 62),Z6929,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4371 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5421 u29 29) u93 93),Z1103,Z1103⟩,⟨Z2159,Z6078,Z2159,Z2159⟩,⟨(R (R Z3092 u52 52) u64 64),Z7684,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4807,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1370,(R (R Z5541 u29 29) u93 93),Z1370,Z1370⟩,⟨Z2344,Z6368,Z2344,Z2344⟩,Z3359⟩,⟨⟨(R u80 Z585 80),Z5212,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u65 Z1692 65),(R Z5662 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6584,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3614⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1945,(R Z5824 u117 117),Z1945,Z1945⟩,⟨(R u120 Z2860 120),Z7091,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4416 u29 29) u93 93),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1143 7),Z5457,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6124,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u62 Z3191 62),(R Z7745 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4831,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1427,Z1427⟩,⟨(R u126 Z2388 126),Z6416,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3417⟩,⟨⟨(R Z651 u93 93),(R (R Z5233 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1735,(R (R Z5698 u100 100) u117 117),Z1735,Z1735⟩,⟨(R u116 Z2590 116),Z6672,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3672⟩,⟨⟨Z873,(R (R (R Z5338 u29 29) u90 90) u93 93),Z873,Z873⟩,⟨(R u7 Z1987 7),(R Z5865 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),(R Z7252 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4192 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5367 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2054 u56 56),Z5986,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2962 121),Z7518,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z289,Z4652,Z289,Z289⟩,⟨(R u20 Z1199 20),(R Z5499 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2261,Z6214,Z2261,Z2261⟩,Z3260⟩,⟨⟨Z493,Z4867,Z493,Z493⟩,⟨Z1589,Z5601,Z1589,Z1589⟩,⟨(R u107 Z2438 107),Z6492,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3509⟩,⟨⟨(R u7 Z720 7),(R Z5264 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z5734 u117 117),Z1829,Z1829⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6835,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4291 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5397 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z6030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),(R Z7592 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4785 u29 29) u90 90) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5526 u29 29) u93 93) u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2299,Z6280,Z2299,Z2299⟩,Z3324⟩,⟨⟨Z561,(R (R Z5196 u90 90) u100 100),Z561,Z561⟩,⟨(R u80 Z1638 80),Z5636,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2487 80),(R Z6546 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3566⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z5294 u117 117),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1919,(R Z5770 u117 117),Z1919,Z1919⟩,⟨(R u62 Z2792 62),(R Z6961 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4383 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5426 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2166,Z6086,Z2166,Z2166⟩,⟨(R u116 Z3105 116),(R Z7693 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4815 u29 29) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R (R Z5546 u29 29) u93 93),Z1376,Z1376⟩,⟨Z2348,Z6382,Z2348,Z2348⟩,Z3376⟩,⟨⟨(R u80 Z589 80),(R Z5218 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5670 u100 100),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2548 121),Z6600,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R Z5321 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z5831,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7132 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R Z4472 u100 100),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),Z5463,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z6132 u28 28),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u126 Z3199 126),(R Z7756 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4839 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5573 u29 29) u93 93) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6432,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3425⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z5237,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1744,(R (R Z5704 u100 100) u117 117),Z1744,Z1744⟩,⟨Z2613,Z6686,Z2613,Z2613⟩,Z3690⟩,⟨⟨Z882,(R Z5342 u90 90),Z882,Z882⟩,⟨(R u71 Z2007 71),Z5910,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7262,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R Z5374 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u120 Z2064 120),Z5994,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7527 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,(R Z4768 u90 90),Z296,Z296⟩,⟨Z1222,(R (R Z5511 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u107 Z2269 107),Z6224,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z518 u43 43),Z4883,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1601 u93 93),Z5609,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2443,Z6502,Z2443,Z2443⟩,Z3517⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5270,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1839 u35 35) u52 52),Z5742,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨Z2732,(R Z6843 u28 28),Z2732,Z2732⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4311 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1080,(R Z5402 u90 90),Z1080,Z1080⟩,⟨(R u121 Z2128 121),Z6048,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z7597,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R Z4792 u90 90),Z334,Z334⟩,⟨Z1352,(R (R (R Z5531 u29 29) u93 93) u100 100),Z1352,Z1352⟩,⟨Z2316,Z6352,Z2316,Z2316⟩,Z3333⟩,⟨⟨Z575,(R Z5201 u90 90),Z575,Z575⟩,⟨(R u80 Z1649 80),Z5645,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2498 80),(R Z6554 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3572⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5301,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨Z2842,(R Z6992 u28 28),Z2842,Z2842⟩,Z3789⟩⟩,⟨⟨⟨Z141,(R (R Z4396 u29 29) u93 93),Z141,Z141⟩,⟨(R Z1127 u118 118),Z5437,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2177,Z6102,Z2177,Z2177⟩,⟨Z3120,(R Z7733 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4820 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,(R (R Z5559 u29 29) u93 93),Z1386,Z1386⟩,⟨(R u62 Z2360 62),Z6400,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3384⟩,⟨⟨Z599,(R (R (R Z5223 u29 29) u93 93) u100 100),Z599,Z599⟩,⟨Z1712,(R Z5686 u100 100),Z1712,Z1712⟩,⟨Z2579,Z6618,Z2579,Z2579⟩,Z3641⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5328 u29 29) u90 90) u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1971 u118 118),(R Z5839 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7205 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4528,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6160,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u126 Z3205 126),(R Z7763 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,(R Z4847 u100 100),Z436,Z436⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5580 u29 29) u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2415,Z6448,Z2415,Z2415⟩,Z3433⟩,⟨⟨(R u78 Z687 78),Z5242,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1757,Z5711,Z1757,Z1757⟩,⟨(R (R Z2638 u35 35) u52 52),Z6698,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,Z3703⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5350 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5954,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2950 121),(R Z7357 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4259 u29 29) u90 90) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5380 u90 90),Z1023,Z1023⟩,⟨(R u120 Z2076 120),Z6008,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7557,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4773,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R (R Z5516 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2275 107),Z6248,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u107 Z529 107),Z4889,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1605 u93 93),Z5615,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2454,Z6520,Z2454,Z2454⟩,Z3524⟩,⟨⟨(R u71 Z742 71),Z5276,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z5752,Z1879,Z1879⟩,⟨Z2741,Z6859,Z2741,Z2741⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),(R (R Z5414 u90 90) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2147,(R Z6062 u28 28),Z2147,Z2147⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7648 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4802,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1360,(R (R Z5536 u29 29) u93 93),Z1360,Z1360⟩,⟨Z2330,Z6360,Z2330,Z2330⟩,Z3351⟩,⟨⟨(R u80 Z579 80),(R Z5206 u90 90),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1659,(R Z5656 u100 100),Z1659,Z1659⟩,⟨Z2507,(R Z6560 u28 28),Z2507,Z2507⟩,Z3609⟩,⟨⟨(R u80 Z801 80),Z5306,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1934,Z5788,Z1934,Z1934⟩,⟨(R u120 Z2856 120),(R Z7043 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3805⟩⟩,⟨⟨⟨Z159,(R (R Z4404 u29 29) u93 93),Z159,Z159⟩,⟨(R u7 Z1135 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,Z6114,Z2186,Z2186⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7738 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4825 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1391,(R (R Z5564 u29 29) u93 93),Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z6409 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3390⟩,⟨⟨(R Z625 u29 29),(R (R Z5228 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1726,(R Z5691 u100 100),Z1726,Z1726⟩,⟨(R Z2584 u52 52),Z6656,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3663⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1976 u118 118),(R Z5848 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2938 57),(R Z7238 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4560,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z5486,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,Z6184,Z2253,Z2253⟩,Z3211⟩,⟨⟨(R Z466 u14 14),Z4852,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1553,(R Z5588 u100 100),Z1553,Z1553⟩,⟨(R Z2427 u43 43),Z6460,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3445⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z5251 u100 100),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R Z1761 u100 100),Z5716,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6754 u28 28),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3712⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5356 u90 90) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5962,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2954 121),Z7367,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4020,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R Z5363 u90 90),Z961,Z961⟩,⟨Z2048,Z5978,Z2048,Z2048⟩,⟨(R u121 Z2959 121),(R Z7512 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z270,Z4632,Z270,Z270⟩,⟨(R u20 Z1183 20),Z5494,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2258,(R Z6196 u28 28),Z2258,Z2258⟩,Z3257⟩,⟨⟨Z481,Z4862,Z481,Z481⟩,⟨Z1585,(R Z5597 u100 100),Z1585,Z1585⟩,⟨(R u107 Z2434 107),Z6478,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3501⟩,⟨⟨Z705,Z5260,Z705,Z705⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5730,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u116 Z2694 116),Z6818,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4272 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R (R Z5393 u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6020,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),(R Z7588 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4782,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5522 u29 29) u93 93) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2294 u100 100),Z6264,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3321⟩,⟨⟨Z548,(R Z5193 u90 90),Z548,Z548⟩,⟨Z1634,(R Z5628 u117 117),Z1634,Z1634⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6536 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3550⟩,⟨⟨(R u71 Z751 71),Z5290,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1897,Z5766,Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6931,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4375 u29 29) u93 93) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5423 u29 29) u93 93),Z1105,Z1105⟩,⟨Z2160,Z6080,Z2160,Z2160⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7688 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4809 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R (R Z5543 u29 29) u93 93),Z1372,Z1372⟩,⟨Z2345,Z6370,Z2345,Z2345⟩,Z3372⟩,⟨⟨Z586,Z5214,Z586,Z586⟩,⟨(R u65 Z1694 65),(R Z5666 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6586,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨(R u1 Z817 1),(R Z5316 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1950,Z5827,Z1950,Z1950⟩,⟨(R Z2877 u117 117),(R Z7097 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4419 u29 29) u93 93),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u7 Z1145 7),Z5458,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6126,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7747 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4832,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1430,(R (R Z5570 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6418,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3420⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z5234 u29 29) u93 93),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1736,(R Z5700 u100 100),Z1736,Z1736⟩,⟨Z2596,Z6674,Z2596,Z2596⟩,Z3675⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1992 7),(R Z5871 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),(R Z7253 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4197 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5369 u90 90) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z2055 u56 56),Z5988,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2963 121),(R Z7522 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4668,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1206 u56 56),Z5502,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2262,Z6216,Z2262,Z2262⟩,(R u126 Z3291 126)⟩,⟨⟨Z514,Z4877,Z514,Z514⟩,⟨Z1597,Z5602,Z1597,Z1597⟩,⟨(R u107 Z2439 107),(R Z6494 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3510⟩,⟨⟨(R u7 Z722 7),Z5266,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,Z5736,Z1831,Z1831⟩,⟨Z2722,(R Z6839 u28 28),Z2722,Z2722⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4292 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5398 u90 90),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6036,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),(R Z7593 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4787 u90 90) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5527 u29 29) u93 93) u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2300,Z6284,Z2300,Z2300⟩,Z3325⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5197 u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1639,(R Z5639 u117 117),Z1639,Z1639⟩,⟨(R u80 Z2489 80),(R Z6548 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3568⟩,⟨⟨(R u80 Z791 80),Z5296,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R Z1920 u117 117),Z5772,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4384 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z5427 u29 29) u93 93) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨(R u116 Z3114 116),(R Z7696 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4816 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1377,Z1377⟩,⟨(R u62 Z2351 62),Z6386,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3378⟩,⟨⟨(R u80 Z590 80),Z5220,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5671 u100 100),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2556 u117 117),Z6606,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3632⟩,⟨⟨(R u65 Z843 65),(R Z5322 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,(R Z5833 u117 117),Z1957,Z1957⟩,⟨(R u120 Z2914 120),(R Z7133 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3840⟩⟩,⟨⟨⟨Z194,Z4516,Z194,Z194⟩,⟨(R u71 Z1158 71),Z5465,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6136,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u126 Z3200 126),(R Z7759 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4842 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1443 u90 90),(R (R Z5575 u29 29) u93 93),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2401,Z6434,Z2401,Z2401⟩,Z3427⟩,⟨⟨(R u78 Z683 78),Z5239,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1746,(R Z5707 u100 100),Z1746,Z1746⟩,⟨(R (R Z2634 u35 35) u52 52),Z6688,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3691⟩,⟨⟨Z897,(R Z5344 u90 90),Z897,Z897⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5922,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2947 57),Z7316,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z982 20),(R Z5375 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 Z2070 120),Z5996,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7530 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4770 u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1223 120),(R (R Z5513 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2271 107),Z6232,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z519 u43 43),Z4884,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1602 u93 93),Z5610,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2444 107),Z6512,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3519⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5271,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1844 u52 52),(R Z5743 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2735,(R Z6844 u28 28),Z2735,Z2735⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4313 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z5406 u90 90),Z1082,Z1082⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨(R u121 Z3055 121),Z7629,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4793 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1353,(R (R Z5532 u29 29) u93 93),Z1353,Z1353⟩,⟨Z2318,Z6354,Z2318,Z2318⟩,Z3337⟩,⟨⟨Z576,(R Z5202 u90 90),Z576,Z576⟩,⟨(R u80 Z1651 80),(R Z5648 u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2499 80),(R Z6555 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3575⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z5302,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1925,Z5778,Z1925,Z1925⟩,⟨(R Z2848 u56 56),(R Z6997 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3792⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4399 u29 29) u93 93),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1128 u118 118),(R Z5444 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2180,Z6104,Z2180,Z2180⟩,⟨Z3124,(R Z7735 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z387,(R (R Z4821 u29 29) u93 93),Z387,Z387⟩,⟨Z1388,(R (R Z5560 u29 29) u93 93),Z1388,Z1388⟩,⟨(R u62 Z2362 62),Z6404,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3385⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5224 u29 29) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1720,(R Z5687 u100 100),Z1720,Z1720⟩,⟨(R Z2581 u52 52),Z6620,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3656⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1973 u118 118),Z5841,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2924 120),Z7211,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4540 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5471,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6168,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u126 Z3206 126),(R Z7765 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,(R Z4848 u100 100),Z440,Z440⟩,⟨(R u126 Z1541 126),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2423 u43 43),Z6452,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3437⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5243 u117 117),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1758,Z5712,Z1758,Z1758⟩,⟨(R u116 Z2640 116),Z6700,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3707⟩,⟨⟨(R Z913 u84 84),(R (R Z5352 u90 90) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),Z5956,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z7358 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4260 u29 29) u90 90) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),(R Z5381 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2078 u100 100),Z6010,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7563,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4774,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1235,Z1235⟩,⟨(R u107 Z2278 107),Z6252,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u107 Z535 107),(R Z4890 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1606,Z5616,Z1606,Z1606⟩,⟨Z2455,Z6524,Z2455,Z2455⟩,Z3528⟩,⟨⟨(R u71 Z745 71),Z5285,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1885,Z5761,Z1885,Z1885⟩,⟨Z2744,Z6880,Z2744,Z2744⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4347,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),(R (R Z5418 u29 29) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2149,(R Z6064 u28 28),Z2149,Z2149⟩,⟨(R u121 Z3059 121),(R Z7651 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4803,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R (R Z5537 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z6362 u28 28),Z2332,Z2332⟩,Z3352⟩,⟨⟨Z582,(R Z5207 u90 90),Z582,Z582⟩,⟨(R u1 Z1666 1),(R Z5657 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z6566 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩,⟨⟨(R u80 Z803 80),(R Z5308 u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1935,Z5818,Z1935,Z1935⟩,⟨(R u120 Z2857 120),Z7082,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3806⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1137 7),(R Z5452 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,Z6116,Z2187,Z2187⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7740 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4826 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R (R Z5565 u29 29) u93 93),Z1392,Z1392⟩,⟨(R u126 Z2382 126),(R Z6410 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3412⟩,⟨⟨(R u78 Z626 78),(R (R Z5229 u29 29) u93 93),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1729,(R Z5692 u100 100),Z1729,Z1729⟩,⟨Z2585,Z6658,Z2585,Z2585⟩,Z3666⟩,⟨⟨Z859,(R (R (R Z5334 u29 29) u90 90) u93 93),Z859,Z859⟩,⟨Z1977,Z5852,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z7244,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4587,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5487,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,Z6188,Z2254,Z2254⟩,Z3231⟩,⟨⟨(R u78 Z467 78),Z4853,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1560,(R Z5590 u100 100),Z1560,Z1560⟩,⟨(R u107 Z2428 107),Z6462,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3446⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R Z5254 u100 100) u117 117),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R Z1762 u100 100),Z5725,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2646 116),(R Z6796 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3713⟩,⟨⟨Z917,(R (R Z5357 u90 90) u100 100),Z917,Z917⟩,⟨(R u71 Z2023 71),Z5964,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R Z7491 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4047,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5365 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2052,Z5980,Z2052,Z2052⟩,⟨(R u121 Z2960 121),Z7514,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4645,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u20 Z1193 20),(R Z5495 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2259,Z6200,Z2259,Z2259⟩,Z3258⟩,⟨⟨(R u78 Z484 78),(R Z4864 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1586,Z5598,Z1586,Z1586⟩,⟨Z2435,Z6480,Z2435,Z2435⟩,Z3503⟩,⟨⟨(R u7 Z716 7),Z5261,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5731,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6819 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4284 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5395 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z6026,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z7589 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4783,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5524 u29 29) u93 93) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,Z3322⟩,⟨⟨Z550,(R (R (R Z5194 u29 29) u90 90) u93 93),Z550,Z550⟩,⟨(R u80 Z1635 80),Z5630,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6538 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3563⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5291,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1898,Z5767,Z1898,Z1898⟩,⟨(R u62 Z2789 62),(R Z6949 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4379 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5424 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2161,Z6082,Z2161,Z2161⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7689 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4813 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R (R Z5544 u29 29) u93 93),Z1373,Z1373⟩,⟨Z2346,Z6378,Z2346,Z2346⟩,Z3373⟩,⟨⟨Z587,Z5215,Z587,Z587⟩,⟨(R u65 Z1695 65),(R Z5667 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6588,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨(R u1 Z823 1),(R Z5317 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R Z5828 u117 117),Z1951,Z1951⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7118 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z4420 u29 29) u93 93),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5460 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2221 107),Z6128,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3195 126),(R Z7754 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4834 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1439,(R (R Z5571 u29 29) u93 93),Z1439,Z1439⟩,⟨(R u126 Z2391 126),Z6428,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3422⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5235 u100 100),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1738,(R Z5701 u100 100),Z1738,Z1738⟩,⟨(R u116 Z2602 116),Z6676,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3677⟩,⟨⟨(R u20 Z877 20),(R (R Z5340 u90 90) u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1993 7),Z5875,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),(R Z7254 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4199 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),(R Z5371 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2058,(R Z5990 u28 28),Z2058,Z2058⟩,⟨(R u121 Z2964 121),(R Z7523 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4691,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u120 Z1212 120),(R (R (R Z5509 u29 29) u93 93) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2264 u43 43),Z6218,(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R Z515 u43 43),Z4878,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1598,(R Z5604 u117 117),Z1598,Z1598⟩,⟨(R u107 Z2440 107),(R Z6496 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3512⟩,⟨⟨(R u7 Z723 7),Z5267,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R Z5739 u117 117),Z1833,Z1833⟩,⟨Z2723,(R Z6840 u28 28),Z2723,Z2723⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4300 u90 90) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R (R Z5399 u90 90) u117 117),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6040,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3045 121),(R Z7594 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4788 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R (R Z5528 u29 29) u93 93) u100 100) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2308,Z6292,Z2308,Z2308⟩,Z3326⟩,⟨⟨(R u80 Z573 80),(R Z5198 u90 90),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u80 Z1640 80),Z5642,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2490 80),(R Z6550 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3569⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5297,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R Z1921 u117 117),Z5773,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,Z6976,Z2836,Z2836⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4391 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5429 u29 29) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2173,Z6092,Z2173,Z2173⟩,⟨Z3116,Z7701,Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4818 u29 29) u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1379,(R (R Z5549 u29 29) u93 93),Z1379,Z1379⟩,⟨(R u62 Z2354 62),Z6392,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3380⟩,⟨⟨(R u80 Z591 80),Z5221,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u65 Z1703 65),(R (R Z5683 u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6610,Z2560,Z2560⟩,Z3633⟩,⟨⟨(R u65 Z845 65),(R Z5325 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,(R Z5834 u117 117),Z1961,Z1961⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7179,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4523,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5466,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6138,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3202 126),(R Z7760 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4843 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5576 u29 29) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2404,Z6436,Z2404,Z2404⟩,Z3428⟩,⟨⟨(R u78 Z684 78),Z5240,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1755,Z5709,Z1755,Z1755⟩,⟨(R Z2635 u52 52),Z6690,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3692⟩,⟨⟨Z909,(R Z5346 u90 90),Z909,Z909⟩,⟨(R u71 Z2012 71),Z5930,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2948 57),(R Z7322 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4240 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5376 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2071,Z5998,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7535,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4771,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1224 120),(R (R Z5514 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2272 107),Z6240,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 Z3302 126)⟩,⟨⟨Z522,(R Z4885 u117 117),Z522,Z522⟩,⟨(R Z1603 u93 93),Z5611,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2446 107),Z6516,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3521⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5273 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1871,(R Z5748 u117 117),Z1871,Z1871⟩,⟨Z2738,(R Z6845 u28 28),Z2738,Z2738⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4315 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,(R Z5407 u90 90),Z1086,Z1086⟩,⟨Z2141,Z6056,Z2141,Z2141⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7633 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4799 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5534 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2319,Z6356,Z2319,Z2319⟩,Z3339⟩,⟨⟨(R u80 Z577 80),(R Z5203 u90 90),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u80 Z1652 80),Z5652,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2500 80),(R Z6556 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3579⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z5303 u117 117),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1928,Z5782,Z1928,Z1928⟩,⟨(R Z2849 u56 56),Z7003,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3801⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4400 u29 29) u93 93),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1129,(R Z5447 u100 100),Z1129,Z1129⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7736 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R (R Z5561 u29 29) u93 93),Z1389,Z1389⟩,⟨(R u62 Z2365 62),Z6406,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3386⟩,⟨⟨(R Z621 u14 14),(R (R Z5225 u29 29) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1723,(R Z5688 u100 100),Z1723,Z1723⟩,⟨(R Z2582 u52 52),Z6626,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3658⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1974 u118 118),Z5842,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7217 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z5482,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2238 107),Z6172,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3209 126),Z7803,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z456,Z4849,Z456,Z456⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2425,(R Z6454 u28 28),Z2425,Z2425⟩,Z3441⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z5245,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R Z1759 u100 100),(R Z5713 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6708,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3708⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5353 u90 90) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z5958,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z7359 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4263 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5390 u90 90),Z1046,Z1046⟩,⟨Z2083,Z6012,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4776,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R (R Z5519 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,(R Z6254 u28 28),Z2280,Z2280⟩,(R u126 Z3306 126)⟩,⟨⟨(R u107 Z538 107),Z4893,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5625,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6530,Z2459,Z2459⟩,Z3530⟩,⟨⟨(R u71 Z746 71),Z5286,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,Z5762,Z1888,Z1888⟩,⟨Z2745,Z6923,Z2745,Z2745⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5419 u29 29) u93 93) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2151,Z6068,Z2151,Z2151⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7656,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4805,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5538 u29 29) u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z6363 u28 28),Z2336,Z2336⟩,Z3353⟩,⟨⟨(R u80 Z583 80),(R (R Z5208 u29 29) u93 93),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1668 1),(R (R Z5659 u100 100) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),(R Z6568 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3611⟩,⟨⟨(R u80 Z809 80),(R Z5309 u117 117),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1936,Z5821,Z1936,Z1936⟩,⟨(R u120 Z2858 120),(R Z7085 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3808⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1139 7),(R Z5453 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2188,Z6118,Z2188,Z2188⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7743 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4828,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1393,(R (R Z5566 u29 29) u93 93),Z1393,Z1393⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6411 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3413⟩,⟨⟨(R u78 Z629 78),(R (R Z5230 u29 29) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1732,(R (R Z5694 u100 100) u117 117),Z1732,Z1732⟩,⟨(R Z2586 u52 52),Z6660,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3668⟩,⟨⟨Z864,(R (R (R Z5335 u29 29) u90 90) u93 93),Z864,Z864⟩,⟨(R u7 Z1981 7),Z5856,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z7248 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3866⟩⟩,⟨⟨⟨Z247,Z4624,Z247,Z247⟩,⟨(R u71 Z1175 71),Z5488,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,Z6190,Z2255,Z2255⟩,(R Z3232 u64 64)⟩,⟨⟨Z470,Z4854,Z470,Z470⟩,⟨(R Z1574 u29 29),(R Z5591 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2430,Z6472,Z2430,Z2430⟩,Z3447⟩,⟨⟨(R u78 Z695 78),(R Z5256 u100 100),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1763,Z5726,Z1763,Z1763⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6802,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3715⟩,⟨⟨(R u20 Z926 20),(R (R Z5358 u90 90) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z7497,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31180 ok31180)
