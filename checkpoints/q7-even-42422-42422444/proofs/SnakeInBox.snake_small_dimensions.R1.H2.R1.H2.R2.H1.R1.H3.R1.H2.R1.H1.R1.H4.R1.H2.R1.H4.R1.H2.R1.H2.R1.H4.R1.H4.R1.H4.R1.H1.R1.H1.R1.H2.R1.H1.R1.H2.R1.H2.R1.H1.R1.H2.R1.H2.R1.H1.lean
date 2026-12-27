import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s36599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 8560289140584953397286) (lf 155653)) (node (lf 2617548809) (lf 8486340029205837201436) (lf 2617548809) (lf 2617548809)) (node (lf 114912455614661) (lf 8486484170782192386124) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504023779) (lf 7453277316283856453644) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479093893) (lf 3539321) (lf 8560289153779092930622) (lf 112710479093893)) (node (lf 16040468655) (lf 9150422824656682041388) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 720652908340805640) (lf 6375989319) (lf 6375989319)) (node (lf 66527500755017) (lf 1044926379994693652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 100065692762246) (lf 12214919222) (lf 100065692762246) (lf 100065692762246)) (node (lf 16711622839) (lf 8265060179407863906358) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 972867685371379720) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 891813891356016662) (lf 2023543) (lf 2023543))) (node (node (lf 10805829783) (lf 1117009265149542484) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1026932871938015296) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820701) (lf 720652908340871180) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 8560081971703559094304) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3490133) (lf 7674737344151785357360) (lf 1335431)) (node (lf 10994520702000933650442) (lf 8043681221830785957916) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663051) (lf 1117009263874195540) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304034852) (lf 8560199054298754662412) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1302667) (lf 9060401163) (lf 8191327260602071187536) (lf 1302667)) (node (lf 97318457409680) (lf 8265060173910305767468) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750363153) (lf 91262015406088) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960227) (lf 891820483057057812) (lf 16040960227) (lf 16040960227))) (node (node (lf 1261056276323008520) (lf 12482723851) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4362575931) (lf 126456051843126) (lf 4362575931) (lf 4362575931)) (node (lf 8120901719) (lf 101166881308680) (lf 8120901719) (lf 8120901719)) (node (lf 13872496543863466164312) (lf 8560181045397803286550) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87046201075363972919820304) (lf 14630469643) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 14630469696) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338135) (lf 5903633720499123699724) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 8191246169420499304480) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 909834889216999492) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 8412670146501176623132) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 1117012562409111638) (lf 42336231399437) (lf 42336231399437)) (node (lf 56631493189671) (lf 1044917583901540372) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473609) (lf 1116978478823964700) (lf 3288473609) (lf 3288473609)) (node (lf 12416606373) (lf 123156845821996) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229322158224) (lf 855766396733407240) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7315497005) (lf 7010456384819777716246) (lf 7315497005) (lf 7315497005))) (node (node (lf 8043618171440365453450) (lf 126453166161984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860289795624386718) (lf 8412634134196832010298) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123159866671304) (lf 882809985133166600) (lf 123159866671304) (lf 123159866671304)) (node (lf 893021) (lf 7305631313796454940698) (lf 893021) (lf 893021))) (node (node (lf 12013838499) (lf 16644104312) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 8265096218100487585864) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690018337) (lf 7231817308207136849932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 8191147092427720228900) (lf 3457325) (lf 3457325)))) (node (node (node (lf 221195) (lf 3244399) (lf 7305793463174249873470) (lf 221195)) (node (lf 1062944631225090188) (lf 125354795368476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 125359358771296) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407143526567) (lf 855771894291628052) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570224147) (lf 11543830572) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 792721498568917000) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 828753600967917590) (lf 974931) (lf 974931))) (node (node (lf 120957017759898) (lf 981896874993221643) (lf 120957017759898) (lf 120957017759898)) (node (lf 5570617411) (lf 123157785346106) (lf 5570617411) (lf 5570617411)) (node (lf 122610245001371) (lf 999907975236206600) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 8560262112390119358490) (lf 3318163) (lf 3318163))) (node (node (lf 15369281669) (lf 819740898383806492) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874311) (lf 125357748158536) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709890961569) (lf 7969714092754625363980) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408193) (lf 8560081975002093977638) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 8560262121186212380714) (lf 548875)) (node (lf 7046750217) (lf 918820090991345692) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035271) (lf 8486511192379956658252) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892579) (lf 882806691430170636) (lf 1892579) (lf 1892579))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 8560181070686570725444) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 94563771875372) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 792710503452475400) (lf 14027448519) (lf 14027448519)) (node (lf 8121032805) (lf 999895880608120852) (lf 8121032805) (lf 8121032805))) (node (node (lf 1543675913) (lf 102258876825611) (lf 1543675913) (lf 1543675913)) (node (lf 11584834534455804051498) (lf 8043735279319965663286) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 65426780905495) (lf 855775192826560520) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 1044936278686892054) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819095707) (lf 123154362794070) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 981901273039798336) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832853197) (lf 792710503452540940) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 1044936279357980704) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3424599) (lf 7969903263730184568880) (lf 1597579)) (node (lf 11611234467) (lf 109961632350236) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 8412724220483030745172) (lf 13893214411) (lf 13893214411)) (node (lf 130307766132901) (lf 693636807732150292) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1433735) (lf 837755296490422283) (lf 8560289168072744091736) (lf 1433735)) (node (lf 3959873587) (lf 954857684774584364) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502259728) (lf 107756703088648) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906463915) (lf 1044942872669356052) (lf 15906463915) (lf 15906463915))) (node (node (lf 85232590957989897410068490) (lf 109955995140107) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575901) (lf 954865381221597242) (lf 4362575901) (lf 4362575901)) (node (lf 66526426865737) (lf 936845484885409800) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956299961) (lf 8191291199919214952470) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1008894837821505680) (lf 1035951068658057312) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167502018) (lf 15033172032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 105784551419033653416149022) (lf 6493929530858903093260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 8560262115688654241824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3375461) (lf 936857586492899398) (lf 73735)) (node (lf 90673421238059478307602444) (lf 1008892084881113116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 15301640278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108203214782563847118798886) (lf 101165404733460) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 918828887084204039) (lf 5436219409) (lf 5436219409)) (node (lf 1507492) (lf 126455380754476) (lf 1507492) (lf 1507492)) (node (lf 6107603027) (lf 972859988789870600) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 828750302432985110) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888236557) (lf 918844280247222283) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 8043735281518988918842) (lf 105015575691422) (lf 105015575691422)) (node (lf 1117015867454554312) (lf 999903577189629960) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2105581) (lf 7010510430214329516058) (lf 2105581) (lf 2105581))) (node (node (lf 15235080355) (lf 774704902110019612) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 9150539933640156676168) (lf 127007486189767) (lf 127007486189767)) (node (lf 12986944728738600517664) (lf 7969687071156861091852) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408183) (lf 8191210142822503530532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1269899) (lf 3482023) (lf 8560172060188781084734) (lf 1269899)) (node (lf 3288719399) (lf 6863008545114027376684) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 136354743648356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407143297191) (lf 936836688792256532) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 100064618348598) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 100061330014262) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 891800691847462920) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 7969741119849947774998) (lf 679987) (lf 679987))) (node (node (lf 1302559) (lf 13691314252) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 126456320278586) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253801626) (lf 1044946171204288520) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 8191093047033168429088) (lf 3547567) (lf 3547567))) (node (node (lf 6912663591) (lf 8264961085922410414108) (lf 6912663591) (lf 6912663591)) (node (lf 57729259986953) (lf 8043735291414593568844) (lf 57729259986953) (lf 57729259986953)) (node (lf 141302345441441) (lf 7453232280287582666764) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522881) (lf 7969849215037097885734) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 972878686393663536) (lf 77978150488493595035746308)) (node (lf 7046832137) (lf 1008892084880932892) (lf 7046832137) (lf 7046832137)) (node (lf 128107668906181) (lf 9150611993433217990732) (lf 128107668906181) (lf 128107668906181)) (node (lf 1859747) (lf 7453340366678639755276) (lf 1859747) (lf 1859747))) (node (node (lf 253969) (lf 3506557) (lf 8560289157077627813956) (lf 253969)) (node (lf 1450033) (lf 1035922479140831276) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 936825693675814920) (lf 14966972619) (lf 14966972619)) (node (lf 128108608659657) (lf 114361557975060) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5972877321) (lf 954865381221548043) (lf 5972877321) (lf 5972877321)) (node (lf 105015911276699) (lf 1026920777310191670) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348821) (lf 972868784883023880) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 8560145016600784257046) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841503) (lf 125351037157387) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 1117009263874179136) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304989) (lf 891789696731086860) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 8191210140623480274976) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 8560262124484747264048) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 8265060165114212745244) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 8486529211176512684116) (lf 13893198019) (lf 13893198019)) (node (lf 1062977070778040484) (lf 792716001010696212) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1695919) (lf 954848888546885643) (lf 1695919) (lf 1695919)) (node (lf 1532083) (lf 981879282807259180) (lf 1532083) (lf 1532083)) (node (lf 123709085556937) (lf 118753161543688) (lf 123709085556937) (lf 123709085556937)) (node (lf 130857723248842) (lf 1044943972181000212) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 102814874558611) (lf 116553870213131) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592315) (lf 1026922976333267002) (lf 4362592315) (lf 4362592315)) (node (lf 6510288969) (lf 104465953177608) (lf 6510288969) (lf 6510288969)) (node (lf 141303956054201) (lf 8560289131788860375062) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 123156108116112) (lf 15301640199) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412670172895966150788) (lf 16643981376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1008928926708908190) (lf 7674521151578461880332) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 7305658340891777351716) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3506533) (lf 1044946176573243466) (lf 1237127)) (node (lf 130303739125925) (lf 8412697168098940895260) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849541) (lf 8412724223781565628506) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608643271) (lf 909811792090447892) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 11879587985) (lf 11879587985)) (node (lf 65424633159703) (lf 7527109351664846848054) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 765696601867108360) (lf 14295916739) (lf 14295916739)) (node (lf 7449927759) (lf 7969714098252183502870) (lf 7449927759) (lf 7449927759))) (node (node (lf 85837127663781805736280084) (lf 13422362631) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441187619047702576) (lf 116560715481146) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955625001034) (lf 909834881834975240) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 7449862207) (lf 7231889373497756303386) (lf 7449862207) (lf 7449862207))) (node (node (lf 1351717) (lf 774704903586414620) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 1117002666804428872) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 123710025212065) (lf 6125039685380314759180) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 7231889380094826070054) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217805837) (lf 3539315) (lf 8560181067388035842110) (lf 42334217805837)) (node (lf 4228243499) (lf 7822239236948668891180) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 76973665845260) (lf 1695823) (lf 1695823)) (node (lf 8781695141208057757862) (lf 792723697592205332) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5704491029) (lf 954863185621057590) (lf 5704491029) (lf 5704491029)) (node (lf 135802505322663) (lf 1035927976698970166) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237829) (lf 999887084514967560) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023603) (lf 7453250300183650320406) (lf 2023603) (lf 2023603))) (node (node (lf 6375612447) (lf 116554004594699) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 981894675969933376) (lf 15235342531) (lf 15235342531)) (node (lf 6510321755) (lf 999917870841004040) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 7010510433512864399392) (lf 3260685) (lf 3260685))) (node (node (lf 127005875298467) (lf 837755296893321244) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 116561923440716) (lf 57730333745221) (lf 57730333745221)) (node (lf 9445746397716005191840) (lf 828755799320117260) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342661) (lf 7674728331454972461094) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 8560145030894435418160) (lf 1335429)) (node (lf 1333122667527831560) (lf 1116978477548437532) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1044949476249747652) (lf 1008922871206690900) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 107598678076773038304280644) (lf 8191246158425383026700) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187975) (lf 3408255) (lf 8191327255104513048646) (lf 1187975)) (node (lf 11215908654132681342992) (lf 109962706092076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 82464848642056) (lf 16040845519) (lf 16040845519)) (node (lf 128108541542600) (lf 882809985133166612) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5972959241) (lf 981886982677020730) (lf 5972959241) (lf 5972959241)) (node (lf 104466155454618) (lf 8412724203990356328502) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769431) (lf 792726996127137800) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 7969876227838769135638) (lf 16712130743) (lf 16712130743))) (node (node (lf 6509830173) (lf 136348502523990) (lf 6509830173) (lf 6509830173)) (node (lf 112713432342661) (lf 704576) (lf 112713432342661) (lf 112713432342661)) (node (lf 8265136760400524181660) (lf 999876089398591500) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326235) (lf 8560172043696106668064) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 972881985465417790) (lf 4630618117)) (node (lf 26941055131661) (lf 9150503880653881835548) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 136353669906516) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 891795194289242132) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 1008892087766876188) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 8265123224305089069100) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322191048) (lf 738672804676943880) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 130857051963562) (lf 1044953867785797652) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 120409073868947) (lf 119856096297024) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 109963645616186) (lf 4228341815) (lf 4228341815)) (node (lf 136904298930389) (lf 118759604551688) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058410315055288) (lf 6272613645666841002010) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3422871587) (lf 1117018060974129252) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 8486421118188385828936) (lf 56630687883331) (lf 56630687883331)) (node (lf 122610177917086) (lf 6125012663782550487052) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195179) (lf 828759099465662500) (lf 3195179) (lf 3195179)))) (node (node (node (lf 139273) (lf 3424615) (lf 999917876880851032) (lf 139273)) (node (lf 130303739076749) (lf 8486511165991677591580) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 125358956118106) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407277777063) (lf 747685501624123412) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503480342) (lf 8264979114614571089974) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 981901281160872082) (lf 909811792090447880) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16040911023) (lf 6493992586751244533782) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506840682651) (lf 1117002668079775816) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 1116994970223034426) (lf 1597507) (lf 1597507)) (node (lf 12765570287405265141786) (lf 1044942872669356040) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 210014103650366) (lf 1044936278955327514) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 15369281699) (lf 8486276978811053899804) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 8412724213885960978504) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345490641) (lf 7231844329804901122060) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522875) (lf 7010555472807673069606) (lf 3522875) (lf 3522875)))) (node (node (node (lf 95118293082253) (lf 3424633) (lf 8560226103384309628990) (lf 95118293082253)) (node (lf 7449600047) (lf 7527109346167288709164) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 855780694075883568) (lf 7449747535) (lf 7449747535)) (node (lf 1908841) (lf 855775192826560532) (lf 1908841) (lf 1908841))) (node (node (lf 5838921751) (lf 981884783653765174) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 109963377180726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960574963908) (lf 792723697592205320) (lf 120960574963908) (lf 120960574963908)) (node (lf 135255098540210) (lf 7969786155846221561878) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 4228112407) (lf 1026937269984591883) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 1117002666804314176) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 1071978764487606280) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 7453250305681208459296) (lf 3211535) (lf 3211535))) (node (node (lf 1035927981061849222) (lf 837755298369716252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 13690912844) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859683) (lf 7674611223571009454092) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 8560181054193896308774) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 7969786166841337839658) (lf 286725)) (node (lf 7046750245) (lf 102265050841116) (lf 7046750245) (lf 7046750245)) (node (lf 119310502125765) (lf 119860458373196) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876195) (lf 7674638245168773726220) (lf 1876195) (lf 1876195))) (node (node (lf 112711552835717) (lf 3187075) (lf 8781695118660283990078) (lf 112711552835717)) (node (lf 11745452199) (lf 900814488306450476) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 738667307118723080) (lf 7449731143) (lf 7449731143)) (node (lf 8121032807) (lf 855780690384781332) (lf 8121032807) (lf 8121032807))) (node (node (lf 100066162565254) (lf 12214255627) (lf 100066162565254) (lf 100066162565254)) (node (lf 16644513974) (lf 8412634131997808754742) (lf 16644513974) (lf 16644513974)) (node (lf 52232641470535) (lf 1044925280483049480) (lf 52232641470535) (lf 52232641470535)) (node (lf 991351) (lf 936849887629803542) (lf 991351) (lf 991351))) (node (node (lf 12819112095) (lf 119855827861590) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 13690830912) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241755165) (lf 738667307118788620) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 855785095008075808) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3539285) (lf 7969885249331675054128) (lf 1597575)) (node (lf 102816082665643) (lf 8265042150715703230492) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 8265123246295321624660) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108474425509) (lf 8781559983183671934988) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433739) (lf 1105931) (lf 8560262142076933308496) (lf 1433739)) (node (lf 11879694480) (lf 8412634126500250615852) (lf 11879694480) (lf 11879694480)) (node (lf 101553310987325458780586000) (lf 96760244633608) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040960203) (lf 909834881834975252) (lf 16040960203) (lf 16040960203))) (node (node (lf 1269787) (lf 1116994971229945914) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 136351656640566) (lf 4094124077) (lf 4094124077)) (node (lf 53332287332425) (lf 855780690384781320) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264583272) (lf 8781541974282720559126) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 123705863954589) (lf 14630871130) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 1117012562409111616) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690001951) (lf 6051207673089068548108) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 8560181050895361425440) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 936856486981271620) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 8486457122796149047324) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1026943867054456918) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808136231) (lf 738675003700232212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957257) (lf 819749693805658123) (lf 5435957257) (lf 5435957257)) (node (lf 12349489316) (lf 9150593961442522431532) (lf 12349489316) (lf 12349489316)) (node (lf 1008921229187940496) (lf 882787994900283400) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941733) (lf 8191048005539336503318) (lf 1941733) (lf 1941733))) (node (node (lf 8043618172539877081226) (lf 1105984) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844192430) (lf 112162668904506) (lf 105015844192430) (lf 105015844192430)) (node (lf 136354476007636) (lf 891817184522125320) (lf 136354476007636) (lf 136354476007636)) (node (lf 892989) (lf 7674566195271317061658) (lf 892989) (lf 892989))) (node (node (lf 15235063971) (lf 16643981323) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 8412670170690432434248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332689952801) (lf 7305604284502109274124) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 8560081973902582349860) (lf 3522861) (lf 3522861)))) (node (node (node (lf 352267) (lf 3285391) (lf 7674728344649111994430) (lf 352267)) (node (lf 1062946280693858444) (lf 9150611967044938924060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 126458870415456) (lf 130305886822541) (lf 130305886822541)) (node (lf 127008828350631) (lf 882793492458504212) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403111059) (lf 11543085067) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 900819985864589366) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 101165807435784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 7010510428015306260502) (lf 974899) (lf 974899))) (node (node (lf 990879889489084556) (lf 1008918475777507404) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6644359235) (lf 9150593969139103825978) (lf 6644359235) (lf 6644359235)) (node (lf 120410684874907) (lf 1044943972181000200) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 6125057710773940551712) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 7527091322972686172188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 9150611991234194735176) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709890896033) (lf 7453223273088327909388) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440961) (lf 855785095410728998) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 855785096081817648) (lf 286739)) (node (lf 3288637449) (lf 954848888547180572) (lf 3288637449) (lf 3288637449)) (node (lf 128107668906183) (lf 123158993305676) (lf 128107668906183) (lf 128107668906183)) (node (lf 15504007363) (lf 909828289194442764) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7969930296323065118788) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 981879282807078956) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 101164465094664) (lf 14966989007) (lf 14966989007)) (node (lf 7047258185) (lf 1044931877552914452) (lf 7047258185) (lf 7047258185))) (node (node (lf 5972877333) (lf 102263910039610) (lf 5972877333) (lf 5972877333)) (node (lf 11584834534455804051482) (lf 8412670160794827784246) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 103367511432038939215151174) (lf 882796790993436680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974951) (lf 7305766419586253045782) (lf 974951) (lf 974951))) (node (node (lf 14966579355) (lf 123151745466379) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 1008922871206674496) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853149) (lf 101164465160204) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 7231979448788838760480) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3490135) (lf 7969930285327948841008) (lf 1335443)) (node (lf 12550774955) (lf 7822338307344378200092) (lf 12550774955) (lf 12550774955)) (node (lf 120410282221763) (lf 8486511196778003169364) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108474179749) (lf 720658405899026452) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695879) (lf 837755301926486044) (lf 1695879) (lf 1695879)) (node (lf 3691405347) (lf 8043735273822407524396) (lf 3691405347) (lf 3691405347)) (node (lf 114912858317001) (lf 108856348934152) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040878251) (lf 936857579513495572) (lf 16040878251) (lf 16040878251))) (node (node (lf 87421711769747) (lf 112155286831115) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094009373) (lf 102260353269818) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 972874282441244680) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456441) (lf 8560226081394077073430) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123156108132508) (lf 15033491552) (lf 123156108132508) (lf 123156108132508)) (node (lf 7822338331541218279556) (lf 1117015860944044096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025195727) (lf 7010438364923710062604) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 8560289137286418513952) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3391845) (lf 972886383511928902) (lf 188423)) (node (lf 97318390292645) (lf 10469687324) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 15435874390) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214755541699262988326) (lf 855768595756695572) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10805715085) (lf 918828891043889196) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 136350985551916) (lf 1499191) (lf 1499191)) (node (lf 5704933443) (lf 999881586956746760) (lf 5704933443) (lf 5704933443)) (node (lf 15906676909) (lf 7010483406417541988374) (lf 15906676909) (lf 15906676909))) (node (node (lf 15944730714125) (lf 954873077803057163) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 8265096210403906191418) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1794139) (lf 1044939574134423560) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 7305658335394219212826) (lf 2105565) (lf 2105565))) (node (node (lf 12013887651) (lf 7379472334386467536924) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 981894675970048072) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 12986944728738600452128) (lf 8191048000041778364428) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424567) (lf 8560145024297365651492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1400971) (lf 3359091) (lf 7674737351848366751806) (lf 1400971)) (node (lf 4228259887) (lf 819749694476828716) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 136354877866086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805189808295) (lf 972865486348091412) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 100059853537291) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 981884780365217846) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 909815090625380360) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13651122103079349665842) (lf 8191102048734865047574) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214846491) (lf 13690830859) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 136351925076026) (lf 15235326147) (lf 15235326147)) (node (lf 990912328639266970) (lf 972891874627551240) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 8560027928508030550048) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952352403462) (lf 8412535038512355262492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 8265096220299510841420) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345375905) (lf 7674593209172499939340) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 8191210143922015158310) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1044936280431722544) (lf 1106053)) (node (lf 1333122667527847972) (lf 1026906483658850332) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128107668971721) (lf 126457528238156) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876069) (lf 8191210129628363997196) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 3539325) (lf 7969930297422576746566) (lf 647215)) (node (lf 4362477615) (lf 11543248940) (lf 4362477615) (lf 4362477615)) (node (lf 16040714443) (lf 972854491231649800) (lf 16040714443) (lf 16040714443)) (node (lf 136904835915977) (lf 118759604551700) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214764553) (lf 102260353220619) (lf 2214764553) (lf 2214764553)) (node (lf 105015911211163) (lf 12214517814) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106603593) (lf 999890383049900040) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798647) (lf 7305793441184017317910) (lf 7986798647) (lf 7986798647))) (node (node (lf 1318945) (lf 126452897726550) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 119852807929920) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832804045) (lf 909804095509004300) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 8560145022098342395936) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3473755) (lf 8560289146082511536176) (lf 1089541)) (node (lf 6862972516324592599178) (lf 8412634117704157593628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 125358553464916) (lf 14698537163) (lf 14698537163)) (node (lf 1044961022799544484) (lf 101165136265236) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7600842271574581133446) (lf 954848892238331932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 1008900880974135340) (lf 1466531) (lf 1466531)) (node (lf 114912724066449) (lf 122052099080200) (lf 114912724066449) (lf 114912724066449)) (node (lf 130857723248810) (lf 936859778536783892) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 120407060603027) (lf 9060401216) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592311) (lf 1035930175722225722) (lf 4362592311) (lf 4362592311)) (node (lf 8120967257) (lf 107764488110088) (lf 8120967257) (lf 8120967257)) (node (lf 136904835801273) (lf 8781650060673777647638) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2617548835) (lf 15301927012) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 7822338331533634011208) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123160269373598) (lf 8191029985643268849676) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424553) (lf 7969741127546529169444) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1368199) (lf 3539301) (lf 972891881070067792) (lf 1368199)) (node (lf 97318390243469) (lf 119857237147676) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 8486511200076538052698) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608643239) (lf 936833390257324052) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14027071633) (lf 94563771711499) (lf 14027071633) (lf 14027071633)) (node (lf 11437260579116744491030) (lf 7822257256844736544822) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916691) (lf 101165404733448) (lf 14295916691) (lf 14295916691)) (node (lf 7449927727) (lf 8191075027137100775446) (lf 7449927727) (lf 7449927727))) (node (node (lf 85837127663781805736280076) (lf 13422878792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441187619047702560) (lf 9150539925943575281722) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12765570287955625000986) (lf 936856480001851400) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652382) (lf 7969759136447480545306) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6778363941) (lf 8043555121041219354652) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177349128326) (lf 8265123239698251857992) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123710025179345) (lf 6272613637970259607564) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 7453250308979743342630) (lf 3391803) (lf 3391803)))) (node (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 8781541996272953114686) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 8264961094718503436332) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 792710508083281932) (lf 5436465227) (lf 5436465227)) (node (lf 9076843046387410583718) (lf 891802890870751252) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5704425477) (lf 954863182198259723) (lf 5704425477) (lf 5704425477)) (node (lf 135801968320663) (lf 12214337590) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573217476) (lf 1044923081459761160) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859795) (lf 7010555464011580047382) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 116557561380948) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1008916274136809536) (lf 14161633475) (lf 14161633475)) (node (lf 6241869909) (lf 1044953867785797640) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 7969741125347505913888) (lf 3293453) (lf 3293453))) (node (node (lf 127005875364007) (lf 7379535384781250838556) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 981896874993303628) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445746397716005126304) (lf 7010528436916257636364) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162439) (lf 7969876236634862157862) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 7305793455477668479024) (lf 1597573)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258756) (lf 1026937269984608340) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 107598678076773038304280612) (lf 8781541968785162420236) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1302673) (lf 3441023) (lf 8560262136579375169606) (lf 1302673)) (node (lf 97318457409680) (lf 7822338316140471222316) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 84664140333064) (lf 1712209) (lf 1712209)) (node (lf 1117020816129425608) (lf 972881979022753812) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1261056276323024916) (lf 1026922976333217803) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 104466155389082) (lf 123157516910646) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510288983) (lf 101166478606344) (lf 6510288983) (lf 6510288983)) (node (lf 16577781943) (lf 8560172038198548529174) (lf 16577781943) (lf 16577781943))) (node (node (lf 35736342732817) (lf 1008926169741606923) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377215173) (lf 136347495612480) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826911) (lf 1044912086343385100) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 7453376406470775062560) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 999903583229689918) (lf 2483200005)) (node (lf 24741897609229) (lf 954848888681562140) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 1026940568519524438) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029942616135) (lf 909809593067159572) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 1035913685262712860) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 8412697176895033917484) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 747680004065902600) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941613) (lf 1071978764487606292) (lf 1941613) (lf 1941613))) (node (node (lf 6862900449933387776138) (lf 123151745286155) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 7822338323837052616762) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762026697) (lf 122058139484168) (lf 136903762026697) (lf 136903762026697)) (node (lf 1121531562716496056) (lf 828750302701420570) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6644097059) (lf 15436144742) (lf 6644097059) (lf 6644097059)) (node (lf 56630687948871) (lf 112163608428616) (lf 56630687948871) (lf 56630687948871)) (node (lf 1843297) (lf 6272586616372495335436) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7010555471708161441828) (lf 3309867) (lf 3309867)))) (node (node (node (lf 598025) (lf 3457383) (lf 1044953873154637912) (lf 598025)) (node (lf 792728653582860428) (lf 123155772080156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323589) (lf 126458467762266) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805324288199) (lf 765699900402040852) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 1008900883859898412) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 8412553067204515938358) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 936833390257324040) (lf 1744981) (lf 1744981)) (node (lf 131407076245678) (lf 7674584207470803320854) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 121506572230797) (lf 954875276826345483) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 8265123232001670463546) (lf 4765294659) (lf 4765294659)) (node (lf 121510733373595) (lf 909835981346619400) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 7305766421785276301338) (lf 17249018081) (lf 17249018081))) (node (node (lf 11611185285) (lf 94568469331996) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 123158724870216) (lf 57729259987013) (lf 57729259987013)) (node (lf 123710025113761) (lf 7305631306099873546252) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309887) (lf 7305703377987562766374) (lf 3309887) (lf 3309887)))) (node (node (node (lf 112710479126669) (lf 3449251) (lf 8191327250706466537534) (lf 112710479126669)) (node (lf 11879702699) (lf 8412553061706957799468) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 104465953628222) (lf 5302214727) (lf 5302214727)) (node (lf 66527500755045) (lf 891803990382395412) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517546408279781031942) (lf 1008906381149601846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 7822338321638029361206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960776315076) (lf 101166075904008) (lf 120960776315076) (lf 120960776315076)) (node (lf 991349) (lf 8191147084731138834454) (lf 991349) (lf 991349))) (node (node (lf 6375596055) (lf 1035944471588290644) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 112155958018112) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510321741) (lf 1071984262045827080) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 7010555469509138186272) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981531652230) (lf 8043618171436002656284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 1117004865827684428) (lf 57729796874249) (lf 57729796874249)) (node (lf 6913040483) (lf 7969759128750899150860) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 7969930279830390702118) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155659) (lf 3342667) (lf 8560181056392919564330) (lf 155659)) (node (lf 3288653833) (lf 9150422815860589019164) (lf 3288653833) (lf 3288653833)) (node (lf 128106595147973) (lf 9150566957436944203852) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369789635) (lf 7969786150348663422988) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552966797) (lf 3219847) (lf 7674737355146901635140) (lf 112711552966797)) (node (lf 12819226795) (lf 918828887084367916) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 747674506507681800) (lf 7449862223) (lf 7449862223)) (node (lf 7047274569) (lf 936845484885409812) (lf 7047274569) (lf 7047274569))) (node (node (lf 819742003734659206) (lf 12214951990) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 112162400469046) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 792724797103849480) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 972878684648833046) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966595743) (lf 119852807929867) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 1117004865827602496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305051) (lf 747674506507747340) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 891813892027105312) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3359063) (lf 8191246178216592326704) (lf 1204363)) (node (lf 11745468587) (lf 8412616103305648078876) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500821782538) (lf 8412697198885266473044) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 125909316706469) (lf 8560262104693537964044) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 819740897712504843) (lf 8560289163674697580624) (lf 1695883)) (node (lf 11879678096) (lf 112161729380396) (lf 11879678096) (lf 11879678096)) (node (lf 12396576851988690042896) (lf 12348194824) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040960171) (lf 936856480001851412) (lf 16040960171) (lf 16040960171))) (node (node (lf 50031738724379) (lf 1116994971498381370) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 900822184887844922) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769429) (lf 882802288551657480) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583256) (lf 7674755344256643710998) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 123705863938193) (lf 1117012563684425818) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 1026943867054456896) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087639) (lf 6124994649384040972300) (lf 6376087639) (lf 6376087639)) (node (lf 3277089) (lf 8560226086891635212320) (lf 3277089) (lf 3277089)))) (node (node (node (lf 107763146522757) (lf 3514795) (lf 972885284000301124) (lf 107763146522757)) (node (lf 90673421238059478307651596) (lf 116558702215196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458639373) (lf 15033172054) (lf 51132458639373) (lf 51132458639373)) (node (lf 65427854647335) (lf 747682203089190932) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288604689) (lf 837764092583575563) (lf 3288604689) (lf 3288604689)) (node (lf 1507506) (lf 125355869110316) (lf 1507506) (lf 1507506)) (node (lf 1728595) (lf 891795194289242120) (lf 1728595) (lf 1728595)) (node (lf 1941709) (lf 6125039690877872898070) (lf 1941709) (lf 1941709))) (node (node (lf 1286173) (lf 524299) (lf 1286173) (lf 1286173)) (node (lf 105015844192414) (lf 9150503897146556252218) (lf 105015844192414) (lf 105015844192414)) (node (lf 136354006204616) (lf 936853181466918920) (lf 136354006204616) (lf 136354006204616)) (node (lf 761917) (lf 7969714100451206758426) (lf 761917) (lf 761917))) (node (node (lf 11476983971) (lf 16644137080) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 8486457146985404858440) (lf 113812943986883) (lf 113812943986883)) (node (lf 53332287299617) (lf 7453178237092054122508) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 855785095276511268) (lf 3309873) (lf 3309873)))) (node (node (node (lf 614411) (lf 3309935) (lf 7969876249829001691198) (lf 614411)) (node (lf 1433647) (lf 126454307012636) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 136354475212896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805726941383) (lf 891800691847462932) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013723795) (lf 837769595309211702) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 918834384642506806) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 855771894291628040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 7305658333195195957270) (lf 811091) (lf 811091))) (node (node (lf 120956816408716) (lf 1026932874555457612) (lf 120956816408716) (lf 120956816408716)) (node (lf 13356277955) (lf 8486529196882861523002) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867210) (lf 1071965570347876360) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 6493992592248802672672) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 7822239228152575868956) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 126457259802696) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345441489) (lf 7969732107153134878732) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473729) (lf 1044936279760633894) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3539277) (lf 882806693846089776) (lf 548883)) (node (lf 7046832165) (lf 85767678853148) (lf 7046832165) (lf 7046832165)) (node (lf 119311039013061) (lf 9150593979034708475980) (lf 119311039013061) (lf 119311039013061)) (node (lf 15504007331) (lf 936849886958714892) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980976582794) (lf 3441021) (lf 8560226106682844512324) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 1008900880973955116) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 882782497342062600) (lf 16040730831) (lf 16040730831)) (node (lf 8121032777) (lf 104465953177620) (lf 8121032777) (lf 8121032777))) (node (node (lf 2214780937) (lf 918836583665713163) (lf 2214780937) (lf 2214780937)) (node (lf 11584834534455803985946) (lf 116560447045686) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 103367511432038939215151126) (lf 891803990382395400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974935) (lf 7969849206241004863510) (lf 974935) (lf 974935))) (node (node (lf 12819095703) (lf 123154631229526) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 1026937269984591936) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101305045) (lf 855760899175251980) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 7674701306558673305632) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3359067) (lf 8560226095687728234544) (lf 1597587)) (node (lf 11745452195) (lf 918820091662532636) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 123159530176596) (lf 13758980291) (lf 13758980291)) (node (lf 130307497435301) (lf 738672804676943892) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433759) (lf 85766202163211) (lf 1433759) (lf 1433759)) (node (lf 3959840803) (lf 8412670155297269645356) (lf 3959840803) (lf 3959840803)) (node (lf 123709085573325) (lf 111055640625160) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040681643) (lf 972886377069330452) (lf 16040681643) (lf 16040681643))) (node (node (lf 102815008792731) (lf 112159514787904) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 981886979388473402) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 999895880608120840) (lf 8120901717) (lf 8120901717)) (node (lf 136905775325369) (lf 8191327228716233981974) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1008894837821505680) (lf 15033171979) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412634141899923931268) (lf 15301640256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025195679) (lf 7231799293808627335180) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 6494001601647080685604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3424613) (lf 1044943977549987910) (lf 319495)) (node (lf 97318390292621) (lf 1116978477548617756) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 1117019159478976598) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214782563847118569510) (lf 882790193923571732) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11879456909) (lf 918828887084204043) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 837769590544482358) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 1044917583901540360) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 7231844335302459260950) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888187405) (lf 109960223178824) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356260897) (lf 8412670162993851039802) (lf 35738356260897) (lf 35738356260897)) (node (lf 52232909905947) (lf 1071961172301299720) (lf 52232909905947) (lf 52232909905947)) (node (lf 1941725) (lf 7453232287984164061210) (lf 1941725) (lf 1941725))) (node (node (lf 15235113123) (lf 7527046286976412385308) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 1008916274136924232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 12986944727638820388896) (lf 8781343810401557757964) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473719) (lf 8560262117887677497380) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1663115) (lf 3391859) (lf 7969885257028256448574) (lf 1663115)) (node (lf 7449485359) (lf 7379517379178834346028) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 7851900936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076870068535266394310) (lf 1044923081459761172) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 945853788618670227) (lf 100064886784054) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 100617327796375) (lf 1008906378532094006) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 936836688792256520) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 8560036930209727168534) (lf 2023651) (lf 2023651))) (node (node (lf 2214846487) (lf 1117004867103031372) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 954873077803057216) (lf 13624729795) (lf 13624729795)) (node (lf 999919527894007962) (lf 999913472794427400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 6494001599448057430048) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360931) (lf 100066027552796) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729796874309) (lf 8412670172889455689804) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005191888) (lf 8191102043237306908684) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178821) (lf 8560145025396877279270) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 7674701315354766327856) (lf 1138821)) (node (lf 1333122666856742920) (lf 1035913683047809052) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8560262142083443769540) (lf 136353133035596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 59930162520133) (lf 7453367388276404027404) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 8191291226307494019142) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 1116987273641459756) (lf 4362477613) (lf 4362477613)) (node (lf 14966972615) (lf 999876089398525960) (lf 14966972615) (lf 14966972615)) (node (lf 136904835899593) (lf 122058139484180) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5972959253) (lf 102263910219834) (lf 5972959253) (lf 5972959253)) (node (lf 102816351084699) (lf 8412697182392592056374) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882133) (lf 1044926379994693640) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 7453367393773962166294) (lf 7986667575) (lf 7986667575))) (node (node (lf 35736342749213) (lf 1106006) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747322053) (lf 123151745466432) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 936825693675880460) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 7305793446681575456800) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 891817192172601406) (lf 4630585349)) (node (lf 1417261) (lf 8486421093999130017820) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 9150611997831264501844) (lf 14698504387) (lf 14698504387)) (node (lf 1062975421309026468) (lf 855766396733407252) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187857) (lf 85771235803164) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 11543429164) (lf 1466515) (lf 1466515)) (node (lf 123709085556881) (lf 127550328307720) (lf 123709085556881) (lf 123709085556881)) (node (lf 130857723052202) (lf 1044949469739221012) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 120409073885339) (lf 5771886603) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592303) (lf 12482773050) (lf 4362592303) (lf 4362592303)) (node (lf 8120901705) (lf 108863999754248) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186392) (lf 6051252716781923729434) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2885984291) (lf 15301640203) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 918844280918343752) (lf 1630279) (lf 1630279)) (node (lf 1008928926708908190) (lf 8781325796003048243212) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 8560036937906308562980) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1630343) (lf 3359079) (lf 999913478834339920) (lf 1630343)) (node (lf 130304007577765) (lf 9150566931048665137180) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 123159932829786) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805726957799) (lf 972862187813158932) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 837769592020877366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 882790193923571720) (lf 14698569923) (lf 14698569923)) (node (lf 1648378493358686254) (lf 8560009908611962896406) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 85837127663781805736230924) (lf 13422362635) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1441187619047604256) (lf 1026922976333447226) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12765570287955624935450) (lf 972885277557686280) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640652350) (lf 7969786158045244817434) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 11611185315) (lf 8264916049926136627228) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 8486484168583169130568) (lf 1646665) (lf 1646665)) (node (lf 141302345490649) (lf 828750301761896460) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440955) (lf 8191120071929467584550) (lf 3440955) (lf 3440955)))) (node (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 7969930293024530235454) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 100067101294636) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 972865488294707232) (lf 5436465223) (lf 5436465223)) (node (lf 9076870068535266164902) (lf 792724797103849492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 100064618528822) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1116992771199598646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960776315090) (lf 747687700647411720) (lf 120960776315090) (lf 120960776315090)) (node (lf 1859763) (lf 7305703369191469744150) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 981901273039798283) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1035937872303685696) (lf 15235375299) (lf 15235375299)) (node (lf 6241869901) (lf 1071975465952673800) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 8191102054232423186464) (lf 3326221) (lf 3326221))) (node (node (lf 819750800901554310) (lf 7527109337371195686940) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 1008918473160179788) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445746397715736690848) (lf 7305676342096147333132) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211591) (lf 7674737338654227218470) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 7674728336952530599984) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 7822320292945868685340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874766045382) (lf 1035944469373567060) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 107598678058756990325784612) (lf 7969903243938975268876) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1433745) (lf 3506559) (lf 8560289158177139441734) (lf 1433745)) (node (lf 11879694508) (lf 918828887755554860) (lf 11879694508) (lf 11879694508)) (node (lf 53331750412361) (lf 87963077869576) (lf 53331750412361) (lf 53331750412361)) (node (lf 136355080093896) (lf 999903577189629972) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1261056275651919880) (lf 1026922978950807610) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 102816283967642) (lf 9150593966940080570422) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426882121) (lf 891806189405683720) (lf 66526426882121) (lf 66526426882121)) (node (lf 136356019617974) (lf 7674737329858134196246) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 53330676293661) (lf 1008926172627337306) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 1008926169741606976) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690034775) (lf 1071933684510261260) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 7674737335355692335136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 1044939579503476798) (lf 4630683653)) (node (lf 26941055082509) (lf 8043735265026314502172) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1035947767908483158) (lf 44535388921869) (lf 44535388921869)) (node (lf 61029942616103) (lf 936831191234035732) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 10470088732) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 119858310889516) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 792716001010696200) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7315693645) (lf 5903651740395191353366) (lf 7315693645) (lf 7315693645))) (node (node (lf 8043492070650799079562) (lf 125351036977163) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 918836584336949306) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904298930377) (lf 127555697704968) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058409375531192) (lf 7010483408616565243930) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 11208532131) (lf 15435874315) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 954873077937373256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690051105) (lf 828747003226963980) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326251) (lf 7305703376888051138596) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138699) (lf 3539303) (lf 1071975470918910040) (lf 1138699)) (node (lf 1062946280693907620) (lf 9150593952646429409308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724033677) (lf 136354072559706) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805324288167) (lf 792721498568917012) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 8486340043499488362550) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 738678302235164680) (lf 46734814781461) (lf 46734814781461)) (node (lf 958515) (lf 7969732112650693017622) (lf 958515) (lf 958515))) (node (node (lf 121506840682637) (lf 112159246434380) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033730115) (lf 8412697184591615311930) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 936857579513495560) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249009888) (lf 8191210137324945391642) (lf 17249009888) (lf 17249009888))) (node (node (lf 15369347237) (lf 9150359765465805717532) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345490593) (lf 7453205258689818394636) (lf 141302345490593) (lf 141302345490593)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552868493) (lf 3473785) (lf 8560262132181328658494) (lf 112711552868493)) (node (lf 11879702695) (lf 8486340038001930223660) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 76967156219912) (lf 6375989323) (lf 6375989323)) (node (lf 57731273498697) (lf 936839987327189012) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 819742003734659206) (lf 1035927979182309430) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 918834385313693750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 855774093314916360) (lf 52232775721031) (lf 52232775721031)) (node (lf 958565) (lf 8560081966206000955414) (lf 958565) (lf 958565))) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 981896874993221696) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321693) (lf 675616911396077580) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 7305703374689027883040) (lf 3260687) (lf 3260687))) (node (node (lf 8486322024707295297670) (lf 8264979100320919928860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 8265123241897275113548) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778806339) (lf 8191120057635816423436) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 8191327237512327004198) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286731) (lf 3391821) (lf 7969903260431649685546) (lf 286731)) (node (lf 7046832167) (lf 900805692213428252) (lf 7046832167) (lf 7046832167)) (node (lf 119311039013063) (lf 8412724216084984234060) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369789603) (lf 8560081960708442816524) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 7969885260326791331908) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 954857684640202796) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 765688905285599240) (lf 14027448523) (lf 14027448523)) (node (lf 66527500738633) (lf 972874282441244692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214780949) (lf 1116992772206690358) (lf 2214780949) (lf 2214780949)) (node (lf 34638576050203) (lf 954863182332723254) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641372183) (lf 101166210138120) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 999900282413105174) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671579287) (lf 119856096297046) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 116554004594752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853205) (lf 765688905285664780) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 999900283084193824) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3408215) (lf 8560181059691454447664) (lf 1335435)) (node (lf 102815948431523) (lf 8486403079600620503068) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175256455500754599946) (lf 119860995244116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130307766132933) (lf 8781650055176219508748) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1302663) (lf 819740903416971292) (lf 8781695128555888640080) (lf 1302663)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 104457765552136) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906660555) (lf 972885277557686292) (lf 15906660555) (lf 15906660555))) (node (node (lf 85231410240267290920763402) (lf 109960223064128) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575917) (lf 918836583665762362) (lf 4362575917) (lf 4362575917)) (node (lf 6510288981) (lf 891809487940616200) (lf 6510288981) (lf 6510288981)) (node (lf 1693419988130267224) (lf 7969930271034297679894) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 88521290514576) (lf 1026943869671735392) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377182341) (lf 1035951066443415616) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376087583) (lf 6272568601973985820684) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 8191327234213792120864) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1044942878038360132) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 981870486714236956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 1117015860944044118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108203214782563847118798918) (lf 765696601867108372) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 900814488306286603) (lf 5436088337) (lf 5436088337)) (node (lf 1458340) (lf 9150611975841031946284) (lf 1458340) (lf 1458340)) (node (lf 5839167571) (lf 936831191234035720) (lf 5839167571) (lf 5839167571)) (node (lf 1941677) (lf 6493974572352735019030) (lf 1941677) (lf 1941677))) (node (node (lf 18143888236565) (lf 1138752) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 954865381355978810) (lf 105015844126878) (lf 105015844126878)) (node (lf 136354476007624) (lf 972881979022753800) (lf 136354476007624) (lf 136354476007624)) (node (lf 1711431637323710524) (lf 6272640667264605274138) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12013854883) (lf 6862963500321660567580) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 116561655005256) (lf 127007083520195) (lf 127007083520195)) (node (lf 12986944728738600517712) (lf 7674539165976971395084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 7969849213937586257956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155211) (lf 3342703) (lf 8191237178713918963774) (lf 1155211)) (node (lf 3288719403) (lf 136349911810076) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 126459138850916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805726941351) (lf 909815090625380372) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 837769595577647158) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 954863182198341686) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 882793492458504200) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811059) (lf 7674593214670058078230) (lf 811059) (lf 811059))) (node (node (lf 120957017759884) (lf 13690830855) (lf 120957017759884) (lf 120957017759884)) (node (lf 13624713411) (lf 125356808634426) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253867162) (lf 936859778536783880) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 7010501426313609642016) (lf 3514795) (lf 3514795))) (node (node (lf 6912532515) (lf 8043600157037493141532) (lf 6912532515) (lf 6912532515)) (node (lf 48933166964745) (lf 136352864600136) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709622460577) (lf 6494001588452941152268) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506497) (lf 7305766428382346068006) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 891813893100847152) (lf 548899)) (node (lf 7046733833) (lf 981870486714056732) (lf 7046733833) (lf 7046733833)) (node (lf 128107132035269) (lf 125358016593996) (lf 128107132035269) (lf 128107132035269)) (node (lf 1859779) (lf 7305766414088694906892) (lf 1859779) (lf 1859779))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 8560262135479863541828) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 1026915279751872556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 909804095508938760) (lf 13893198023) (lf 13893198023)) (node (lf 136904835916005) (lf 108863999754260) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5972959255) (lf 918836587893719098) (lf 5972959255) (lf 5972959255)) (node (lf 105015911276715) (lf 1008906378532274230) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 936839987327189000) (lf 1777753) (lf 1777753)) (node (lf 974903) (lf 8191210135125922136086) (lf 974903) (lf 974903))) (node (node (lf 14966579351) (lf 125353386082390) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 14227767360) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305037) (lf 882782497342128140) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 7969849211738563002400) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597603) (lf 3391835) (lf 8191327243009885143088) (lf 1597603)) (node (lf 12550791339) (lf 8043699236229295472668) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 9150593983432754987092) (lf 14698520779) (lf 14698520779)) (node (lf 1062977070778040516) (lf 747680004065902612) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1695903) (lf 85771235622940) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 116559775957036) (lf 1499315) (lf 1499315)) (node (lf 123709085573321) (lf 114354578161672) (lf 123709085573321) (lf 123709085573321)) (node (lf 15235375275) (lf 999907975236206612) (lf 15235375275) (lf 15235375275))) (node (node (lf 120407194837147) (lf 116557292929088) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 1008908577555349562) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769417) (lf 1044931877552914440) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185273) (lf 8560262110191096102934) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123156108132496) (lf 15033524320) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670170696942895236) (lf 15435874368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123160269373646) (lf 7453160222693544607756) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375401) (lf 828753601907441700) (lf 3375401) (lf 3375401)))) (node (node (node (lf 581639) (lf 3457381) (lf 936859785516154954) (lf 581639)) (node (lf 95119232770189) (lf 8265123215508996046876) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 16643981398) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407277777123) (lf 891797393312530452) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026940557) (lf 918828891312324652) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 7379535399074901999670) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 720660604922314760) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 7305631311597431685142) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521677) (lf 1008916276754251848) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738356162593) (lf 8486457139288823463994) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909840411) (lf 891820483057057800) (lf 52232909840411) (lf 52232909840411)) (node (lf 17181802716) (lf 8191102050933888303130) (lf 17181802716) (lf 17181802716))) (node (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 13422477384) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025212113) (lf 6051252709085342334988) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 7010528451209908797478) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155085) (lf 3424627) (lf 8191246185913173721150) (lf 1155085)) (node (lf 3154468903) (lf 7527091331768779194412) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 127551201411080) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9076870068535266394278) (lf 747687700647411732) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5704425491) (lf 900819990092513334) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 1026920777310011446) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 972865486348091400) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 6494019608349008805910) (lf 2023635) (lf 2023635))) (node (node (lf 4228128799) (lf 116557292945492) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 109956934729792) (lf 14161600707) (lf 14161600707)) (node (lf 1810525) (lf 1044949469739221000) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 127005338427555) (lf 9150404801462079504412) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120437257) (lf 8486457149184428113996) (lf 44535120437257) (lf 44535120437257)) (node (lf 8302034753247350751392) (lf 8560036924712169029644) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227973) (lf 8781505954281794551846) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 7969849220534656024624) (lf 1204357)) (node (lf 1333122667527847944) (lf 10469507100) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 972891882211819716) (lf 981901273039814740) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 57731139018789) (lf 7453376395475658784780) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187979) (lf 3383707) (lf 8560226107782356140102) (lf 1187979)) (node (lf 4362477585) (lf 8043681230626878980140) (lf 4362477585) (lf 4362477585)) (node (lf 16040714439) (lf 1044912086343319560) (lf 16040714439) (lf 16040714439)) (node (lf 136355080093924) (lf 127555697704980) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5972860937) (lf 981886979388424203) (lf 5972860937) (lf 5972860937)) (node (lf 104466155454634) (lf 119858981978166) (lf 104466155454634) (lf 104466155454634)) (node (lf 5973401685) (lf 1071947978161569800) (lf 5973401685) (lf 5973401685)) (node (lf 16712130791) (lf 7674728322658879438870) (lf 16712130791) (lf 16712130791))) (node (node (lf 4362346525) (lf 704523) (lf 4362346525) (lf 4362346525)) (node (lf 125907840344261) (lf 125351037157440) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832738461) (lf 972854491231715340) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 7969876233336327274528) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 936853188446388286) (lf 1409392645)) (node (lf 26941055131685) (lf 112160655638556) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 126458065109076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1062977070777794724) (lf 882787994900283412) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1140957193) (lf 981870486713761803) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 1116987273641639980) (lf 12550856883) (lf 12550856883)) (node (lf 123709085524113) (lf 720658405899026440) (lf 123709085524113) (lf 123709085524113)) (node (lf 129757540335786) (lf 999917870841004052) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 120409073901723) (lf 119852807749643) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592287) (lf 1116994970222854202) (lf 4362592287) (lf 4362592287)) (node (lf 123709622493385) (lf 114361557975048) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153058410315186360) (lf 6125039693076896153626) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2886000675) (lf 15301959780) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 8265060189303468556360) (lf 56630687899719) (lf 56630687899719)) (node (lf 123160269275294) (lf 6051225687487578062860) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522857) (lf 7969759141945038684196) (lf 3522857) (lf 3522857)))) (node (node (node (lf 73733) (lf 3408231) (lf 1044949475108126800) (lf 73733)) (node (lf 130304007577741) (lf 8412724189696705167388) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 9150593986731289870426) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407277777095) (lf 738678302235164692) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 936845490254913676) (lf 1008900883591462956) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11437512784544503578646) (lf 8043618185729653817398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 891797393312530440) (lf 14698569875) (lf 14698569875)) (node (lf 16040911055) (lf 6272631657866327261206) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521223397517) (lf 13422911560) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187618913386528) (lf 12482953274) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765561280206010400794) (lf 999906875724562440) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210014640521278) (lf 936849887898239002) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 125905692565667) (lf 8412490002516081475612) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 119860189937736) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025179297) (lf 7010483400919983849484) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506491) (lf 828759099599880230) (lf 3506491) (lf 3506491)))) (node (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 8191291221909447508030) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 837764092986343468) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 999887086058979360) (lf 6376005711) (lf 6376005711)) (node (lf 9076870067985174806694) (lf 101166210138132) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5838725143) (lf 981884780365135883) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 7527172402059630149686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118761551708356) (lf 765702099425329160) (lf 118761551708356) (lf 118761551708356)) (node (lf 1728691) (lf 7674638250666331865110) (lf 1728691) (lf 1728691))) (node (node (lf 6375596059) (lf 1008922873824018516) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 13422362688) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869853) (lf 1044957166320730120) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 8560036935707285307424) (lf 3162383) (lf 3162383))) (node (node (lf 1035923583015338118) (lf 7822257242551085383708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 1035940071327055948) (lf 57730333810761) (lf 57730333810761)) (node (lf 9445746396616225063072) (lf 7453250294686092181516) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227975) (lf 7969885243834116915238) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 7969876242132420296752) (lf 1204359)) (node (lf 10994466657705893576714) (lf 900805693153017884) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044953874766045380) (lf 14227783764) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 107598678076771388835266596) (lf 8191264172823892541452) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695889) (lf 3539327) (lf 8781695123058330501190) (lf 1695889)) (node (lf 97318457409680) (lf 8043699245025388494892) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750395977) (lf 90162369560584) (lf 53331750395977) (lf 53331750395977)) (node (lf 136355080077512) (lf 1044939574134423572) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1261056276323024904) (lf 1035930178205564986) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 855786745484361882) (lf 125356540198966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973401673) (lf 1044928579017981960) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 8191246163922941165590) (lf 2039929) (lf 2039929))) (node (node (lf 6510092321) (lf 1026940568519524363) (lf 6510092321) (lf 6510092321)) (node (lf 125907571875973) (lf 1026940568519524416) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510338139) (lf 5682272791614206427148) (lf 6510338139) (lf 6510338139)) (node (lf 3440925) (lf 7969885240535582031904) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 891820490707484740) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 8265096193911231774748) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710789) (lf 14630469718) (lf 59928551710789) (lf 59928551710789)) (node (lf 57731273252903) (lf 972859988789870612) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 10469212171) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 8412724198492798189612) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 101165136265224) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7315693613) (lf 6125012669280108625942) (lf 7315693613) (lf 7315693613))) (node (node (lf 8043618172539944263818) (lf 125353654517824) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 8043699252721969889338) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117015867454554312) (lf 130854232637448) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 958573) (lf 7231844337501482516506) (lf 958573) (lf 958573))) (node (node (lf 11476967587) (lf 15436177510) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8043735289215570313288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690018385) (lf 7010456379322219577356) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 7969786163542802956324) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106507) (lf 3162479) (lf 1044957171689521246) (lf 106507)) (node (lf 1062946280693907596) (lf 8486529180390187106332) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323533) (lf 8486529217773582450784) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608413863) (lf 101165807435796) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3422740499) (lf 11543085063) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 102266795671606) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076869) (lf 747685501624123400) (lf 51133264076869) (lf 51133264076869)) (node (lf 974947) (lf 6494001593950499291158) (lf 974947) (lf 974947))) (node (node (lf 87971467575436) (lf 112155958018059) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033746499) (lf 119859250413626) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066907) (lf 972886377069330440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 7969903251635556663322) (lf 3195139) (lf 3195139))) (node (node (lf 125905692565637) (lf 6863008536317934354460) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 8486529204579442917448) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890961617) (lf 7674566187574735667212) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375425) (lf 8191147093527231856678) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95118293049477) (lf 3506553) (lf 8781623061066245931070) (lf 95118293049477)) (node (lf 12819243183) (lf 102266124582956) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 693631310173929480) (lf 7449731147) (lf 7449731147)) (node (lf 7047274597) (lf 972868784883023892) (lf 7047274597) (lf 7047274597))) (node (node (lf 86871553228934) (lf 12214255623) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653868811560468630) (lf 8043699250522946633782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 936838887815544840) (lf 52232775720983) (lf 52232775720983)) (node (lf 958549) (lf 855785094336987158) (lf 958549) (lf 958549))) (node (node (lf 10805829787) (lf 14227767307) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 1008918473160097856) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241820749) (lf 693631310173995020) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 8191147090228696973344) (lf 3293455) (lf 3293455))) (node (node (lf 3288653861) (lf 8412553052910864777244) (lf 3288653861) (lf 3288653861)) (node (lf 99135754527527676485861384) (lf 8412697194487219961932) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778806307) (lf 8781415867995595816972) (lf 6778806307) (lf 6778806307)) (node (lf 3457353) (lf 8560262118987189125158) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p36599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c73352238d9a1192910c5e70355487e2f0921d8bd21d3a90dc5d703550f4e02a83d2a43306142dc52178d8e097a90ac0d309791f6e41d87da95af2b5c1988aeaa427168455848058fba2012908c06903164812907c1bd03c5483604d809f0b71482e59a833915e51df61988ade812b1df404a5209893216e2903c0d5091202ca902c0d5231b122c0594bf38a0e2fca03bd18d00ed480e4ef833313e1480614082a2a3bb018c3b04777812a1ddc44191dca3ff0124032918b23bd47f63c887f4a3f7014c204865f07a147e61af8426a3ef1bec1a251f581aa47ca400c885100147ce035827b016547c62d084a8a3df027c0d751ed80a609f405951eb87de128a8f2c17500c247928f4c2cf11cd479e04f80b1053d479606e82cf0ec1478e04f82a2a3bf11cc024835f23bd478602491df87c60efa8eec80f09491e063c08094a3b7026c056829ea3b30e4431a51d78eee0252436c88b10da1baa56ac33315a945ee05680a722f5475604d80ad0545474e11a829aa30b004404a91850ebd1eee41d87baa3a302c4260487380a2063c07f47ef90e61fba3fec7dd0ff946368c680948ef31de404a51cfa3760d5a8c3c1bd230d0876183821ca39b15c4266859d0aa546c602991b0a39706248c151c980c608728e3d1ad04261ed443e51c581a246f28d6c6fb2359470e193829506ad4706190833106a146fe44c87d391161f4a3b9c7bb10761dca8dec27d0545464e03380cd04a6464a8ddc8790fc51d8e3b18818a373074416351b784fa07d28dac72323671d1c43b888b11111ed643487b48e4b1bec264852d0ae61c923b3c767104146c613e917aa35f130c2e451ad8e061c8a8b0c899105f222c417487990f621e23bfc77f012920ae415884511392076445881c8fa30d448b087d0a3571c342d08756a35306241a551a78cf643828d2c2a906720c2a8d1c1e3058d468624680b2a33f06241a340fd80a2063407e47b9843e02548c287b8a33b06dc32181ea8f5321cc3d4519b831a0b8c081c05102051d8602580950ec203ea8ccc8970fa1465e06985e7035d465644a8756a1cb1bec8b388958e8e439444a5193807e021a8c8c8850f71463e04a8075231b1ddc441876ca3171ff43b1c0950ec61e023bdc77b01291fde43987f6a3130d7c28383c28f8b01b43c1c48701651d863c188730ef50a6604a877f05321d843e251878512014c17081f48f2b218c3ca4791910a1e428bbc09b22ed1fce44187f2a30b22143bc518384fe0d1a09fc069027d1eae0c183468f0b1e1443187aa8f5b1d843d640fd85c603f28c0c0cd053d45fe3d680950ec21dfa0a1c06901c6050a8bec053051245ee0de81f4a2f3014c14481bd03ed45de04e8346a2eb1c0c3aa90cd0e4143460348142868b1c0c8684343868a02b41a147cf815e0d1a3b4c7690f9d45ce0e381c90df145c607c81e91dd145be29d916d8d261cd2392c4e510421c943b3c76710fd45ae2be81990b9145a603d846e82a304940a8476b90ea1dac44a91678e061d5a3b2c8790eca1f8c1a85157855e0b128a9c19122ae0d1a2e5c7470b96454c44451658e320c0439c516390861d9c3f38352a2c31dac3ef515f8fbe1dac44a915aa2bb06fc01f81e2a2b71c3c3ab51598fbe1f1e44b87c6a2af02c42db5155903a454e445883ea2a31bec392514f8b121d3a8a6c0f905ad21be43786ea8f3f1e7c40fc87b103d20b641688970f35452e07486f88f1b04843b3878c8faf20d442287d6a293225c41651478eca1f2c16b51458a16450e40d8825912e20928a0c59700f606940b1513f8e2a146c89ec0f90a1944ee1428232a273164c36483a108c944de29c875b0e6944d63628589085e1192899c5c7098721e443d8840897312e404f84c2a26318bc3a684f2a25f1c3c19982d4a25b1bfc28984c709c544ae00b802d075507060e081bf063943de1b690f6a24f449c6b583e11abd44a63ad873ca24f44846b783e51ab944963ad869ea247027c05781a8a2430fdc1ef8d62879701541e5511f8ff244764318784a237194432d86f8a2330ac41615117814a02ac01851158dfa1884889c747109a21ec44651118382070c37c510f80aa123c1e5510d80aa1cd438b83d2a2171ccc2a451098b1e11aa883c1850b61441638b873aa207167c2e541b18b1e11ba0d5c1b1013606aa880c53d0e7943fe366874ea1fb034415150fb89461fcc441880ea1f30a0436d50f780da123c21b50f58bd6178c3a745cf8bb2173c3a750f180da0d9c87845b3891201542008365079916be2d980af0b5d43ce0c285db091616d2878c44b090e10da877c74706a2222444587e0a1db07840ec8030a1d7165c3a750e98aa2439e3a3882d21cb225c44350e3838a08ca870c6fb0e46186c86fc8771097222c42550dd8482436e3a387c110d2223a86cc6cd21af163c3a750d581d6058225bc4af096e02ca869c6fb0e0619cc33b86790d9e434639190cf8eaa433643a90cb912e2252864c6fb0e0e148439250c781d604f2862c6f30dde19cc336828b03e9430e8618c2d0a2a3112861c5190a4a307a860c6fb0e121c9285fd0bf06420ca450150bf942e0c9459a50bd971e0c9c55750bb86520cac54950b9942e0c9c4ed50b789a2134c01850b585520cbc859c321061142c60e2828303f942be2b8859d215b13342a850ab83d2084a390c6fb0e41) (ReplayFast.packedGroup 6 0x1be20dac267036a08dc10f534b830e038c08243b3891e0eca9a4c31322750a96066808a853b0a9404e829ca68f096416353458b2e02140b35343893243e29a0d0cb0ea54cfe0f48fe293ef27dc1948b28a67b17ec30d533b898e1444272485590aa212299ac4c726694ce62e493379086227299ac51123561394999c81f11354cc62c684f2a65f0e5427d530f8d7a4c3a996c4f30de618ba995c28506914ca626784f2a64f14e498b530986424c221d9c36d07990ea61d4801b07654c96067808aa647010422a932186ce0eaa98fc82111194c763ad874ea637167c98cc5710b914c5e2c384cf09e94c5609a923ca627207442586190dca138a988c57f261f0e0c223530d8b4a1562985c4cf09f14c26198830ca60f0774163530585620b1a981c13502c94bf62c487030c0610bc2b292fd0d614c062d085190b914bfe1cd84faa5fb1b3c2cd8752a5f71bcc318862f00860da41d552f985624bde115831ca5eb207c3ea52f38c061ac2978c32d06314bbe2c4842f0ac94bb62c581350acd44c61cd9130a5d7181c01845558b3e1552974c82110fe4542973c83125cb207c27252e38e064542970c285068d4b7e0cf85cca5bb181c3028030a58f15f496352db899e1592960c57325814b668dd8352a5af06940d180b2a5ab1aec3a752d3865a0d4a968c22b0d6546ce8d98720a59f08ac18b52cd84564b2e1588316a593074c12352c780c2017c194819d02a54b168e68831258721e48a852c18992155a8d4c285062646a295fc067019602ca95ec5890ad53d761b2840307953b0e02080889d833b040b992bc9d833b0c760817b1eb93b0e0bc817502fa3b0a95ec17702ea3c3a95dc0c3016e0304701518d830a034c8c6511f8096141c441911f01f51f6e30486b0867709ac1a7877f0fb60cea95cc59102cd406e95c902307e6406a95cc3dd07ce407a95bc18701c604ea2fac6cd08d9157e2af90c68bdf17d43a585eea56b18ac1d683b10822161c27a52b383c60acc16252b186ca496292ec6c324b94abe09d813f01d61592956c5e50e9d4aae0c181aea553063407f522b8c2248aa953c48b0b6d4a962a585b8a54716543a752a184fe0a821b8c37106de1be294fd0f503554a7613f9292a5370dac1d5529989120f3294bc4c90aa14a5615782c2a52703541515291892a0f4a947c40507994a3623b8844a517033415152898bb606ba943c6c50d6d4a168ac8350a507180c31752818ae221aa93fc281053d49f605681a6a4f709fc87e52798b261d3a93bc30702ea049a93ac34724e70d24938c2b7063949be0e88260a4db09fc151526b84fe064490252698db6499e30486b6a4cb1b1c130526386d60eba930c4992481497e24a83d0a4bb180c35b525b8c1219ca92cc4950795495e2c984f4a4ab12241e5525385821be2928c62b249f1ccc34f524d84b21d3a925c3650755492601783aca48f1ccc2a35245a222078a921c50701f5490614686daa47f0d941e9523d85620c7291dc305068148e631c83d2a46f125c1b283cca46b0d6c1df5233a1ea06ba918c48907a548be363825ca40f1fa43a351ff8116165c0b051f9851a0d1a8f5c6c50e9d4796889861ea3c318ac1d751d7831a040a8cec0cf08ba022a8c4c365075d449e3dd821ea243034c0d450bb8e8e1fa41a9436b86d60da437c50b9807e0964231808a912f0a341a44893911a210c2e342fd8e661a7217ac2f50de20bf203bc05f00ed224623d91fe843b018c10e488f818647aa445c06523f1222613a91e4910b013c8ce488388fa462243dc679224d21be02a920690d311d48f0486787f2448230ec6fd0c39187e37e861e824f0184093421f80c6087a094c06102510efe02783be80e7017c039442380ca108a1dec04f07790f0e02783c28783013c1e041eb809a07aa07dc04b01f51096032842480eb017c03a44e78dfe139a275c6ff09d513a637f84e889cb1bfc272422180c60882213c065084d1c8e37d87228e4f1bec39344e38dfe138a432d0bb2171188637e86208c331bf430c461b8dfa186a431c87b10dd216643d8858905321ec41447cb90f61f2a3d9c87b0f651e2e43d878a909b21ec426485f91162222403c88b100d1efe44587be8f3b222c3ce48459106475a3f5c88310bd1fa63f587e88fb31fac3ec47c38fd61f0a3dbc7eb0f6d1e8e3f587a28f1f1fac3c74843908a210a41ac8451069208642288209017211440547a1908a1e8242dc86910b5202643488088fff21a43ff484f90d2213a3afc8970ebd215644b88548fbb1f7443348198fba20623f8c7dd0fe120ee41d88649073218c41c47a590c61e92008c88500211d1e4498746911b22443a3488991121d1a443c8870e8d21c6447874690d722343a346eb90e21baa3afc86b0dd500463af8010a3f712248fd51b780a646da8b7c71722dd44ee035913a886f01b421b408f80ce023a045c067011507d602981f483fb014c0fe41f980a607e20fbc05303ed07ee02981fa846701ac11950e380d6438a1e6c0550799041602881048113019c044408780ce021a046c067011903fe02880fea18f01a4863413d80d204f209dc069027505060348140879f01541e743d180aa0f42887c36d221d42c602990b0a45b1b243a7410180a20402915c60f006148a63ae874e8f8321a43e052278d9a0972912d2250292051c6c952259bba)) (q (ReplayFast.packedGroup 6 0x14c0288d111dd204347b94f3180a601447988cbb022e38ba798c0530222042c650494f929e2624298894c929f146c28f894e9e533cc479490a128be518c0298ffd01520814949902e9e533cc4a2f805128ca3ca4a31805100a63bac054820525263bea4d4c8fb03d226a2a32cf3128be0444a31c05500a235c466585011ac1517e4c4945f126651860538099033e06bc678545f931224cca2f80a7013201440cf81af1da5517e79889331312029c04c81af033e04447d3545d9ffa1404775545b8156029c2db8d3a9e6350ec79854579cbe515c652805128b3041c65f545780a2338c72fce5f021a044c7194e5f9cbe0424764545383d61e1407d48bba1d622eaa1dc0ab014e16da82ac1091e053e1e0868f869e634154a2990550156026439994551e6213046b64f319e620434a1d4f3180aa01447988f1f1da60fa44935445999651146785455814e02640d75445820e32ca74acd3b1e0e042474a5055814e02ac2db905528aa0144a228ccb04123cc2a22c0a7015616dc82a94571aee029c05585b728aa02a404c81af19e20a8ca225457814e026408681af28755156053809900a601446898eeb021a06bc7ba50558e66104c82a5453a85a4152a28c33322b6513e1a8944d8fd2227aa25c58b026a0582474c8fb033e23a2a17d42f227d249e4a7819f124d51264c4819f1265511e02a805307d208247fa5001840a4002a22c051040e510e65e81071945510666f820719c150fe0548099054550f610482111ed950ee0298f7519e208247d5543984960a6aa1bc58b0e9d25de7458ca3041239d2497c977033e24ba7dcc20504023ee2a1ac05300a20abc17d543380aa014ca18c6010ce550be412883ca85b02ac04c84c0a857450c89f54298de61bdc0e75427856e0c62a12c18701fd508e2c58166a843006c0118029005e42dc27b48038fde200a1e6c4970799507e30486b8a83b197c9c5541b9f0208147bb51ef815e47ba3cbc6d70ee71824336477188aa08761b38436800745cc0fa4001860e08e400181270002002c3b940038f2e1e543dd8771043a000c0395419810e43ac04554178a9e04a23b9c2670ee503760b980dd01f55056025817b0efd504e1ba86f8a82309bc0f5540f82f203ea3dec21f0f7a1f7436a53c1a7821b52a06c19f28174b643935409903e1f8aa03c05303ee009c059482d905a054a0aac07106560552a00c6bd280148c620d9231083d501626883aca80716442f9540186fe1a1c30c53ff83064d6226ec6e509ba187a99ac57926694ff6217846ca7d318049f453218c6218bc0219320a7f70ad416353f98ae2167c2a853f78d9a021412f53f5871a0e7c018415582aa1e7c27453f38d7e0c9c0e9829504914fc6199936aa4cf01b40359266a7df206c412850ca7db03e46d853eb8b0203c49d653e98d2218ba9f3c1d30c414f96036806b0d6a0294051806d00d649a29f1c06d00d2162c2b44db1a7c636c421d8daca7c710f42208f16933b16842d2899ca7c3028c9efc02703e94f7605280a100da01a437785b70ad94d6e9ad85c8a7b71bdc16253c980da01ac92e80670052005436293c8a7b31bd40f182c2a7af208427153d58afe4eea9e9c59708d525963608964a7a31b6c35c53cf8d9e1d529e6c85f279721dc3934e499cbe39240a48d8aa79311b423584b1075d2376036806b0d7a497446e53a380ce01ac72dc6cb2745392e72d8e4b060e367a9e3c53709e54f1603380690b2a05929e1c51527754f0641d877ea77f395c0a48d82a77b1bec19c83449b3f019c0348d9f1c954eee961886aa7730294050806d00d216dc2b44f398dee0b1a72dc06b1e724ee40a4814b1cb54ee679c806700d6361c0a38dd2a76f21ac9dac87925c54ece033806902c92596036806b0d7e25929d8c4c909c938a603680690b0e38a28a6c71522994eb6263851709c93af62c0871501f2145c078850d22861392714c4cf0ad5367e9d682cf1c523af40a68d9e85af03d416b53af8c9e1be29d6c06700d23cdc722814d1b714eae438884f0c313ce6033806b00d236ec79c814d1c8d4ea619c833111d94e9e12f93a58146025c15153a383ba09829d0d2690d69225644a875492cb49744b2539f8dea0b1a725c06700d2375e6eb8e4aa72b1c249cf4dd7a72a39840a58dd6a28f1f4c3e44f3da28e226a725ce4b1e794e7e16b9151273b1da4440539b898211aa9ccc59f0aa54e5e01280a10209371e0a681471b8d218e431889aa5cb4b94435531fa63e138a8d9c6fb2365392e725814d1b7d4e560a381491b1937860a58de0a7270a0c0e281f6a72309f49c541cb8396073437c538f905e20fc2e4538d80c6099c3bf538b837a07da9c4c5d70b6d4a3e1b2928ea70f034414d53858c860f029c1c189062604ea9c0c70b0ea94dfe068937d830602ca9bdc58f08a61d3a9bcc0d1030a02ca9bbc49707a14dd624484bca6e709ec1259371837e08ca9b7c68717c94db6340867b17c14dae1938352a6d3010c9315367887a10ec6c753659b2e04446be5363a2c2154a9b0c6b90d8a10da8e4c2051b093c8e1028ee88dc7034c0658d9485b33c84791863d1dc90b4e16986e305b11dce11c80730ee647229afc17301ba049a9aec27f06914d6e421888ca6b301ac14280b2a6af1b14359535581b603746bf535381d243429a8c04300614d3e305934d8e36) (q (ReplayFast.packedGroup 6 0x1447818e3c8ec70d141ea876307aa50b44b4943f1d0925a602982051cf91d8e0558099098232ba1a2c0df037212044c48ee507aa0f8c1f08cb51cf60e841a285bb22150d1675583a1068a014464c817b08720f5402384a7017a031c63e8c9d08c2442c2f48968894f1d8c2534eab80be019463e8455195939ee0dc83e313120f8465a8ee50e6614120dcc9891dca01547ab8eab00aa32ac1fd8eb10e66014c73d83d503721a7a956c7670e4d3d5e77283d528e2177c7814e8f8e9e1cc42a449899d1e0f544c48ee5015602642608f039fea4ab2748c5e728593a3e02a8ca51d1e0f8c748498980aa3294747874d07aa008c0098ee509e20eac3a585891312114422c80df00a20f8c781904f1eae141c2a78982a07f524469a83f3207d52461f383d91a653fde38391509dcb50fc06f805129223b941f38ff72926081477c549381be52247724ff780a60144a448ee89dcb037c02a805300a252647fb94931dc95266a1f949100aa0144a4c82051de9526606f943f00aa5264a499022a9330814a48c0df00aa0144a488d5f29123322a4bcd2b040e35caa48d49101bd52561f283f11a9d524602a805129223314a49c4ff1329524627e8994a91f522464c494f87aa253aa46c3e320a5522e1fc9048a90b0154a41887b290a0f7c6b754898a0e265284dd09b210e0ff4844509b87e60fd484d548787ba0fa41f3908ea9070f9ca41548580aa21ec6b9548387c60fa48514ff5815602647fa5467852208147d8542783fe34a29d8c76b23594d062c783aaa45b358c1ec8d589feb116c25e4e739ace11046484ca3826a509a64dc573276131b60118013075e1b241d549b9897a1d7e364869e8e2b008c00983af245a0eaa322c3d50a8d1906390934110e914161ea869e86c701540298ff728ce3fd2168c2d107f20fec84d42d1a1260ff484b40df81be015402d8caa837318ac1008e7281bf016c65983d501be139c4a785471961037e0298ca100a2326465280ab008e520c64e816d021e32c42e98caf1d421c5423a83e107ae031c39980df076e141428482d1068a06e402f806500c231f46568c9b0ac21dc21a2c053194202a404c82690546328a0dcc16d0efe1eb40dc42d1996232943998053194231b40d981bb01c2327c42488750c56187439089b8837303e40f540e1837606e43af40df80a632840288c9918da011c4508999059a0b4413a82cf0ef61d843fb800d01be03841e186450c825212168cc6d06890b3632182770ef61fdc1e1800d06c60d843b082d1059a5216390875f10e9520e2eb85db19620f7c65754818ece1c82a38c3d5285951ae1ed8d52a8c3180431854498d3e1a743008634a87720043d346758bf61862338c6750dda19c29f7c3e7209947861ee90429bb7008c00991e09b87370c7a0814b1bb5370e0a681471b85127624e83f907aa139c05580a70a8e16dca3549698e9e1b244b44f298c4e1d3a767c05500a23b3c0848e6492fb1b3c451c7030ea516d621786b0893b14c424e44cb8ac216d224ec055093a357c1ea943a89431b34042846e893b127425084e707be0f841f183d713821c9c43b887510fe207486588431e5225f42bc912d09d6138c2e486e10996041c451805300a2011c65d87570ea605bc13a864323160f0a794cf2909ce0f7c24f896907ae0f8c1ea943b27de3552a1dc4e70a8d4fbe1d0869e9e530f841f180a7013251fc65a8107035e51f2769c33122cd31fe276853e9353165427c4989814e007c875813c929b161c3a748fb91f6327463e8149193523ee47d8c810296333a47dc14d028e31fa478c0a7013223c2273c0a7013226a4273873311e306bca2b48efa8e634d2474c0551a6a0f8469e471580aa32d41f08caa89cf26a4a38871511d203e4273853b11dd139e38a88e901f250ec084810d1352143c794849b00aa150420c837911f6139ca1a88f089cf131c273892f903a20fc49348fba86a23ea493c5790b9123a6a1d871502120434a3889a90a1e3ca424d8055129a262429d841912de0de42bc85c922aa13aa38ad43b28e2029c04c81af1352143c794849b00aa23a47698927022614ec20c892f06f2512438a84c727de139a769c0ab014e014476948e9814e02640d780ab00a223a4769c5b71da550eea1d8051014e02ac2db8ccaa877520407c8933131250eca305481814e02640d780ab11d216dc67848e9a86a23a2a38c0a71e5202ac2db9470a8ff01540288ccd07c23312a3ec05519e60f84674547b80aa1a141db8d62a7cf1afc9f3547987de3c4a477d43511dd3a8602a947907c60fbc750547980aa51de65583d71951515e0289456a8eb03e465f547387c60fbc81f547180aa51bc84e83fb1ac151be1f183e11aed51b6365874e935350ec0538099035e51b44d480511e5a04347d3546d935250ec6b8546b80aa35c41f19098a8b7131c27149a9a8d626a410281190222516aa1ac719060250d2a2dc0a7013206bc054805105463b1a4d4d46b1e52126c053809900aa0144a2d8301035e51b46628cb707be171449389a90d261072a36c0a7013206bc085810f193951ae053809900a601440d7946b1976043c66f546b80a6014408881191d8951a648081e913753ec602a80531a1a3ec41058fdaa8cf015402983df07f23432a32c1ff040234aa794d43b1e51518e19682fea8bf32f40858ca29ee7) (ReplayFast.packedGroup 6 0x114e00983d500460eb4037947d0c5650fc66e826319c208f446b849f11950b36011801308a602f636183ac808f036c01d837d035202f402f83e108ea0f8c28780ab00a6011c01185bb0a72376ca3e8d1518de175ca37817b0a0e26641668d7b1d1e10dc2a586ad0b52347c41c826f0129376e1be80db007606a427883d51bb617a4747876d80461db26edc37d01b600ec0d4802309e20f8c1ea80131bb60eb4313874f0baa52246784ddb83520f541d0912526f506a603783e307aa014c0118013075631b40d484511cfa3a846ed8e8f19be3aae66e943f03fe3382750c3d507c631b4011806f0352004c1d584511cfa51f4747c5e926f539f61ea8e8e83530f54636802300260eac24d80a7013239f488485970a9206a4399947c9cfb008c00983ab18da11aa3b2c7650e4d37262e989638a9616c224ec0db1b92258c4ae85070939372624f89aa9a7f20742714cff89b21be24b7c14d028e37221bec0b902120df2474ccff21fa509a1bec0b90216036c05c80a70132041c67788e91aaa0f5c6b581af034e17ac2f185db09f635c4283896f06fa0e044ae898f19171b2487548e98172041c67780a7013223a40d749338dde1bdc17f48e987aa1c5406d80b9020e33bc7508d6b08ea52140298d110152029c04c80470046004c0d3814511d243f43138d2b075a09a4064843908c6265464980f700be00dc8c748e981b61d3c2ee94891ae100ee05c803b11d204240858d3891d300ec06d8051197e0f9c782403b8172515c06d83d500a200ec65f83e31d22415201dc0b928ae036c0538099021223a401d85071a7623c62eb81ae91d3515c06d83d51a660f5c7488d368edb004c79483ac807702e408483d528ae3a4469b82c90172042469f8c8b00be00ec0298d070a1e515c0c980db07aa029c04c80470046004c23a83e111d202f43158ddb075a10e447881a70bae14e40a28d3b1266266403a817b0e4e1db444088450fd209a413a83549a7f515c1ea80a7013234fa01dc0b90212515c1ea80a7013200dc01e803b191634cc67d8d3f9a7e42e43a785e9035d34fe011801308c239f21b1c44b097906e62f285df0e9d036e06d80b900a201540dc81091e0106e60dc80db07aa01547558ee51a7e0d8c81183f91d4240821b1cd3f1dca06e406d83d51d4208141b14ea19fea3a8269fc3d51dca036c0dc8eab1d223c0c9288d3e9e073aac02a80531e063fe410290269e070feca234ee58372036c05c8ee50212015402894791e393b961ea80ab01323b9436284bc9dcb0f547504ecf9d9e0fbc1fa90969d9f42141fd90889d5702a487e4ea18156026487a84c09d0b487ca2a41b981b606e47674d1b8b76346a73ec4f1075534fea3380551f6208047de41b981b6044c05c40db80aa02e40288cc50372036c69f4d1b8b861272450c24f010d1e5603181b70021036ea2a805500a2331406d87951abe02a42f385d71aba35844508d1b00aa0144662817b08ee014c68680a9014e09a4064876105960b3c1a48d429a3743f4693479580aa01440858cc4837302e402a8051198a06e40858d5e8e2b008c009858d268106e602a8d1b1aba06e405c8051198a036c69a83d50046004c07c810701ee33a42f085e90bae358438a874f0f2a1b3436583ad0d3e32a23cac47700a6015468680a901323a843ca82691d091e56755805300aa34340548047004202543bd87950f5239f468e8233060a1aa43528d5b1aca505c3a88cd70626350a755c05500c6019468e86a91ab53a86054809900aa0324742c29b1a4d39f60db826f07aa07ac31c869d28f51c562f485e107aa1ccc29c87151951346e0dc805500a2331405c8d1b1a7f041c6744d1b80aa014466285db0bce358427f8d5e931318bc37984f8837302e402a8051198a029c04c8107035e33a205cc3d50156026405c84c100b606e44c44cd380aa32ae6738ced07ae33a2654c05512d2353c6ae83ed1ac525a64dc8d5907ae35ba06fcc9107ae323205cc05b03723b9406f8055017225a46558ca91312179c1ed8cf30e66179473e83d507ff1d3c2cd83fe92d302e402d81b91dca015469a8d3319c60f5c2f38d36817325a402d81b91dca037c1ea805502e23a8469a8d3309020f5c1ad8d370bbe34fc05c8e85191502e63ba80ab0132011c00f805f017200e43c0827504de12f46988d1b087201d40a281492706334a69fc0551a6a014465f8507090202ac05487fd078618e432186db1a7d3a8602d80551d4232aa742c5e51d0a1d3a750cee50372016c06f94890ec53a16055809908be12f273ec5df131139be0288cc31c7b0f5c66349b987c251aa4c4cea1195d0ffe3a4874d07fe17ca3b1c3d500a2330c1eb83db198e1d8c666496980b606e477283d500aa014c6868d071a160f5c1ed8d0f1a2a1d8e2ef85e50e661d3c1ffc0ab013226e21a2c6010c5d06e61ea834501be06e4055809900a20ffc1f184bd291238f21ffc1b901be0144a47434581be06e41ea8ee5068a1d8c2c7896907fe26241f48f031d69262621c848100a6011c6578ca1196a112c31f8cad11060d7c3fa87ff9002108a1ffc0df03723b944c483450ec625a428383790a1e19e43998e6f07fe1ffc43e8727133139be7728e6f131139ee6c28e71840a3622737c733287e0f5434f862b1ce2014c102820b1cdd39c60298e75040239c24b4c58f07aa)))) (q (q (ReplayFast.packedGroup 6 0x4e261cb93e8a70b034c26053838d1e18049bf43458d1e0d129bfc7170cd9219e2cf85a1182d0b461688866a6f7167c9d8537581921dda9b7c0f10e494db605681ae8987130c39353618ed645429a0c33116ad4cee2d085c8a61b46ac99b8926a5fb19dc337869307954bce258853d0bd94ad6349866ea48f0e5c31a521d808611ba8e3c39908dd463e96c90c0a2730e940ef8634a23f21e48d6510b82fe02ca881c85f220321dc8d650e384f60a8a866c8770e4142e60f491c6a13706745d85089867246948df875482ab16040aa400184d6000282ac5332819409e02192b4a0431b1497e4ff9a87a506a7fac17b223d2246061889091d3126c4744151864a05422efc6c70bbd1e56026879493730fa44dc4fbda90e426a7d8c177282d3d5e2c493fc9e8b120c9c24f298cf64dba793c0d526e93c0e13f937e9d7b131c75e4f01830a4e2277bc4cd261915562b885549dcf11ec445488584e62212441c04f11053b962b891029bc316349e34d038b163782617c5871a05071e0e38c2e9197010c46544cb8316132a76dc5e928a912862cb84a09d9b163c9e44eab830203fa750c0e328493a46199915a9d1f15e499d4e858eb6440273ec6c325e51526329854891bb1b0446e455f8316157a737c28321c5378609a85689bb704d46b4c5670dee0c726b3c4991aaf0a1c0594d1f892a3d7268dc7672191340e09a876299b706f40fa4cd58a721ce2669c70d0ea5331e29b84cf266132a63df824498df19fc0e986bf267931b613e81fa8f6319fc0e986bf042a4cf442587b0985f0b740fc4be3837a07e25efc6030d8618c24fbd3610d65264e1588318931f033c0464983836e50424bdc9f706420c94505496f8ae616042bf8a2e92d325bc6f08f4492bb163427a494f8e360f3a474c3e31d9d21ee38d86010cd90b46168887a90cf0b446b788671ae50b46a4182d091af2f8c9b68bde9197092c31588bb837e078a3b1c4cf0acd05462bb81508ebf183401846418e06190238ac36524a90d2e18e834a8c8b03ac2b190d08997124426540fd81c603f21bac6c50c1e10b435842f380da014417982ed22e61be41ba80308bbf08ac12e45498dda1bcc8b9837d84fa07da166c041010d036e28b851b0a4230ba05cc6bd0c3102ae2fd883f107a212c86586190c761d4a023c6bd21c100ee055809900a20f5406d804700760b341f383e31e4e130401d804701b602e402882cd07ce0df424ec1131da10df61ea82cd07ce01441f18f2707ba3c647fa90f4859b01441ea8cc907be0f646638cc31fea253c38a85cf199613f4166931d13310b360288535199100ee02880470076036c1be849d059a515465b42cd87aa02ac04c84c107aa0fa41f1805100a60b347738f2b24a250fc76d81ff1ded12761be8051008e036c1ea8053093a0f8ca168ee7287e081477b45058b2e059a24ec04700a20df4a388cc71a3626aa1bec04701b602e41ea837d093a0f742ef85e50bce01443a78ff502263b3224ec37d008e00ec06d81b907aa3fd43b1437d80a2011c01d80db07aa0b341be8cc728fe1ccc24e80db0076011c166837d00a2331ca3f873307aa1c543a791250606118e31583ff855e0b1a1bec04701b601441f1837d287e3bda1bec04700a2036c1f18053040a3b9a166c0511cde0f741f18f1681bf164c27c40478172042406d804706fa02e401d810708c60b341ea85450b1a13e426783ff19a6175c2a483d71aae141c282898307ae02ac04c80230026257421b8d51087a153c06f8cd502ae02222a4c5d70156029c011801f1ada354c28389830a0a257421b8d670a9e110466d80df02ae04f2282cca907aa1d7c90e43ff859a0f5424d85e70bca174c6788ce707b60ffc28244638c8a0b361ea873312d2126c748850507b6339a023c2cd06fa02e40238549017204241ea803b08c60df49288e91008e02a402988e91a1d1db62b984c909c515261ea80ab013204246768ff503721302231c04706fa00ec06d80b9059a04241ea854908c622ec3b68ff519da151c2eb94891ad922ee0558099117651542608cec8edb04241ea854909e21d3a2a4c02300260ebc1d58c6d0a921db4a19872d0a8915263988549117717942f48cec8edb014c282876d0c7e343c7488cde8edb25ec07888ba88c71cb41ea853909ce141c231898f0d1614166b78e9119e5118e055809900a60e84a1984bb132635bc31f8d0e859b041c05c41a98ea643348a840478172041c06d83e307aa0df401d804728aa491ca3e4047808e036c1f083e307aa0df401d8715035217a41668505192e118c74245058e661d3c24ec6270d3d0b361be85e907aa1c5406d83e107c6008c00983ad093a0b3464b449d8132004c04586cb1d090b361ea876c83530f541f180530046004c66f947d287e33840d483ad0c5607fc66e41a987c6320422a83d528fa1ccc24d869f22721512023c0db07c6126c1ea837d007606a402382cd0a721274a3e850522721a7a282c05319be0f540118013075a18ac755449d89e20f5401180130bd2175c24e83ad1e520f841f18d6928de10f4283895c893b01bc24d86c522110b36a2a82cc88a7345469781ff1a050b361f183d50046004ca3e8733059a0eb43138452859b126c89c8504808f0df406d803b035213c41ea8047059a12741d0874f0e625154282c3e30a0a51f224ec0470939) (ReplayFast.packedGroup 6 0x1b435980850b2e44e49fb842d04c20a040eb82a301320344018813102c556e630186c704561acc35b8493086e0d9c0ee8634a23f447c4514b6fab7214ac5b755b9970e147c5b655b1ab622e42adac52d2b692dbe28b8b6eab6f125420e55b58a422e1aad9cc390a2e313aad8c517173556be38f959eab5b12c4ad5c5350a5a2f1aad4c52d0a422aa278bc44f0e9d2f265e4852b0a2e2f3a5e4cc210a3e2f22789cf1719860f8c78955a7826a15aa626c70b1899569604e809b0691568e1b283ce8cfb19f463555a18aea4d8aa31c70d28c5567e158956aa27b169489e558d89925632acec5730afe2bfaacdc0f91e095666613857517e1565e26484c7172544f6266913caa5754ac44355958e1a20ac3a9559386060b0aac8d44d0ea9563e38b875b0a7a45b2ac6c4c7187d562e1c0868b27cd52b626494acab1312d425680b2ab0f165427a55858a42310aac1c33326c51d7e37984d129c5182e305875eab03534c0185463904a432c26685a50a1a1d5c07a9462aaff04d418c557d8b4a4bc2abdc38f09f155e602183ad2aef00bc0f155758e1a03e4748882b90561432ab9c6e90aa54bc643b8875105e432c9788552aae3031c3bb53618e064d8286fd0df0c354ed68d593b51135545e1939516a58b1464962556f80864912ab6c1d126095536aa68350aad70c0c162536b864e481c9b5556987060e045dd556787060e045db556586660d4241cc4cd0b4a154a2d4c095107216a2ab1c8710f82074c14a9535295d4d8e38684cd0b4a4d8c3ab555b8562556aab0cc550ae630b2a57c327295d557e0918160a6734ce43ab434da3560d342e4555d864e481c9f8555b86020b12aacc1091df1555e1bc861eaaab167c2d08c3ea427167c90954eb8b3e53aaaa9c5790ae2309aaa8c5790ae23092997c53b265d553e0f48648aa9b1f843df8240aa970c9c87744b3895612caaa4c02f09b1551e3c587e2aa8b04d4a80554386e20f4aaa0c28b00052ef6298851b177954fe29585171799433e8679150a58b1c1c962553d852a1d1c87787c32a6b0cb4a9a8240aa77039c080542fa85e171aa9cc0d3035e54de05784beaa6b086c96555338fc2470aa98c1070b915246193819f29221d1a620c5a118814b0e2cf85790e061494961883111364e648b38123065a264aa97c879296554b61809156aa5745242a95529833e4d6aa93c1e1058d54965c983271561548ea8895218082059289fc4cd0b3a44faa8fd3f50c5d54761708316a6570c749958318aa370e7c31955198afe302aa8bc29528a154560de8672a90309ec18b512d8e0e520489655138c0218ca9e1c7072785543e0cf8356a93f527ca875133a2664542a88c16102ca032c04543ab803200bc1d5550faa1e15ec2b88be8aa1f2fac2ba8c22a69b18049a6539989924e62a85d50b1715543614a8350aa1714bc5b655098af215cc5ce5507892216da9cdc06700da025c052939aaa0b53dc18b5503879619c29ddc6fb27755406a78831929ff060c0b0518184f64602a7ec319063601aca7b4ab78a362adaa7dc06900d60c6a83bc5210a6a2f327c6cf8d20ee17147c84f8d8b8216fc7c654f99f1e41d42e1907aa9ef0af415f8030a9eb4544384870715d153ce0d78162a9e305840b280cb035d53be3a48734a9db1a3c39d54eb8b422e4aa74c6ef09da1cd2a27d44f0ea9334e2d28cd2a9cf169445154e583e2538e339866f29c3125c1e553898d924e22a6fd40d0666513a320c5a10a321902a16c4cd2859537642f87e106ad24be288892ea9b716848b554d98b260e8427c4c3b8b3e30eaa6bc57b0ae22ffaa6ac3332355534e38d860d0df153462d2859f188d531637986ef2989533e2c98081299b0e8c23754cb893e171aa64cc070aea3142a63ca0f0ae22842a62c1f10ced530e2d28c42a9831bd418b51afa35e4542a5fc37909f14ede37d93b6a97b089c13054bb856e0cf418b515fa2be0d4aa5cd4b90af615f451954b9980e160c52b54b78b0e133ca5ac04309f152ce2cf883111361554978d16702464bc2a58c33321dd52be14a90eea95b133455453d78d7e217a428d3d710a145a62cb9168a87b50f439054ab8ae615fc5ff531f8d7a0e0c98f54a98a460e0427154a7909a1f8aa52c043075d528e264931ea9430e0c989549f8ae615fc2bc8bfca93b032c0435273827a49cc18d549b83fe3612a4cc5a10ea5191e2bf88708a3b0edc340851d22a221f442d8646a5a7064c96951a78bf61c148d352eb8c6e18c41d292eaa9271c6c17d54918fd2470a986c5a12619523e2b186f8a63f1bfc98f548990461e3c090411b81f2208c3c7811aa90f14a48605485807e023a6edc58b1bb5504e1b99412a907436c123480b80e222344058446947f520ca428a2b0af628faa42c57d0b062faaa41c57f0af21604518547f807e0222a3ec19d217551ee1998352a1bf437c3935479a6264f2aa38c4d70272159a497c5a1125e3a3aa35c5a126b549ce09e9272a8cf0adc19f8316a8ab0c5c0c4813ca88f444c30d543d90ee20bc85754338e2e19daa16c5a50aa1509e38685a5232950960cc8a12a83702bc1a44c3b8b4230eaa0bc593074613e28c7c333231d12ce25980b2a823064c1a951cfa39e4542a06c70f06661d529fec6df0e414f260968162a78f208442850e7a1ce4b020e6c1cd037e18c288fd11f1135)) (q (ReplayFast.packedGroup 6 0x2ca6f7c2051bdd5b36b668119021a3be2b66d6cf19793b76b6681191db95b3e0878d2aad9b34040878cb8a2e707ec0fb82e922e55b2e01483ac845b1b6411686b28397072c11956c98922158410e56c783120c4c9574d5b9ac2153c6ad56c589220872b61c10f19315b062a5813cad7f0d941e556bd8ca61be2b5dc0d509791c562008714ad73026c05784bcad6f039c08247f1802e1fc205ec02d002e1b1405e56b585520c2ab3fc18f0205510eb3f9442ad67018c0308dba8fe300b41d647758fe21dd2b58c6c72ba1296652c819f142953e63ad85f69f1b3e34a7c49e993d207a452c56af8c021a3c31856ad838a0a0c0fa56abad0a07ec07380ad02095aa6a7896a783020582b52c48f06da0f4ab51c5a12d43067c0cc8a0cad3f0a048f190f8acf71b0cb3d52bd885e4af2b4ec28b03f54c662ce93188ecf1d9c7fb569b88e612929dac519276913ae2c080f109d5218e4318756a9135224275547b865251eab4cc4350ac95a5e0ee8990ad2b0c9442f56938df60c942c19102a79b1bec2c1832927995a460218e3ead1f1d6c29e8734acc31454b3092e2abbf56e4aef568d80a253f407180309e7b1c3c79e915a8f0705fc03480d30f055a2e0bf813aad131b3414e568781921292b42d17303f15a0e32f928ead0311ec1af83bca48705ec921567f82260434718567d9efe3df42838ec6acf7180c35947638b0e1d8a76ec10d1db959e630492d0acef1c3479e91aaaceb1eb40f54f87a89a5822783c57b10bd34ee7838f871a7555162c59544ace71084358567185520b52b37c4c70a1559b636781a8acd70f7484648f58b4223d2889d113017146be2bc8525235d59a60849667820e33ca762c05300a232ec76281131c5d5996154832f05a9598e15b92ceacc321dcb2fc81d28b55306968822b29814b4636392d0acbb0e6c9f4565b8cd257ba979c58f25e558962c59624ab9b0214ae655a78b16569a89cc6cd22713d5e3628f569e4f102479355bd8b1656f2994c587265111a615e831681571c2c055433b82de0cea233c4690e9a119a9ebc6fd27ad596637e885eacaf15d44355655832e0542b29c2b5058959460e88620a5b34b6439141518aee132407884e50f3e0542b27c28126f13c160ce857d0b913a4e7498d3902123c123b5c76b0e4d59362cf915aac9701040af500380d2019c801564980ce01b4236564780d201b42b556039f7a3554b018d72ab8f01a403380970142571ab22c6ef0de203b2b21c605072618ba000c0bb0001528e2b994a2ac831bd437682f8989b1c0c62646678cce1be2b1fc59b0be158f638d8672ac0353dcb0055f1874e57c2b1dd2e1030606240b156018b2a58040185639813a4db262bc17f21a13106a688c4118ad58de0c1815eac6b3f8c1008d30ac6700c409894fc9f9b3f346b982011ffd58c62cf92f0abff0784aff562f9326060c995562d855e4d3a5f5c53317d5516617586f8956f2adc5614e5f9cbe338ca2c8ca4861b086c091830cac570e4c26884f8ac1b086cb0654f380d201ac18e5003812e0284a794e3f80da38fa7dbc1910631381609881649bcb37948018e0504763efa6f2cde5046e08f46fd4de59bca08e47db4a6986660cc453445cd8af21732b14c09701460a6ab13c0d1035d58960998164ac47443c33855bd826656f2b10c27b05021acab0fc27b04655876021862eac3745dc950561985620b12b0bc05b1aa958560c490d09c7f0d9c018449d893a39ac658810d1c7d1276b09849d1991584e083810919dd58461b98436ab77180cadd55fd864e57f2b07c6cf23ed5436193950cac1b1b3c359454d8fa621b42a6830a989b1c34626412b825605840c080ecac171bec9e6560986420cc41a9560786424692b02c42b08c9580e1ed8d5ea0b340e482c875120b904be0978566ac0304c4a8055d9abb23a6aaffd5f3058957a638d95d70df12b8657095e8959f0cc45674b6396c616845ac55b58d8209227dcc19f23853ebeada8cfb1f723eba83bc53320ed57f614a823eabf70becafcc0e70df1429684e946f214957de1f083fb1a6957d69cf8630abe70acc15a8030abe30e4caf155d7857257c28cec041233956d6ada95d6ab7756ec35955f1857600c27efd0191a9608147f64d13abe23f7c1088d12abe3081c1048d2ca00335dc8009032abdf0a2c0fb55ed8a5a14cc5e050cf8e06433a0d4c7030351308e2bd8c22abd742643218ffcabd32cdc19c8af49847127c2e6486790ce308aaf3c32128a1579619883210eae46fc18655e3a7f60b1c1598030ab6b082c0ff8d06ab6356d4ad855e19a7a577e80982051fc957762ca90b709e9447e2cd911eabb70b2416382af0605542e04293d297231bdc17b4ad586622b525bcd50b16f22e442918baaaa17542c294852516e55766aec8f0ca1670cc48594c239832169461155d98212351a5dec5271779575e7eb8fb91a4105760ae874eabab2ca419c8ae695c30ccc1988ae0aba71f2c44d55d18b224c72ae7c1850b6d56e6adc8fd704123482ae6c5970be9572e5f2868317cd57262c58564ab8f06bc0af55c58552570e0f4912eab771b1c0ee95baab8315d4a1355bf80f2058aadec4d70acd56ee130825d00f24802adcc2070422341a9eac6fb0a2a4f526b4c6030d8e08ac35995b9026a162c6b4831b051a064493a55b9ab72180c363822b0d6e) (q (ReplayFast.packedGroup 6 0x2872567c333159d3416229820d041e080c6824cf5840e33d2123c6c1048d27ce194832113e5053e0a793f293970c9c19489ca9caf4ccc3b64e5587c60f5c6ac4e4b8d5a11aa721d3210751373e00c802f075d367e6b683e921292fbe2c0858317dd26de200862e934b4cdc772499d8f8209124c6c70727a9261e263851509c90076b83801c922b1b2448a4973899203c4272496992d2395248ac59307425922487c58d0a6e4bfa476c53712b9239e3a388b98fd2582200ec9b70d1200744e240b780ce01ac90b401d816e0294014801d07a522d63a59002803b029401480b7003a0f2a0a8c209042239d200ec0b70e2e373c05280a3004e19e467b89a5080e3d7400e874b0e6e0c040fa834b014602841a08067012e06bc03481511bae22d447688e6916b01b403384670142009407f8d9f1c96489448a93ed121d054605180a10682009407f8097035e22bc45a88ab1172229c0cf832f01f23b2a00ecdcf19ee01b405280a1012e1c5c051801d005201ac33c81510e6e1d249349157058a1bd49ef92fc82a34e940518027060207d44d280a1012e06bc03381670a76143c052806d00d216dc2b48d13133a261c48a88b5131a5a840a88972934b19e44d28717014a028c036806b0e6a1d249344dcf816e029401489c50796563c1e949818afe15d44c04db98b0a1d3a68cc6c724cd23f636690ea91db23f419c88ec934b01b4035941e92831bc437a866c927301c4224491f9f06043477f491982123a3247ec33123d123e67ad863f1e910c7e33c83e91d9d02de18f8679138a02dc47c87190146025c033806b06020a8c68c873691f302dc38c80a50146025c036801500d6009c33c829b055e0c041618737247a078c3a481f724d221ea2b6d3bf1c8511f66e78f350296395a1a5c06700d2057c0508097035e16449d940b799ee028c0508211003a029404b93df0cf202dc2cd834b134a11f492d88fd1282579c48f447d8cf21a141a589a5014a02842db968f12ad02de00e806d004e01a433c80b70ada1bcc8628d5a816f007405080a5012e028c9ef82091e9e0d24036806b00d202dc7a38fd31f9e153c48c8939065e23e205bc01d0142029404b80a327be08247a7939700d20d24760804900da019c02e8fd51e9a3d2c6dc8ebf1e9211f41f480b70a0e09c48c596809fab028c05083490422082400e80a5012e4f7c8fe82a31fb13d3e05180a1069201ac0348fd51fd647f47a7523d8cf2577a7d6c2090422083c7d6493f8146028449f4d658c7e3592727c06b00d249c26e8c14b1ba1370e6e18e4e924b249491e8c83046e322291ec239047633e218fd707063d269603680690dde26949ee4d1d8b6e26962c2856a930326944c0493f99ee0d1a18fcd1d063e26fa48ecd09040633f218fccf71a3a0c7c31f867f01460284013891d068e24fc19881f71a1147f6183890b23d30ccc4734d5b814a028c036806b27a134764e286791a3a1c5c9f0925a9a3b1c5c05280a3012e01b4033801500d6009c33c83010e6e1d2493482a326fe097c9ec4d198e92097a67bc06b00d248f266bc88323fa3ec2492cc8719ee08f468c431f8cf25c4c8f48d35063e1d34933431f9ab60c7cb23834b814a02842dc431f8146028403580690dde1bcc37b8673069601a466b806b1a3a350c18f892486970b841a54d5b80d2335c0368d5a924b0c1c49251e98cf21c5c8f487370e92499a8f4c3010e2e028c013867903ea19cc37a80a3004e07d4686806919ae01ac68e80a1004a0c740828341198a350c18391e8ae2726fc33f89b6934b38a44d24d5b8ad2356c4d252eb8d924baab88c6f10585555e26286e52aae26a2b87c6c90c5d5c36b868b5b0afa27eab86c5770ae227f2a63d4c70afa15dc5ce570bae12089ca825605899e0e3c99885e52c095c26018813929f90afe301802d04560afc968925d063a124c09c8436ae0f01ac036925c8bbf08ac2ef82612e0b0334044559186625644b045703865615f442f570189264902b7fc59b25dd5bf62b0910690bb192c169876910b91fb63f987ecadf7106c20e96f708ba3b0ab7cc70925b130ae2998c2aadef033c20e56f58e360bfab79c6c70c121acab78c22b0462078aaa7c7132a9d5bbe19090eeaddb10843ed42f785ee0bec0c695fb01fd433698990cca493006492456eb864e0d42b74c2b305855b9e36581dd28c15b963658630adc70fbc80f564f8932593a681c42f1a0559c619c8709273b1a0c7da939d23593f8635e868728f13ede0c58fb69f6b07a4b38445388a63ed410282011f853ed67da820b1fc1170e1d88537075906862e181a0adc3167c451482b8e1a20ac3ab56df8b0a164409e56dd86ba108c4018386a91f00fc99250338d2e5b448195145a8b6131c8a2430986720aa41844f3ba91e0c726ead6dd1e76375231bc6c90c6d5b760a68dd4adb705340a38db897231bbc5c84b3396660ce457856d982de031c3c056d789120f423e8d0b5065e1f42b6ac59309f54fc6a06944d27e14d062f680d30be13cfe37f858110bd37669a08b989b8337040a581471bb137066e0814d1e7d393e7278d909c8b39146c24e6ba4b61b6a72acd971caa05247354e599c9a05247314e4f9cca05247274e459c8a052472c4dd59baa051c6de4f3b82963ceab68d6d12da71a0c3448c66ada331a433f8c6aad9f1a2c63453dfa7be) (ReplayFast.packedGroup 6 0x5a406888f1082d09c66c88d8f09360a0420c82710f2b43f46c0427198fa09c40868d7d00a221ccb3f8017005a039c32795e884e300d41ad8475009e030c35692611b0e3634031816f04e21de40868d7d1ff221cc6c280d90f2948ce15d80e728b14716061849b1b263acc23984a2a37b0a348d0c16906913f5614091a0818304646c080c11b0a381c7e7cf5b1b1103061ad848307b218e41df87f7009e143c7e78d890182082c6c19365230e0b9c6c696ad1dca462c6c34fcf823247146c04e0798fa03540b48d8504e708046c1829d04aa48ca006c00d02fa05c46c6927b1b0100361f180c30906013c1398063012a1e0488e87fd1f9e381c3218d8518da0b2c7fc8d7d0a0e00349214e0780c609cc2418fcf009e030c3bf87ad0f021ff41f1816927be35f47fc8d851c0e040a7e7c04f01861dfc3d687810ffa0f8c0b4863910d24f7c0078d7d02060b2c0f58fd4843f09cc10f488991123d168de8d84911318e432193431b39063e3d6898282d331f49328d85031e05a46c893e11b3a195c6c5941f08160bf2061c0c318f9063e1048d9a82d357846ca92651b0a01340b480af015a11d44448d7d031a061c0c781811b1a35fc6cc8d8104ea0184063877b0fee31f41f18f451f9e13f46cb92511b3a47d41df820906b6366c2088d8ea4a34f8463e4fcfa4ca36144448d7d031a363413a8169030e35fc03095e11b2a06046c080c7009a31f41f184750ef61fdca2092510c863f3c6ce5251877e0804104835b1b06362c6cd92511b1d3f3e05780ad23e93d169328d85111235f40c68d8d04ea05a40c38d7f00c257846ca81811b02031c0268c7d07c611d43bd87f7015e02b41e08f450c723f3a444d25b2bc2365423a92651b0a05fc0c2818318fa35fc6cc8d8d0186141c44455e198fa49946c295e11b364f84a0f8d9d1ce2104cb5c80af0136130493f86cd0371578693282091b09577e0868d7c8fa30c843e855b9818231f2a4dcfad1b194d5632f81f6a4cb31f49aa8d7d015a4f846ce8d8b24ca0b9c66d5355815a526c1658c7d27c2043402d8d9d1b0249940bf8185037a4e2c9aa8d992cb618e46c892430a0e12043c487fd0781526e05681f5037a31f49f092651b39514e2418d9ca4cb360c107820b1b3649946c4544198fa507e6cb9365023206046c053e1a7c204346be818d1b1a063c76753ed8b1a13e29f0cd81030636340c28ecea7bf141c1e052658136196493f939324c94f7663e93d9842236229eac2cb03e94f466ca80d5277f082c6c4455d8aba27da9d7c669274b125c1e9426784ce09cc6c48d9d01aa12348f642ef87c6030c23a804f04fa3a846bf80611ff218e432c83bf1b3a1fdc9cb82ef1b1a09e40ba877aa72f07d401581009ff309f49c881fb1ff2360a176c05305da1be41b580e7216e13629c6c47306ba108a9a8c7511b394cde31c800b1b2a0a2c6ce85db816202b43a88d990b6e176c2e98d81021e365a005c2831b0e018c13e8d89051636740258265019211e49e0400782f2012c16780050ef61d843d4800b03d50016002800728a54c86132827d04fe36146c681b7059e03760f5878501b94bfe1078d9aa5cf0394afc527181a2496e6c0810d18f948f66c996a51b21489663e91fd8422366a68ec1910d5a34742dc51f58c721b6a8f4c3e307ce36542e98d96a317018c138877a9e9b11d4239847708f236446c98d991b3a01b4b52964f1e9a3622801c26904de36248fa8d869ff308047eacd8b05ce36127e9c36b26a13f3e36d8d9c9e973a846bf4861813a027c36d47eb820a35f2254c71f2bb506d67ad8d85037a03243f5880f10c21fdc41d8483009e0f8c25481b50c724e4c9c58d8705124e346c681791afa07e42d1c2e71b1506d61f1848310d2477c1e081b51b26168c7a58d988f7b09cc3de4fad85c2362a7adc20518f9205e40b883b0da93d3e07e8d8a9e9b19a432b8d85040e366a7a5c4751e9a21843f587f7101e0efcb43835906b610e47a58d8e9e9b09b423a86d49e973cd46cd96c50ac215746bf902702ea05cc6c18d8d1afa526c1778ee4836b0d7c6c9835b1b1e00241ac8f351b3609b40648475009e1e043bf87770fba1eec21c86d50c72190c6c28f4b1b325b142ae90271b0606d49c98d869e971d446c682891e9331f49c58f478416360a79ac21118f93b960b481029d9f1d446cc4e498caa4eba715ce2b1aaa0f8c8454e2b87ae0f746b54dd58a6a57b26d4ca3317fe2fb45c0965516812cce5d2852517192bbe6ea8e4895db2e341988b4c95b72b6c577833916612b6e199833115b52b76599833306622b72535ca6914d60ce453b423b95da0ce459742398222045c08c8e2a846f08e411d82371b5108e66d182391db104be2c5812e9d83165c2324ea5a6ce3a92759cec11d6611046ca4ec1888610ec6c94ebf892e596c334802f07a53a0602183b09ceb10ec6f787ff8ffe2042703c2cb110937be21d969a9bcf4e4c9c88260801b00341de4c979ede3b840868d0699130c740c48316990b325c6f38c89040e32126f3c2090422379a64bce071bde325a682d5b92bc133e67fc944119e533d667a8f630412337267ac20f0406337a56cc4c925ce15424bbc33106662b620a8c97702a232d41028e8082a305441038ca088a7114c6828fad19ea114c6828fad19f128ee73a8a3b0a56287a73ac51f0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2546cd86530cb219842038d911b3a120c02c81232c8a35f40b980610096024c06c802d002e007c012802b02d21e043b087fd0a0e14046cc8d970016049c6c49205236e365415d95e905f231f485b873323be15146c9841104e1049e02c8d7d0c72363404a8d9b0cb236743298661080e3644241800b0056176c6c38127060a08cc11a84071b22120c02c8d7d02e60184025809306620a62093c4071b2201646be806102e6036404987610a02365c2838d9900961de43c8833b024e36040a2921a8bb7101c6c880591afa01840b980d901261d842808d970a0e366402587790f2249dc18381450676486c6c0400b82e6002c2ed8d948cc3101c6c88d9d090601646be817300c2012c04980d9005a00ac1658e7b1b1256e40fa96ad0ef202c46c38791060e04a4133c54b13ed025609184071b22016400f802502d219e468e828b012a11c423a82670165025602c8407024619e468e828b111e19846be817300c23644025809301b200b400b801f004a00ac0b48095223a381c9218d99093216e426b95e903e93476b2289410cda1bcc076481989123652203c0591afa101c40c8d85059e363463e82cb02d20d2413f8e70903331f440c8407059600ac32f91b727b2366a465c0591afa007c012816911952066016881907a5232e93580d51b1a47b41678d849033101c1658059005a00ac05881fd1b0a0f3c68e8c7c880f01646be804b01260364016840708e2125424784891b32364c6ca817b00ca030c3c08761103213fc6cb88cb079e0f542018def1b1d232e20384951b3201646be847102f612246ca80c301b2024c2478d9300ca1d8427f8d9700961e0440c877f0f5a18e41e48c7d021a362c6c08f4d1b36197c3998d850a8e15144c182010bc2134c6c382051b0613e44658d889e9b0fec8f84407805a101c1e54d1d8412366c2059364880f01646be801f18fa4d940868407081636046ca8d9b1e9a4f6402c8d7d0096024c0168f4f04fa09fc13d8d851b1a361c0bc80631a3a1dec0618d950796101c9b28c7c8f0b1e144c14f4f80b235f400f802502d23b9693880b29d9f04346c04e7b84fa381e01593d49a3b1ea491c89828b470b2c0fc40598b4601646ce888b851636141408fce908b06bc6c040599116168c0718d7f00c2039c07280931a3a362413e8d851cf6016463e82091b36211488d8d90908b361402684830ef2030c05f8d951c0e360202cce7b0b4634746c4827d1b0a01340718d7f1116018404988450ef2016463e4e7b81c635fc2d18d1d1b1209fc6c6827b1b0e0c1c13e8d85036e024c8c882209a3b3d6c6c28c7d0056039407382111b36362c17381f90cba5af2445c5a30162038c6bf801f004a05ac0ba8d811b1a3c0c14487999cf631f22d1c025003e05a42d180b30f3236346c582e32b49168e04f85a31b0a3d6c1518d888f33168c6c2804d01c635fc030809302ea1e644478d1d08e2125c24c84930f0236446cc8d93100a153c4454d1d8f32168c6c280e701ca34747248ff89a3b1b6c3cc488f803e00940b480b5018602cc2468d948f33007c01281691b3a1e6405a80c3016636542458ece8f3336743cc8ecf108a00b49488d911b1659fc2d18d850c8601340718d7f00c2024c0ba877f0f5a039c072801705960bac4c181eb0df2361c0d98f5b1b06362430196f126e52116241847f24791e660b487990e36040a3ccc0e701ca19ae30486f88b47168c3cc44258cc619ac37c409384ca00ac212809303e9099e6ca80d527b9024e4478d9d108a3644212809301b200940b482cb0576347431c86590dae109c6cd80e709ae35f42dc8d9924863fd43c48d930ffa1ab49ef8d8707c2099c6ca4d1d884a0994478c02b03ed223e2128265005607d413c888f1b1921162128845293610940168279275e3672447cfad0849211621282650f3300ac0fa466787c631f2213c6610ccd10966c2826f1b0e09d46c688f10626223c13b8d9d02d210946cc8d1d09ae16e2212cd8504de361c13b8d9d0d5a364c13a8d8d11e20c4c6bf830504d23624012888f18fa007c7818d81108a365404980d90a9e3ec43cc8805084e10941af93671b223d7408c8d9691e336140b482751b1a09bc9708d86911f361413a8d8d04ca05a41a382771b3a124c6c984971b220d7c24c8d9904de361c13a8d8d0126036418283131afe153c7d88799100a109a422c2771b3a05a4246900284cf099c1378d848b7f05f477282e31b1905de0bd817702fa35f46bf8f4f1b1916a602480550b7e143c23b80c302d22114407888f238a4d9421c806d06da123c87b854b07a616a40818651002e135caf445a9809216fc06181690b5213fc07f8d7c8fff11e424d8d931d6647141ae87fe839300bc1e996a5274a0f3c6c988f11b0a07140e486b891e312546cc847111e23fe66cd8f4b841231f2478c40b080a365c63e8d8f26ce16fc1ae87ff111d21ce15c94c529a5037613b85070c860372437c479090611fc6ca8d911b2601b4437455d88f209e43bd45499b1a05e46be81751e950bce0b480fe85df120c32183be84e301b424882711b3a21cc6c08d911b1e0f5424d816918fa106417786390c8636149c8827d23da1524022939318da07dc015802f24e215741798d7c85df0d6c23a804f077e04343fe8d8b1afa0bbcb3f8ea11b0a0b8c6bf82771b1a0184b6c48738936) (ReplayFast.packedGroup 6 0x48046ce86431b2209c41d9829f1b2a3c9c2d98489053a00442fa429f83ce366c9008d9d001a36143218d910c7209c41d98d9318fa00d46c7928f053302c41514035893611fc01a83ef1d665b74309869884e30f540f38d9b24023674204840b080a363c6cb86392d4a36540b487ff0b7617144224177880a363c2058d9707aa31f40bb85a8801b09f400692931b29003631c93931b0e05a414c8d9d04fa501c1388d9118fa00344448d98853349fc3638de684e309f463e81271031079e63e8209041e36146c1827d236202543ca41c99b12360c13d9438836709b43bd418f853e08d410f4173800a0bca0b6c47507ae48d2094c6390da9049e9c88d8325fe03ee0e4935481bb125406e83d281ef030c1448283051636346c38d9d02f2018c2ae40dd81ba365c1fc80c306b20d941b68d8f1b2611cc73a40dd892a497c1e9840b0052366c9ec816923da31b406cc0d11b0202566c582e72bbd024e070809197c60b9c9b240598c0618d202bcd8702de462a00fc05718fa007c6c48d9b091a472404e86590db5015e00f8d891b3612340b480e105161964a03401f85024a4a008c4bd0b1e1302007c6c704c5002e06a8fd4800b05a4012801f005a101c6c8800b1afe00142388483090211ec23a8d9d1b32364c6ca8561086e132c445958880131b8c92d400580b235f492d800502e643f46c44005801202546c284071b2201646be8093000a003c6ce8643000e015c6c640058162002404a8d85000a36642038d9100b235f406c8091018656e46ca8d8911960a0413d80fb1b3a361c3c38643031d003e00480951b0a01646be809301b20a341438d8d1b0e05e416791dc801302546c280051b32101c6c880591afa05a42808d97001e030cadc80091b2a362405885d311960a0413d85b11b3a361c3218983287603da007c4071b2201646be85011b2e02546c280051b32007c012800f02da36042eb8c7d002208146c491ef26f100460588f00801f02546c280111b1a003c02bc27f1f9d003e00782cb002246846c6400f800a3664094800f1b3a037424c91f5024d00462038d9100b235f404a8d850096024c167800f1b3a03743bc8127077202546c280591afa012c06c81e70022015c63e412780b235f4049804b0ef61ea43fb80951b0a101c0938d90801f04a404a8d85000a36640058d7f080e364402c8d7d0096024c00f864303661dec3fb87a91eb607ac6c4800f24220efc3338d94836700146cc800b1afe007c012816900ca364c2488561241a02ca094c1291b1205ce04a80e0825302546c284071b2201646be804b01260a0413d8d9d1b0e190c031917f130502560028d99012a0a0c6c38063012609f46c495b900b235f402582891b1a05e43c0880501ee02c40b485b881ef002c6bf84071b22152c2b08ee71b25025607b8095080e364402c8d7d01b200ac63e83e311e218e41e087f9223a07d4165940f293503de04a80051b32002c6bf84071b2201646be8093005614046cb80f718fa04346c085d70252364c0d9889082531244b7e4095800a366402c8d7d003e00946ca918d24b5002600f802502d202d406180b309163652002c02b000a3614094828927aa00146c28129051201646be817b080e3644283800b1afe03ac074809301b200ac92187890ffa02543b0806300ca00246c38d93078618e40fe86af05e21be204ac02b012904a60028d850056363409481732b72362413e8095812a06ce31c81f682e736342038d9101b201646be812902f6141c049876101ba4d42094c0051b0a0b2c02c8d7d02f600ac0fc933703e9001602c8d7d000a0b3c0d98d8c800b3d6c6c484071b2204a46ce864302e601646be817b0a0e024c06c8095000a1d820d9cf5b1b12101c6c881291b3a190c0b9816905960d220b9c4071b2201646be80d904f609fc6c38d8d059e1e14921412981ba3d6c6c48281111e01646be817b080e3644283809301b21d8416582cf237a363206ec06300ca361c3568d928017002c06e8d9d00b235f400f802502d20a044478ee501ba367402c8d7d02e601842038d910096024c2388493093212343c08d931b3236543fe835f0a0e199c1de400b9b12002c070cf5b1b0903760058d851f9e038405884071b22002c6c2864300b235f40b980d902d209ec13f8d871b1a06dc9908307059e03742808885036636646cb87a701861e446ca8dc9025103862038d910016361432180591afa036400f802502d2038413880b5018602540598d95059e122c2438d8d1b32364c91d8cd684e301646be800b1b0a06cc1678d8d01c246820d9c4071b22120c02c8d7d02e6024c030804b0f021ff43bf87ad00163614321812783d6003c1df805b18f903862038d910906002c6c2864300b2048c6be817300c2012c04980d9003e00940b48c7105960aec07684c5012a1dfc3c087610f5a1ff428385091eb607ac6cc8d89001e06cc0709205077e1ebc6ca805b07c2086204ac4071b2201646be80d9003e00940b480b5018602cc6ca848b090e36647fa8d92801700ac00580952b720df46c440958246002c04a802b024e0a0c144827d1b0e36346c485a30bb5049e00588f0812b101c6c88059003e0094015816908e2120c2408d9d1b320a2c0fe80b3057603b426b920c801700ac00582891f5a07d2005c00b018656e46ca8d8904fa4a4a005c6391b1a)) (q (ReplayFast.packedGroup 6 0x24a1dfc2b5260d0df619586c110150d7e19586c100e2160ca414359856e079a19dc3952da90c1e365863485fb04c40da42f38d9e59ea178c4cd2af90a7e34f962285331b0c11893f525050a0e19c82a901f214849ca427b86665432139c51503dd09a637886ef13520996163822186f2594210fc59509ea10344d441f7a3fe057a0f7c4c7070615fc27141e7a5da569c7db950683930e542a341b5802e54420d9c6c704561ada0c7c2e5069105eea5b930482ef10bc943417383aa52f20b4c1db058d04a601890b7071e26a2093c74b0e92119423680fb819e021a07bc6cd2a150386146937c81bb03140d940d98a9e2fca061c74b02cd03060c49636817f031c946409591ae3ca45f340918db6124c35b405780ce0204b19400d8852002636287da800b001463e80091b0a09a413782011b12361c01a8d828013001404a8d8d04d602446c4400580ae00140048d91001a027c04e816901aa21bc6ca8d9d017e36147a58d9b0cae43e202bc0050f32003463e80571b064f4405fc0091b2231f423b84791b32367433480dc801305cc6be800d08ea002202bc1bd001a027463e81f700ae36241088d9b283a1964a298d9080af003404e816901aa21bc6ca8d9d08ea19a46c84005800a015c6c280959f5a05cc6be800d18fa45f46c1820b018500160b98d7d001a31f400280c2812331f40068173018235f2002c00518fa082c10280911b0606f46c24091801a027463e820503ea3612002cd8d00ae361404a80bf1b1e00140318d87038a01946c9800d01325a446c18c7d01224efa05fc1731afa003463e80bf01873624060c0d11d9d02fe04a80611afe01946c980631b0e05cc6be800d18fa02fc06087f3001a027463e82110416366c9c98d83283a030a060cc7d07de003404f880f0422366c9c98d8b0ca61c6c16e86f92d0e158c21c9610812b05cc6be8179001a02d404e8c7d00921dec3fb80c1012202546c48d8f0422082c6cd8d83283a4e2c061cd910c7205b2060c1731afa002400640bf8dc63b3a04acc7d001a026404b8005012236246c582dd05d23d1c049c1bd1fa5024600680d918f9015e0b98d7d001a31f40868d8101a239c201ac24b0539004628c8525170d003600680e1001a31f400882650516367402b8d9508f200d46c8820b1b0606d40948c7d001a082c6c18f351b36024c6c582fd012100d604980571b2a00441458d9d016231f404a96830cbe363c1d980351b250256912800c812731f4006801104ca0a0c6c3820b1b0606f402b8d9500c6028c02980050422366c6c580951b22024c05f865d003d025663e865f02ee03746cc40939b1e31f40068d8b00220a2c6ce83d50416360c02b8d9508f202c402483b506b6105c0498be3012a0b9c6c08d7d01ee1fdc1de85071e023662049cc7d009200140b4863910d203fc3fb80f71af9015e008828b1b3a003463e80570416360c1088d9b1b161024209840f1b22365c6c780c10125015e0068c7d23fa015c8fd8d90817f014c63e80050416360c6c581bd17c60ba400f405798fa015c00680bf17c63d1a05fcc7d00ae003404a8d810416360c6c580930e66179c2a3405780220a2c6ce82831b0e018c1448d8d04ca02c40518053001a19740f780bf1b260bc46c7835b00ad02fe6ce8d8700c60d7c02bc639090656e463e8049000a05a41058d831b16007c6c783dd077e1fdc07f877b02f235f200fc2c11fa50046029800d2b7231f40248169002236543e28d9300ca015c6c8847b06be08441058d9b003e360c6c58d9d2716461c66d82e705ba0ba413686390ca636346be86f902f21dec3fb83bf11060f541f383dd1b32365c6c791e90e6631fa02bc0111b2a014c0b48489016600a400e8d9b0cbe102494c4011801a31f48fe800d18fa00446c8847500ae18e432c8d9d04da082c6c181b50da9015e7a4800c8023197c07d400d98fa36240f38d9b00ae00446ca800d1b0a09f432f8126801b00446ca8d8900ae01540b4817b001a11e42398d9d1b260a0403680b2801b362400692011b3900366c4800d017e361c13780111b2a030c63e80490392018c3bd87a913061dfc3dd81b7031e09fc11083391b1907266c4926d0a9105ee05f8d87036e09bc63e8d8b002236540618d8900ae01240588471092a125c6cc8d9d031e16fc0bd8d7c831f018c3bf87bb031d02fe63e8201039100466c4816903ce366c02b8489017e361420484c100223c9cb44829d18fa08046c1931d03ba1a7a05fc27d0cbe501a02bcf4503ce366c14f82991b2231f410f8d9305e2363c1ee8d9103ce366c14c829f043e364c1788d8f06b6007c6ce8483001a31f402483bf0fee4a7413982a31b1a360413d80bf00ad0bc6207836284e70a7c63e816904e5087e6c881e7053e007c6ce84830532003463e835f05e202fc6c082f3077e1fd48c882a3053a09ec11a8d87036e087a179cc7d07aa0f9c26085e71b2d0bc603281e7053e007c6ce82771b22120c63e8049253a0a8c14e827b046a15246c3877f036e449a14fc29905e20a7c6c342f185e2364c6c88d951e8a003463e91df0fea46440db826f112248046ce8549043e09fc8e942f19b22365423a8c7d01860a64024800502d201b48f68d85053e361c151920104fe36746c6854923161ea444282cb059e1faa14fc16904e350fc8f9400d801a361431c81e71b36) (q (ReplayFast.packedGroup 6 0x17b28eec6031d8726dc60c446188c23b0a8e9c1b309264b428e4cb671da62eb28e2cc610b4231228dec6c70c2208a43594919923234c28ddc22b242d3fe67fc8a370afa302a8dac6fb2369359e0358d668983026c05784c0a367160c2bf8a1ca32310cc8c851b188f24dd28d0c34329ee4caa8c8c5850b5615a28c6c15f2846050a5eed0770a362f72785c06300be37d2608c1972b212f4683b8bd10a62311a563c4fd09fe3c2a166c46b059a1192553caa718221b045634aa78d7e1af4553518b8d7e1af45525181885e00228bfc70b0b3e1d5a478c8f106a5451e19792852b893fd67fa91472b891f5e3eb8554a2bf5884949515d872e3b9a8a7c52519350c2e198830a9c0f1a1c35e8e06a27b0054b6551298e0a1a0c3915127866243e27a6c687255a3d3288ec59f0615440e24984369c6b329c0888e34a1f30d4c86dd1bb235927c64f88577165943362f88181210d26de36c87da881310244db430b824a15dc185509b8666457a849d093240500060a58000a1270cc419c89e0a10f4d040d385f0a10b064cb1f50038afa51f27fcc57b0b06296a7fbc19d28f53fd619796b49fab0674b044fcfa1964e02736ce6d193a084472e4fb59cda59a476a42bb8dea0aeca8f4beb8a5a2faa66fccdf25c53ec635786f89f5b34c47e2820b0402402c6368fe29ecb319484d8a669447281c0cf8a2285b70b6c1a14f6386624d82402c8050ad503a607481409eb713342d2850a9e9f0ce48d54d838d7a360a4b9c57312e537be0cf8dee9e9b15e4a544f4b8e1a526256cc57315b139561f08e549e930614944417588f25a1a000c17500013d1e21d938c9b1716346c54f458d9a453a126c24d23013cd6127915c9e6712547804f298b2655ea793c593265d08b6306822c9e2b1d6c9794eef8b0e4b6a773c6c32505061e02f96b28287061c0a14ee58dfe4f0a76bc2bb2bf51476383851c9d9f1c5c97e4ebb8e1a44f2749c10b2c252f26ad58bc897a715cc9cc4bcb979616845e94d578d621adc24b8d56890f01041b3845507590d8e24383629c5706249ac4407880e38ac1f383df07b2354a203c4071d260fcc1f58d5c9d2742141fc8d4e880f101c84348ef91de412273dc58d0a721d6c2f64e758b1e1b24258839708c939c68dc86209c6715ec1c185252199130e29984c322d5381e37d886b2366213436f940090d314bc434883f1082212c43c93fd280110fe44694a3106a10fc2a84defac1246ec4474de78b8e154424d84211d81363e1978d8e9b931f2c16a4d9d8b423372389c7131f69366e07894889b33168419c91949b2f1c5c9c1943128c20a2c66d450d898e1c1c292857922a246bc43b8875103a20944c381070a19365620f923f083933760ce8cdc9b2731bca5391c2924f067c29389269b231b9c16a4d8f855245326c6c6ff25c9362e29c84f49b135adc27a4d878992557c2a94d85832e58226c1c57f2941152637f85489b030e04b0b4d7f8df6440a6bec5fb2a9d35e6290959a9aa35024b044d1b8b0203c468d89869a3b065c8648cdfa376582266ece91289a51ea0aac383098e03c40aa4407880e424a66bc4cf296e491265fd341097a17b248fc91f1a6105be0b8816f0ed5329619580710b06436c1244c7f8b1604d4a884bc38dfa1bfc5e14c7d83ba576a60cc6b70d622ef614386da8f732ef4a9f8bc10a3e306211ec0630f7108de11e82371b4d0a26b5692cb063a0a240c4834898e30d0c8054c5386024a5261ec0f91dfd30ae16186f10e712fce29c912895d31cbc3a749c78dee134426990ed058d260e2fd865c91e3456416a48d78d8a43aa465c6c300b122e6154886c8eeb2164aa743858a224c3203ac039070a1dd403a48938bf21b7c9e786b2912305dc37992bc8b7b0cc49db92e326c222042de88b8911f14cc971488b8a323fda444c51103dd221619891aa910716540b3486faad22f1c1bf8bf090d315eca6546eb8bf61c4437548458cb25a72185d16711321f4c41795730615206640c89c90642271a40cc327064627c2405c32b06522a32402c13b0282062c2b247ff9aa610f46a847f99b623c5211ec06f046e3b5c11e8eee8feb0dc41e547f3813a49f23f5c02b005e0eac97583ae8197032c04647c5890e10da21fc43b087e224a3ddc03f02c906b604b80a103591ebe157962d2b011eb696e81dd060d1e9e15a81008f330dc41e7479583ba1e463a695f100b11e2692987368f0f135c26a90ec8f0b57cc37c477195aa2ba2340c5710b3e4e3c2a9467d8d6e09842498770812b025433e86870d02319a33ec67d18d104be2d6812e8b6b1b142da477b805e08cc14383748ef318440bb47618ec21de467082011ed91de610581ff19bd1d867b28cdd040a3d8a371c02b002e078a333c6c704560982330c1e1260918ce9cf86328cbb0e0c05c45f58dee549a2edc6010d22546a2e2c19706a61fa42c187468b7f065ca0545b9896212822d8c1db260916a6194832113f515262c085488b471604510454981e24b9206dc0db0a9214b42998c188ac314b4615454981b61524623455d896206c22a4c0db0a4e3082284cc030d7a3162265c59f1889124661e85a118a5120eaaa8c548903167c631447f9d2611fc7198117197d11fe088810b194911eeaf786b288e73ccc6bc81091d75101e71583ef1abd0f0e75082f887831b3425e409380a6) (ReplayFast.packedGroup 6 0x3c0e0098f02a227004c95f50ed80264b5a871c01321d902ce00980b2896f004c25b4031802600c285bc013216d431600990c4a0e70ca47f7c19706ad171619485c495071ffc96849cb9396281c1958a829ee71afc54c4f318706286a791d10f0ced3b6e1908325140d248e2c0857f1435214695785688f07004c0429345094257343c18164817315fc1c189230dbe1b8442880b8991b14b464645a38ae6168a4b9c12512e64bd4b5a4ed984361aca762c6cd010a0982719c08502c937960cf90ba996300acaa44c8d9b064f2a067c0cf0979315e15e8bd184620c5a047c08f138300fc98249b3893216da4d5c6c5085e05dc35a860924c1254e9778d030de6254a492c58b12492396472931692a7162421781772d8e15a24a1c0131dca5a640184925a60a0ac409a8d030f764bdca8848e18df21ffe009922a8edf16c43b7465d8cba4f1c0f747a997ba2f42179c21b05e51dbe0098ddb25da089c772467598ae059a005c0130d8e46ec11581b30d6a1bd4644800a88ff0344871429ba5ce03fa11bc7ff191907ae39c86f1058906ee35e9656829b41cc16340a9858e1bdc4d440a7858e1bdc27a4099840a3bb2039c6c70d65015606d849c80430084163405381e238ba028c67f0ce9008e28b945a80431bdc4ae401388fe008c00987331382008430480130042008c23f873324760cb4181871b00aa014c86940378b0e4c2a010c02308fe004c399869d0d2e008c33c894308fe004c39989c10a1e1c9c44087e9015202641518051124a31f4a2191c311c1004e05480a701320144009802124b60a6c4a9814d093a069c87e89ab124a078cb58895308fe008c92d814d046e32c4028849d014e02640d38de502ae324c01b8145128602a487e89ab052e0a54039876f0f52014c688892513660a4c0c981d10cf20c0c34b89c1059618e491d81eb065a06eca05874321bd37960a6847f0042004c92d802312a602a40538051093a43f44d5892505820a6c04c81a703c616440b293471e6a574434b9275247508de4a980a900a2127487e89ab00a608dc10281091cfd26ae0288d2b132b5564743414d92a605346808e33287e34aa0a6c995040a50fc0a6499592a602a40298f731f6643f47198fdc92a711fc011925b1e62254c4e08693060251a24a9c521132924964a1829500461a5463e88e0917b07fc65d429b9286029c04c89ab035e067c7f780a7013206bc028849c846f014c0288f231df10536029814d02223efc1008fdc829b014c0288ed904023b7a01dc9251bca044411b4023807602a404c8053002600840a6829b08a648e40f188bd1db6254c4878022917b0264054814d0536014c0a8805119f2510c08388bd040e3b1276dd25b029a014c04c80a90536114c010801303c648e40538055232e178476d84190c5a1d3a7bbd1370a721bbc4ae4f6b99ea3dac67982011eed053601d80a9014e026402a805305461b1c4a991131366054491c814d13821a2445e8cf9034e43d42c8841d1db61d3a45ec051020e044c666414d8152026415192390076254c053805500a6574429e81a72df622f467c814d190948e64a180a70132014c4d581af033e33e2889c0530152026415181dd08a5420e2a58436a0e71bdc27c506f8116057a768c0f91da13fbe02882391e1f32dc0858c9c9d93420c7f7863f20e53a16363874e9c67014c91c4d87a0de3c3a64bc0850d9a098a4ddc333070926662838ef892471af471947678a2a1d9c2c0923c920f1af42fd9112920315cc6c3402380aa008c009841d083612c487a862d076123962eb944a89cf0ac4abf447fa8ae029c0c984e7128602a4028847f2c32455c28783411202241c66f88e4920f250c05380a90682241c1998918920f01441998efe920301444cc8923120e0cc461e48f5a7b626a2273d43524b6250c27386930152029c1a48053120226ec199933e89cf250c05480a70132014c028834924b63a144d584e711ea06bc0cf8c97123e0b3c764525b8076254a929d6f1259549462c685eca48716d437992eea47b1454a2d523b80a6014418182af2de948e60ff923584163442912d06f1e19486e37b8ee5242308c418e431b84564bdc18d86f5056e0644902c89725a1425e26790c691d323a46b7966b212d480e37a86f10dee19ccaa089409cab010c95941cb8d621adc14381ca91d323a472a8d62a4030e5cb8751ff8d2a0e6c29d87350e921d2c99651318cfe42aa885c59509f540a637686ef0a7644c24c3c58101e2261a303c607037a18c2734c32f273915b67c48f09021a34f223ec47d0ad9377e6ef814b029239a26efc005028e377a6dbc069221511f623e814d028e36da80fd01f0d121a345f0501fad9e2f9a3f6cee72de1036606c8ef88073110c01c83d706b605b43f683869b8b017c0328dc49eab0c5c8684a4d94aa16945264ba3824a4d8a06cd023203e40bc814902b1eaa10ec06c44838b4a120a5cdcb9b0b4a2e8a8fec295159530d637e86ff186947ee29b91f58b1a13ea8f9d0b709f147c619c8b34a04b555452d45018a0213fc812506fa0de141c27f906ca0df41bc280907a9e2f3b54788834f1df911362268f16a3db13345c44f258df23b9626b84d5006136c61b9962c8ff336c43fc8daf08863c92516c6cd0ab928ae5158a39145a25bc77251e986660ca485d515d8d2a45728efc5f7030a)))) (q (q (ReplayFast.packedGroup 6 0xde43468bc717ae2f3c2b9966083530cb4a864055876a19e402a887b035201541da8561239e0154a1c945306f21a0c61b96611895514e1da86790c65510605883d2a39f07743418c6315921c0c5d78295064e473aa1fc2af260d50ee14e8452a8731a0c61b857918c53afe04e80b1097d21ee346868317c901561da867910f601540d4c39b1dcd01561da887b21860074a1c839f071a0de49c486010e3619e494e84c500aa19bc3678bdf0f0e527c0d440558e360ed4300887b28720e7c00e838d24ca07c479280550e3e150c33c841d1d7e4e2487b8e7c90f70ed400e82af287621ec0ec81e1216e4d32a1dc2af20ee1c7c2a383b50e360074aed81d903c24d34a1c862d1fa64a6c073875d21d606ac24e5439876a50d633c8ee6a45347bc24e487b8c021c6c00e86792a260e9c1c994e527b5102630083a727b501561da871f0d860152176c489091a21ea02ad2292712180438d801d0cf218bcb2e8409073e0e34206887b2862499424681f1097e3c9406982ed00a948a6300867909721b24b878459245117ce70585f293130e9c4c44d3f8aee160c60049898cf2262223dd39308f5219e00e867924724a34317401180222e5428a8b8a83534b8c0d488771a7e219aa11c19714b1507e27686f8a3f306248fc541da8fe097aa07c27d22e5502e290852d1835501e193832913ad3076296852118394f0e2bf8a34a5a72a3c1918b309e0f4b4c6514a778d7a3c1a40cc81927860c941958a76a80b00bc00d81e2a803160c5f653ffa98631422b0c6830ac14ff627a840d09f14fd62ba8a3ca7c323b427c85870b5d4bce0b492f2a7bf133c37c53dd873a13da8e7c19f239d4f6e85b929ca7b30e7427d53d5acbe226213cc27904da405a9e8c33d067e02ca9e5cea113254f1e15782e3058927e64fc85a513f54cc638d94e32c7a13441b2933087870adc1e18318a7870ca440c4b5b8ae615e45ad53bf8e9a17da899c7030ae2167c89953af89121fd21dac68907690c2e2d2830aa757169476952d3a5a6512a286c5a10a1932961c484648f1b1b0465243b5876a31243c6871f203e29845d68d1d16ce0adc68d8c332192472462c857705e1472629b931697470a548e04549898e1522447c57717450c2e194830a8ee716042b98a50876b1c7cb688c490e0e1c6c33c8521219221d4412888f18b216947ad81a9076a1b3c3b9488f975a432444087e910ea432c290801d111e328c19693612a1a166c3b78ac4911f2eb400e8b6723920cc42cd950d2b7a2b14157888f058d253615b894d06311e363c68c60929b3a8417f488b83e258f23c6c78d189225344458b6710ea432c4428bac929b0adc4a68319065a4ed24a6c123026a4b1462c488f83b607549ce478d98c229842be8bad065206743c68c330a661c7c3ae93b7111e1aec43f894d10864c6c62c478d833a0ca407885330e06223c8e7887f04221e329cecee50f5d4e665b38def17593cfe1948f3e952f167c6178a96a3670cb44494923924646cc5d95395ac461c723c1c5970f054d9e5bb901f15f24d9c8d688810fd228a49c8c19728f54d9e9b382b12722249609a8924a723407c5bb8af917ae46b443a90cb1d2216945e7538f856216c497b813115054e363ae88d6924b139c995819112494df609a82b109ce1dbc0c8932aa10b42ec8429194a23b0c9488e53798b1e17da5e6c4350d612f2e5e5859f0b4a2f3290dd21b12b94dd6042859702c54d9e9aa8be6a6cb03e4b3b53598eba43aa975d2eb010a38229aacaf916720a0c5e74bbf8c124d5a2d1c5a3177e28729a8c343203e1a7c9a1c30320793dce7b98be0977f16042bb8bbea6831b5c36c80b2959f2b3c5718acf06722c9299fc6d70f2e123c3ed53379e1a351c0868f8e9e473c8c3ed532f8dfa4eaa996c7f123e54c8635f9490a61b12543fa530b808642da416c82d0aad4bfe1969054a09f42dc27a504181da505c0184edb89f2053426984d11ce7076c0ea803093e727cc76d8b248c9f1fc47e942f78cb2193c17b4e0d8302040a705c09f015e069a704c595262e13d42698674887b3834705843d08763822705d0410886382a11bc2371ce610ec2218c8e9c1b38348278441208519d633a8164a5d7165498b84f509f6134c26883ad25d6010433a52fd8a8e442a97acfd3058d172e2ce85ca82531654042816502624ecc2d8930503aa04a2979c1d5216d4bb62ca80a7221625740219404a5d754841d652e7a55e53c2972c25d2516098296ecea12d514b6e9a596a8a5af0a7480952bf85360bfa957c18929fd486e37b956aa26304f437193048f6f074c637829510a61edc89840138026486a8f9c01323e5359e0098d669b6f004c6db4f2580263c92772c0131dc9468600991a09aaf004c6ab42bb80260aea4e3c013138d38ae0098e2a8533004c14c479580261e523c3c0130f0d1eb600987ac8fd7004c3f5460b8026182a3c8c0130f211e1600987848f5f004c3d740578026015a7e9c0131fa5007e009801e81c3004c0704129802604a2956c0132e154a7600995e8a51f004cb84528d80264b72944c0132a094a0e0099632a4ff004cb004e3f802638fa93ec0132bfd49ee00995dca4ef004caf95275802657c2938c0132b1149ae00995e2a4cb004caeb44b3802612ca92dc01329ed48f600994fca477004c975523980264fd2915c01327fd) (q (ReplayFast.packedGroup 6 0x30942bb8a40a8ff15dc2ba8a30a74f4d3c305929c83934c5c0e4803695f72dfc1c18b8a93c751fc4f1857513cd2b36ace8afa93bf277c56653a380d6019c9d351d982720c7289cc1dd0d9a0b1c89c86f523b144e60ee93a3058e49ac37a913880b31db41bc8058aaa31604acb4c518b0615d4507496f8e8225ba614cc292aa215cc62855bba50656ec018414dac5605341d3926aac0309fca0e55978ae6283a8f6d59723d957fe0ea926a8f2b1e549d181dd0f5a4c1cb1583a724ed48ee30290e3247551268fd953f03aa008231bc6c9289218da183d239060d2d2e5a582c4abf70e84b6a55f783ba0e6c3d64e55abba3952afac05b1a4157ce0cc8a8cabe3065ca1255ed83a2576aaf4c2951569579e07c8ab4abc71c7c63e55e1a68a325e64b847f1d89577e18195dd91ea4f141c9927cabaf1a5c82d55c5872649daaddc131255e46822dfc3290b7d45f68be96ad259556e6102900a9c7f128471f80f69cab0b2472a88f4ab370c841938a78ab1b2a141918b26aafb1fcc88954fb82064d2cb53506f9e5e040c0c08eb91ae6044c7d44bef82064d2c04d818120dd277e194832113bd28be5f78a2ea84b285c0cf8a5a8f5b4fec3d683070dea05a252bca57032e50945d2538f879e0dbc2794b4b8dee2d2a9b3c71f26cd3fd667b938e985f0c847fa476fa7c61dba472c8e5185d02e629280b89cd31c147344f5b8e1a3d6a434c68710d109d60138274a9ef1614a7d41a1818e068291dc6052475526eabe9499a78a526a9ddd3c529ed4c0e9e29498a363162c98140a78b2a029a814c69520513d260698f488c0b18149dd4dc580c2371261ac6fb18693ca62688f289bcf15c46f3467d8cfa1aca1bec58306f9365e13691b08fd71a3c6cb429980d60a62375c6fd0dd509d600c87ea817f05c405f400784ea001aa7dc7492c094a3ea7d928e8bbf1b1c2ef41a182e20682ac4d4fb2d19561636395ba938f5c1c4e34795a7461e523d6d3a30f594ab6a7d92aca51353ec944527da4fa0b22ac0d6b90205295e509819f14ad2a26b298100941b2a241958a0c959b2b3419289e0aaff28441928b2eaafb4f1493a557baaf628241958a84aaf70c9c19489cca13b42745938325141155ce5a88321171d4276194832113e942461c4855c9aef424484e83dd1aed535e8388d4b07ba41a2a64d4d7299155a68768160aabf0ccc81e5559963615e4586554fa78a02a4a7282c6a97f0744a5f8620aa93431c99549e593ca16042b989e693cb2c242bb89e4a82f1bdc7948b4ba82e49da5a4cb490ae22d2a614d551185147b68f68b86aa7f0e74a8fd0b711d9546e557832316a15466178832d09ce2e22a8ac271062d544e3448b66aa1729141958aae93ff542c4ff83291661542e19083251425541e2999584a39f15cc8e75505988a15ec5fc549b815226a40f0949aa9ff04d4995521b8a6e486aa7ec02d02010a9612982a4a95703ac87190c5805e0dbc862547d9456514c9db53f58aee2c5a9e1c10109a625722edc1e10bb52ffe29b833a97d351f42c18bfe945714842968c1e92df25bc51585830aee2fa25f7c5711461290e5218bef278528ae3a2896f27ea28aaa29d45329555316a628a450afa30b2a62c5790b02296aa55cbf10b062912a34c189112d4ffe9658c89069130ee61d93fea8031c7c18152d393264b2c79bc12d045e02ca722c41d083e0f1c1d84137826e39142b486f71f6d391609b856a9ba33914b6d8dd11e6d2d36a558bed0aea30925a0cb4d0afe2d0253dca7b25a51246a629400890312042485401a8022902521cbef148529f6a0394691425280650089d9064a29f2500c32b06462802548ca9113b20c9c50a4a9186520cac54854f791ea0b14a72c39d071649daa69d2770589532e2868b2aa98b16042bf8a32a987143450654bd85660b1aa54d5152189528e372861ea94306748e1541da83a0972a4fc6cf2dc1526e0ec90b6a9331654b1580a709ea134c87154919776160c51454898a422f3a6aec6cd24f1353e6a78a370aea294a6a7c5830aee300a4dcc601130d0c7e18f89b91a9e0fb46ae5049abee34dc1f49048a907412c1f48d38a8ff160c2bb8afea8fb29442ba8a32a8d30cac5474bff8aee2ffaa30d46106420c9c53f546195260c8c59a545994ea0c8c56f545794ea0cac4f654538b0215fc51b4afb961215d457d48058b0a201253dc321064e29eaa0fc45b075147ce8f9858d0a8d4efe312941ea7770e44b875331807e059a60ec60128620d94a714989a7160bfa204c3930811261e1d0970e921f2e0c3608a928ac31d249df43b5876a30b42bd8bf0876b15e4a8c4055876a01542b08987121e21ea4c3c0550ac216341da801d0cf218043618ee7130e590c4c484ed2539261e300801d0cf21b0c773965d2c864cc40f884088ac30ed42b089870d761b243658683186e312c5648c13131a0c9c5d749878ac221ec15783b5003a19e43818683186e312c60e915110ee220440e87e9130e2994a9395f503ba07645648867005a2ebc14a950d23820cb49418b688ac30ed436183b50ac219e4a3081e103b21804317871b27120abc00e8f2506f25b9c381945317e2307c5578c270d8214842d290c9099a15d49dd832325e22d42a29c7032b1a14b497494398eda138c8e7c57f1805158638d83b50cf251840ec82af003a18040f08f250c5e) (ReplayFast.packedGroup 6 0x1af43a3423b92ee08eab29c6bd0d7e2a82448c21b02462242b28cce502123b2ab27c6bd0d7e2a12b23c57f2c055916198833315bd58fe2bf8c0eab67166c3679242a9030c9c5d2418da6964cac0c68318a63f15fc98f52a1810a0e245164e639cc604640878cc09cc733940888eca984301fc00747f99cc608dc08487f897f72fec2bf8c208ecf424c46e87710ece2b8291bca2b2b6541e61d992370d6141a66a5906907de41e20fec0b103f93e2e78881071f252b5e8ce90f525710a8606a92a129020a824f8d0930aee2b5c199833913e13a6674c8d4102263e2a7d2c0830061113e0dc85d3089e15926accfa515951d7e27a86ef0ebd32d66ac8cb49aa7352c6a98f92ac6f352c7c981131d3d535e2c991eaa0c3044c74d4a95a92a2a52798cbcb1d39289683094d6943b28747988a24a0c358dc6a083e920c158de1fa83db1a8558ce35f8ac09b1306046c4562da3be069c2fb4e9d9d3a3e440898d488d431844350518ba82600c2832d0652c5a462a832d0611a820f9c83255c5874e5712b16c3f307b2350ab0bc609136e4dc435b5603ac06584e19c8333164d580e568833115c9448e8919384abab1afc4ed46a18ffe1a840359234a7c74f8c7728566a0c70fd41fd9062ab37566c33a55b582163bfaacdc08b01364342ac6c3890d8a10b42588ec0a92b0c8c1938b36a83704d42c584d5086a15aa7f3c0b128352a565408321152918f631e863b1fcd51be37786ed06ed40265d8832116d52b4e5698c689b93183c3bdc77b1fe51a863ff86ab0d42028c8044b2bab36563256ac70f0eaa372444d47718ee20ce456a8b2a9b3f51bc6cf548d8bf61872a37c3fb28de3582556caad0d7a1afc54d548b886a0ddaa3bcd4b20f20f8c8384bed86da0f1460c4ad38d7a3052556caad0d822fb24b2c02d21192376aea833106662b4a467c96511ba233aa38c58528e1511e83e9017040e3fa20d8c4b10d8a06c29bbc61714ad356e3798d5b216d4c2e04e808695fb2bf41998b7aa4931d6c39c4bfd8afa2ff271bce371a8d429e15892770ef6429a916c6fd288d462e6a383dd20d9429e37a8ff324ed428e565832b14cd427e1199622a11b10d44025047892e407624786b8a013183c91a91170db53fce21692869f7b1bf437f8c3288370f1c1b5841a9f6b462c56286c1181d3e9635f8c689ec314842998bf49e370b240ed94d29d670a2c35c491992323bfa5e0d567178134a6315869a9a4b427c8238d7a9a17342c7f943eb9d660fac1f983f920390fae69483eb1a493aceb0b8d2a9d4b4e142824ea3891612f2726c68518d5390698381dd0dea5b9271cc32b00e256d26e8cdd111f538de83a83ef20c9389669582071a2135ae7d283e31f4535667da8d538226043472043f19ab235ac1fe83f107ee354a6abc6030d86355a662d6031f7a52549164001a0623d84804907d1d7200047124caf9e363332655ccab19891ef60db87bc995738dc6558107195d05266e188fb07ba37040028e3902923932732c21d183138de0848e371c7132bea3b8cae9cc73acc7528ea29c73398c1ee8e649c6f044c0868e3707ba38e26accd6b1ab20fcc1f58d6e9ab335641fc908c8f2300b41d7414d8f2205325a5c87d235923d69e28b4b11e93efe83b83a9227a4924053930b09e93ade5e58d711e5a042475b4d6b9f7e35ac1f683ef1ae535ae6b583f5214541de2ca8597075141be04f82cc9ffb41bc2d78bcb1ae20844104902f236e3ff2141cb67163e0a0c6245045874612e26e8c47d04023742795c1f908a53c862f3831e9e373cac1f78f1a9d630c7c2f390451d6232d665a966719993ac61ee8f211d62041c7d150459e3635640848ea8a07f429c82d4ff1897a0c7a78ecea105e93c4ea45948c9c7b443c9bb8e7c908b5ab4422967a998b3c4c78e8e3d19891ea63d490772c2535962c9846c9a2f2a2472f4d0fa07e4112686cd651a1a18ec68b4d0b9a16343c1f98ff09a170fe41f58d0aac5722ec91a548da096523469c562381221aca649c09f183100e66aa8d6b1abe00e46495473a21e195c73e53cba3364f2aa32c287046548d635986b500da1ffa845cfa928e635ca7dfd08f21160fec6aa4fb39f66519468082051f7d3ece7ee92351f65265673f8205132939fe73f81091dd1448687a9120ac2f5b8c8154ffb849e0c726b2c63d1ac93fce6888ff307de3fea807c62b2aed4036807900d07ba3482837cd7320de3ae2abbd577075d55568478d732c060fbcb6b90a2a0df042483754a99e5e35cc0848eb8a8e7043479753ef99ee0ac479248e986e2445c3fa431f863e23a278ec3ef07ba3c72916cfbd2459478624585f0a14f4fbc69e50498de61bbca54504787c6429a821d043208e0fec1f68d32a08f34f41f790469a6f4124aaa48ef91de51cc8f08d3696970e3c5a556138a62147c623548ba91634dc1ef8d34a9170f9ca455605874212e2acbc2c70dee13daaaacd3d20ae0f8c8264483aaaa120a822d5972089567624f8c148907120c6225473a8e60f5c699559981a612fa4b9c32512e5565e69c83dd2095410e82b8d3707ea410aa3ac05b28e9473e6138577148934fe8e79598946b34fc51a4c518af615d42c18a4e967f273c2c18a9a953f2a7c2c1857513a52a7e4e68577153d27ee59f85830aea27ea59fcb3f0aee27d2520cc5116fa15dc50447738ee6))) (q (ReplayFast.packedGroup 6 0x278e3448613146a278c8d6887f108628dc60594db17f129ce1bc948c946b1a2451a4a4f845659e436c93fe946b28d44f18a4f0952074435e91ad10ee212c310837910ea432c3818047147e00dcb4a4a4f8d7a12a40e891ad10ee212c310838310ea432c3818047146a28fc522969316a128fe36382b1259e08ac8d94a358d7a278c8d68875104a28d46288d7f147e0ac45278a7306565d12539d13f13d9293e43a88250e3e293c1958ab714e62acc75d8ab8949f293c1788a48947f1af4b4a4a358952074435e91ad10ee212c31089e3070648148d688770df6542c51f49e38d122d2c25481d127821b1c38191ad24a65d2c43b8875110247dc3e990cb0fd21b3c9c8909d234e438451a88932cf2086c4f1539196965aa451b939117055d2e25493c103aa076c5a586c70e3e494c8fb86cf179a0ad4ab5509d895207443818d7f21c242742fc813ca4a7076c19692532c054f0625481d11f6a2d2cabd86df235a21dc42594531a9e48160e897350c412d2e34493c10952076c9cd81d50d7a0744902951f26ce0dfc310884f1695481625481db0d7a074438191ad008e21dc2fc884b0c420e0ca2986df12f60ac41159253191248129e0c4a927821af40e891ad10ee212c310837906fe5d2a9e0c6bd095207448d68877109618841c1950b278104f6158822b25ee5b64644802d02793f3e99e8fcf10915d2e8fd9366ae83108410d86b689d30e0c27452078df6481ab9ac379006d57fe03893f2a783514c0cd523d80aa35fa8f4c609253943962c186dea167086c859419b8d7a35fa0cac6fb23d20ccc8778195033648f4872826d090a4f02703c52f1c0d301e60386c1157d44b61c0912c967f2cfc2bf85811399494e0ee92529afb19fc6be53e38b164f8a517cc51145d355eb838d56a8ff0064aff4f4d8d863d328ffc57128fd1eb60ee87ac9fe7183c7f95029a05247fa820cf2920810bde38d82f69b331c346cc53c78b2255a29beccf726f9152628b8548905b15dc41645bd864216f233ec6c70cf94bb69e391d6a3bb4c0c9764943ae82250a7a6c0b123b90aee2928f4c85730ae415d540fa81e0bfab6cc1b323a610da7dbcfb70b6d5b3e016926aad2b46b443a90cb10ee1bec7fc8d7f2d9e5b64b4a89ed2e6a294ab6ccb5f0b3e5b62ba4c70316be2d449b78a02ae8f1a5c20c46df8dbe46d2ba2d1ad10fe210ca6d8ab4ae870e0c31044a784da129aba0c06900da15a2896c52922595cfe71484cf253947868f085f6ace71b3cb39573d8d82300a3e7c0b10f9d5cee0f882fead7b14dcb5e57398b2a005c33a527f8b22058291ec6fb0e0622520f6c1ed2c450e7e1cf838d250546861d5948a882308c493f412f881e10442f640138b2204d4a0d9521247a004c09791a0ae6f2d7c3b68b50ae6b0ce4b2657338bce3e22b98c5352911214621785b50b1206cc60c8499015e2142b97c22b0cf93f8e3b88acf076e2b722efc5df0082199a223c583088d27ee7e28fe303fe402a4f1c9fb13c55cb621785b51832218424682ccae572abc5d18b50ae532e8c552551da7265472b93c59f09855c962c28566a9b7146ca6d5723acf639f4119972181620872b7ed6fd14fd58d6b1a8fc49fbb08247ee5537813654dab8fc2c72dd2335ab8ec6e32b375c5433a803f2b355c6e5608579155d4e6e04b80a3054602da19dc59306764e6c85b5699804a00a426c4ab7ad322ada4c7c36b1d010f3621395ee8197032c4c785f687670ecc1e686b4a0070ca48014f238c123c8ab8cd1fd17615536193954cae2f5a949d286b4a2630ac418e8c8922615c563dd9510ae27162c09981b4ae174f1476d839d071657fc01842a5807e0a92b84cbf10d822abab7ec6c116855ba6a4d95dd2606526416093beadc7312c0f48b1291eb0c0c47a56db90aa31ba740ce81058d5b665b084c314055b5660986bd18cd301653a86c1160929560ff82d49473301452a8575147130162c18577180944fe529913f14955b3e5b0832514b55b2e37987870c6951ce3489472a45b074c91656c783f22f8cb7456bd896e17dab5ac6bd17e15ace37986b0920f0e0c48356a98d7a2c12b53c6bd16855a6e0b494d2908b1b0c0fc88450c0d5a66299852115655a460928c2eac571b8cb15405383d203e402956679d8e2b2a50cc6752cce548a502ca0514320c9459b5633ac663182b46c0f918915a1e9389108acd70b1c36285970dee1bc437a82b5214e072c040842f0ce9462e3a481272c92462aadbd5b71b292e3637f8b8ca4a31634b359250a3cb1bf48f2548ba13e02c47324e59a91600c26e0cdc11cb200126d0d6d7198932060028c8102123682790c58d1e4213ea78cc11302123e5c7068f18940b0ca41908a04ad070e7401b562d8d661ad430784369d8f1b0460a4e5da886397467081091d8d483663086bd18153a8e65f920d1d4658b24fdc9fb216a2902716c10d1c595a061b58cfe997f32fc05790869e3b3c7418c548b9dca522a3bdc7ff0ef600c25e6d23500d61ffc5e68030acef1afc4e6566ba41a58b2b2dc19f2cb51b7e36f922c8c9317ec324565d893230628e7d1cf0b0215cc5294aabacba16042bb8aaaa7eb4fd44f64a3f9f6a28fc42f566996ce1afc53f56678082566ab2ec9cf0ae6274aab0cb610af22d42597cb2f0af22ca2aa9d5532ac1596e0cb89d4acab2a4c35f8bac92ef) (q (ReplayFast.packedGroup 6 0x4c5c0d5948b031a286a93ac29d108a2ed41818bdf0e561cbc93a93c10f723eca9e0d3050d86180c16386f70566072c84f88bd1b725c829a1d0f514753cae13a8f2a976b0c0c9a18bb529321eb418186030d863b9c46595d10e561cbc0f081d905821ee479286f91916435c5f79228976b0c0c5da93438e663b9a5dac8cb03c207645da82c10f5a0c0c30186c31dce1cac39786f91e4a1d3c9a1909f015a1fccb5b8a3aa6870634aa480af21ae163c9a0c1ab1475435eb088c189e1f0fc4203872b0f313b763f98a3a976b42dc27b4bb3ad0a114a01dc34320ca00ec53548bd8d92435a3b0c76100b6043c76e88bd2d9928ee24e8b6f047228ec0cb8f0e95ef28a45f28af916725a445eb4a1b9cba32d40a88cf90422081c0838cba80a71fe457b8a1b17662ee40298bb49c5f07a407c8e2e9447288c0cc819716e5492638c9248a45b16bc2418e94a43b123436d51ff80aa47da8c1d2e12306097a8e6c68f0e6d471e14a8ac49e870a34b3d4e5993c63962729c2950f1917360ce85cc84df1a44b5289e3274a39f20dbc1b704de08f26efc26108fe098a6e3cddf1e86377c6e38e52a2ab455498d51b382fe589a8aad1551935274e2c696bc93a3274c2d289d0a3131c643ad873699ab1c6466a51758d92180cb965143807e527289fd1431935429638593389b3f367c852509d8c0616d282ec1bd08f5414e0cb8a489f870a7480f869f1f8529de37e8a7699ab1d6c66a5037a66a2e6280ece8f22aa536a06bc07d01ad215642a8648a02318249a080b3203a19da7f2c02b002e00b49ed85409eaf31343ab4d978b2a54844d44a898b5e310425c8a890f52151c85044ad873a26a2166c6c5013e10a425682cc98a30e640408f5697fb31942bd8c1497db10bcb4349078dfa15fc4834b8ba4f60e8c27d4b4ba4ae0eb427b4ab3a7aa3d2a07dc03f01f52a26632959d17cd1a062668680945b31445164a2f8d8a4bbc2178bd2828f051c8e64a2d945e47fc5fe48f5aa122aca40bcf571e6a05da0c5c6c5085e44d42558c190de64af4977818b254d1c7611489fc88d3089c234466580fe5ce232ac083073228b223cd6f30d6e1b5cb08438f8b263fcc1c7842d049e11b2208c6130c3a18842fd96d484f31b14a6788ff0d8a0e3c2168ec082eb33dc92d841127fd001e362829f0e3e2e2c003817521ea4d120bad39b01ee10b41818f1a800f001c14f871f11e9001e0038b8b2b5a1c7c18186c5053e0b240ba822d8b2e020490e41758e3e0a7c1818b8b1d9a0b240ba81a50346184c14e86c5241e58ac9a086971a0905d6309871f053e0c0c5c582c9000e143c36285970bde4cc4b158689169500262cb8081238d001e5c5829f0e3e001c9cd800906061954ac68f1a80130a7c0038b8b0d8a487c9a24007853e1c7c47a871f06060a745c5829f0c263b34003865507aa12c411681a3034a0024b6895d68013414c80884390c7218249a0800926ae4174214922b04f211e440b8174845b2e2c38f8303000e1954258829f0c2617bc11682c88cab1c7c309869f0d12416a116c59b0d8a165c998966d2c55001e5c586c5053e08b400385e921d508b65c586c517da0a7a003c71f06062e2c14f8613000e4d9c34f92b91a6e410c0409188800f2e2c766871f06060a74362829f0b2e184cac690eb05921754371933103c658ac54487ff214e22ec907817709b2238438e86550cca18e411693ff06861a248098f8920ae3c2482f8fe5209a40f406284770a0e001a5f6c5e521d501ee36291090d624a1c03d8d6697a759743584b8b8d8a0a7c38f9358965b10b40184ab3971215c45c549ab93661bcc4d549fd8b1656f44a149f98cee102c33749f18d8a10a42468ec093c70f1c5f649dfa16e23821e4c69f0d2e0f2420b49b3885e569a4d5c597085e16d46818137136523fe9e092828ed71bcc9f64413881e104c27947678d7e48b22d4d1752b661daa14fc6890e3e567c4ef86090e3e278c36291ad10ee21d441790cb0ece0a7c3ae89f11aba46cc47f85a912f655fcb4a8325165a13248a748ffa35a21dc417881d15662f4c4d5429fa17e27c43b391ad10ea432c4ef860913c61c7c30988ff15662cd4a0683331d225be4367859b03260024b7996ad053e12c42f785372e9123fe4f891ad11021fa438f834313be278c21c861315e61df487c835123ee4ec40b886cf00125bccb56829f07aa12c4181903711fe240c6cb49f18ece277c30489e30c2620644fe8ab32cd235fc4f893b113f215dc5af49fd8ece4fd44fe4767a35a21d486589df0c121c7c4f185b5213a1b3c26791f711ba1d9c3b8838106f23d2c9aa9135096208ea4efc71f2b3e44fc38f83430c261a5c4ef8baf2ce22cd289fc71f0686184c34b8af30efa4d0a4fed457227d277e181955e8b53277c19483210b520cccb2689fca0e341c43218fecad2b424c507964d13c15a4e04183aeace75034ad98e90a7f308ac9ff53c184624a229c8c2f11569494e9f58ab4a35f020c1cc8f56a29f5b84b3993f897a71c0c5af8a0316a2167c8a78bd3028e46ba4d5d25316c1254e11592cd1356254a929cab32ce218246315205a40a15c42bb89d4a40b2ae42be89d2a3672c5c4f69727163544fe8d6887727ae29d288fd14f17a6051c98d509d8b6a4bbc5a5c6cf223d2ace8d688770fa64ef418486cf04364d5a51ac4cf2dfd) (ReplayFast.packedGroup 6 0x71c02995e107523efc7bb87310e9e114c12b81672366059209fc00f029a1a6418183ab058204fc64987310e5a1e6418f86a72ba2179c22f825925711a9e46b84b888bf57442f392b908be523a09fc14d001e0eac09f81d503b61a9c9e5934b2cfe040c8cd8acf27c602b40578181278e3cc2353c00f029a0eac09f8a2317c60c0c35396b10a81288e2ca8eda8d4f1a646e886a70f72287c24e8a21ac4e02b487e46a78d325744147c255143d04fe0a6800f07560b045f1869906060a74371813f0202287c396828f0a8247bcb8f92191796344c800428f8d322f8c14e8a1f0dc61d6cae885911eee068c2f386a7068647ac2c897152b36055c5dd87f90d5210cc351828f21d91a9ea0286e3265653fc0ab84d90df21b1435387f91775287e0a88791143e042c08b8cbd040e32ea50fc9951c491e46a54810b022e33321d5c699060602a41d58af70f221d6c98282c70de20ad40e387350202289492f83d12dae02c45ec940291f302c41e047918f721504aaa43ab81521a641818053260a5ac409dc7b90a822fba029c29d0d320b1c0e38452801f053434c8303001e568c029813b00860b041d583a92aee498c36687290e5a1d3c22c82d0875704ec007804317c6053402995a30d320c0c7bb83ab03aa42dc47c82d124ae12e21d5c3031eee0a743718101075519f6398872d09da1e2209dc14d00a62bdc0078699060604ec1d4827503f2114c14e824d0f7215047e6424d8eb643620aac0170f2104ee57b869906063ddc0d593fb020232d2029c00f029a0c0c02983a90276010ca5282c12aee00b41b581010e521cb486c934082770ea434c8275260a07e41a18453053a5a2416386f70dea5884517867d21fa03a4126813a80a7003c0a686990606014c0218f77035604fc0ea90b711f22d2ca7e815491f31cc42788e8482ab06ac98b814b8b5e2f2c5da413f97c60a7437181011d61014e0a6869906064c147bb8acf068606ac16381c7144633d2007c14d0d320c0c0aa87310e5a2f042a0800f05821e64029831f027e040408186e321b25ae209fc5410d320c7c2f38af71969014e160854106061cb4398805327964d2cb3f81010206466c0738acf002e1b8c04d81812e4a43640448dd71d3a28842d28a1e80a71e645f185410296436447c8343178a3ac48c98255027606e46dc813f00a602bc6d0d413086d2f162a085e11d0923e65f18f2b1d62092c13fc31704fe4ffa0a5cbe30d320a743718eb12286368456783432d1632147ef81511452052c07888f917893ac634c8a1a9b432f8c2a085e70bc21fcc8a1931d27fe1b14354805295ef1a143458c6682772b3c787400f829a05545e093050a820c0c39687310d3204ec0078da12d56071c3cc8a24801f4c1434c90d9058e0ad40808a2507a20f3c058809f00360a8c044800e944b0d0c5128eb10d0a2b7209dd305159e0d0c57b81fb03f2027405687f3003200ac017813b28fe021c787cdd714512bde982854115ee368634c943a9a933c5c1a7810d1a5d2bde3638db915ee2dda67accf51f252f6687e845297830c0c0aa872d0e62053434c853917822f8c160879917b20c7c25c84c124f2040cb4483aa97b300dc2d7869917962f641a18acf1fd63524104908097b306345ec8d5d1db61d3411593f9259e0274b004bd983561a6414e8a1a97830c0c0aa8539029a00dc98281ab0d322f041639417056a071c07484b902020c7c1e883cf013e006c044891c97830d0c2d781ab17962b3c5e98fc920ce4ddc8404155829a1a641818da10582374464981550eb606ac5e08a3b279659fc080919b01ce2b3c9778f3082ab0c0c34c8da10582324c6e8815503aa3c3c3dc8bc11e8a3ff25e0c3030d3237440d584b914764f2cb3f919b159e3e3474c8bc117b13c3e86c8f0e82ab1b8c0aa810126813c3e5f18f691e1e28ecb3f81032d7217ba787c9f3159e0d0c5e186990fe643f4a238f0f16de1aec6dc8af69ed3063451d8f2b8fe64fe20aac6990dc6501408083cf198a055451d4f0f8326248ca2390bb16dd05560aa8e438b1e47aa0aac19317c22eec5148bcf178e055454c4dd189ee13ec377874b0e69368634c83032b2e0b1c37882b50e6a04043ad9340992736847874bef86862b3c83e8fc7041e351a5e9cf6919e2083c7d5491d86863744849805b123a32d25dac49d047251121d5c1ab143505365da8303029a2f4c39987310e5a390464596e9053a0eac89581f9003e114a5e9c14d176a0c0c98186030d862114ae887b917a6077472095e12b0a1cbc11294371cca027c1518fb297a7053418186c32ba2180c9818bb517a62f7c0f081d905822fbc3a58729003e0dac37c95bb01d6427c05694f097df2f7c0f093030d8657443dc8603191650dc5f792291cc92f4e36186030e5e18ac6459437260a46825d9d1ef270911869cf82c70c621bc4a77414d860605343998e41176a053418187310e5a1ccc14e84610a822ecc0f082c1117a4a6a5d9c29d1e551186ae284ed277e2eca0a6cbb50606180c3618bd303ba5b94397946d029a4c1c15a810108c2003c130847f14751186230932319252f4e42286c30c062ed4181829d24ea076431582c127822f4c0d58e43213e02b40818a1a9c8706ac0c68a3a97a71b0c301875b117a36e47218e6517a639f47a68e0b243a17ba9e0c29d108a1b0c30183a11eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xacc90183651a3e00c48878eef00825ce2074c72f0e66029cac3910b09a2010c46b83ac811b0c0c0078717011a0b049b480e9025645f430488ae82570c0c0078717011a0b049b480e9007604ac2a0873512461d2c96d8b2482570c0c0078717011a0b049b480e90eb6182402940e986061ccc397800f011a0b0401d834b01d24f2c38b812b2a8a1ee446b84b90296101c91487f4829716bc3dc8eb6825757442c8917d0e2e04ac7f395a5255e1fd4059828d0c1250ca095c4e72596264c1288131280a136433540e98e2e0d0c07487b902562b3c592967f020241ecade8bca82570d0c0958adb1b022372095ce37275e4192074c59101d20404081953b025503a62c88343164a22ac9d780e88277095414e408d8606003c38b82c70dee1bd40a5920302760d94a71808d079508ce83490631a8a0fb46a0413b80760c0c0079305058e0ad4080814b027615041639203221e08ca106c20d1f9640641058d4a841b0834691820f1f7508ce16386f50dee1c5cb58829d08a65ab475980028277480c18187170e6a1d6c09d83f109124e1422f414b80760c0c3978733029641dc8f58fbe82970c0c399800f058e0acc37a93050296443c32f865704661ee43ed86b90d8e587c7d9423380764c1416382b50202003c181872f0e665744592814b0cae197c15986f506960b6c11988fd2cd5095e3fc96028467443c36386b9053a08cc04e80b1097a0fac6858fb303fe08145b78cfd052a29a20a5c3030e660b1c15a8101260a2c9416d80e9a0ca2b6c46e83ab0702355478c8ea680a70b0438b8789115e412466d80b10fe900ee010803b05820c0c399800f0e2e014c3fa80b1015e382c66d8103034e286a029c00f06061c5c010873300760b04824866a80770c0c0108733001e1c5c01d80530c660e4c1d38c1d09da23e4935405380760c0c0108733001e1c5c16386f70dea480c02983651eba538c046c0b10005014e15a81011eee4c1401b8053035616bc65a868b14ae30ec5e9403b8606003c01087330396150439882c72406052c98282c7056a00842a086f7001e0c0c3999203221e201408082b3039600ec398825701d24c1488785410a1e390c14e845303ea0274058808d097a32d43fc868b1b5103a618180210a82093400787170e661cc40e5803b058e3a1412b9305056a150437b9203221e201407481010e9a443c99f87db079619a400d82752e0a114a13ad3051239095e15987f303ea2f620e5c7170c66307413a81f5051602c47ae9382807700842a083030e621ccc00782c7240600ec0a5c3a91a3e3d7438a858f0be500ee9828acf0a1e0ad42a086f72406443c40282570b4604041a18bc313e600ec7218a071aa6065c7b3820f19c900ee0c985e125aa42ea010c303001e1c5c01082c100761cd43a5814b0ebe374427a81bd0086412426988e882970c0c007871700761cd43ad874b0e920084160814b03964da4491c3f1275e33120a5c2c10e2e39041a287eb03c24a6c88787f5275e41ba01dc303001e1a3c01d81ab12464c5c0a58973020254ec00b802d169525ce24e851f0a6231120a5c0532796052a491c03b03560c0c007868f00420b040e58a3b0202040ca9d81550982446c20341cb8f7206ac4b993cb147500ee181872f001e1a3c010803b262e362c8fa84d10b1a010c3a783ad08b64942022d5e9173100ee181872f001e1a3c01082c10e2e01149e58a4f280a529401d8fe72b4a1fd472181ca8abf0a54aa641cb897a101c491403ba80a529437189931c86248c01d81cb2d725b7c843855f0cd5248e7da8bc31396248c5bb885f0fc21d840c98a3a8ec3470c54c41cb880e17bc2af911a808b0c0c397800f0d1e0084160871703961b8ca028101294a390c02241cb86061cbc007868f00420b0438b81db049a498c022953b0cd501161a18ae3147600ee705803b242a22aa01dce0b0bc61fd420340218606003c38b80210e6a1d2c3ad82c703561bdc15a84f5020228ea010c02103560b1c15a8101147606ac982931708be014a010c2c700420ad408086f70606003c38b803b1dba000a01dc303058e00849828a25056a040415986f50dee1cbc007868f0e2e0b6c3b0829d15c6040401d874d0d8a032c75183a9008a4234018403b8e9e072c791858f221e1ab424983a90076033c203476180420ad4080868f260a1c5c12683a915c62db49a1874d068232fc7a4876096db1bdc203910f0cae2014751874d1e452c961a18ae3959e05323b0c76109390836106821119f928be7bd8ef3021a348a47cc0a3000522be37c90c529c522ae203930d0bd9229e7ca83e919cd0d0614e929301aa23e20d3c0b123c5003e007834b001e028467b80a306820094080801d012e019c0348303034e32d4399849d1cc608e447d88a711560cbc4574a25812e02840d380250202007451d87331969052e0d5814a943b3e5c7cf83dd19dd281e50e8e9880a72b3c1a1805292e706ac56783430d4f3e3c8308d468cfb0fec1f08d4288bf12741d5c343027e147c3b8425795c62c945b68a0712e62dc20a6d5d9027f38d408b810b1981014e0d585af1e61003e0a68303001e04fc029825704b30b0402181d504b21cc439688fd0c9d096683b8fbf171623f4394926284af010c5f1869906060a74371957703c6040450f81c30cf9014e007814d027e41dc34c8303058e) (ReplayFast.packedGroup 6 0x2f9c5bb8329028a25544a882cd02f619e402a901f2b961a0c57c81950b0252444dc8bc682f70b344fd8be716ee0ca40a291ad1afe22042b785810aee52443f48bc717ae2f3cb988d1d032e16fc59c8761065a43fc0bd94f725590b364fd8be716ee0ca416686051ee6289c0cb90f88c0b27ec5f38b77235a22043f495e3032e1d82166c9fb17ce1c0c5bb8329028a19e402a901f2b962be4af1833315321b0414a8bbb289e163c30282cd0d9e540c503d6ad2cf527ee50389fb12ae54b4a0b800f0589281e5e38ae317b6281c5bb819f16e927ee5718bdb16ee067c5dd857b13f62f8435e8a070dfa42ec5a58b6f16712dd61c28bce96df54b4007961895c72ddc5718a290eb60ca45ba8539178e2f3c2a48b6f25a92dd63ad8b7522ca2be25bacae314520ca43ad8a070596065c84d859b16ea16342f89087179e003c9e1818318792dd65718a290652281c0cb83530fc227ec5f08bc71e7e1af47b9824d17752dc639c87170d312dbe5718a290652281c4fd8be10dfa163c2c28bbb17ae1af4ae04b6d81f2453479e87cb0b361f8ca0885f095c71d6c46b8ae296970c845bb4ae395c62c9629c91dc95c72f3c4fd8be117762f1c2638ae30a2e4c7a571cb77064e5ac454c4a07940e2be41998b76940f0cb45038b3906021c641e14acf8e2e47322efc6cb0c0635a411588cb2e5e05dc2ef49fb93e62ddca968af913f60ac488c828903ba2a6414e82951a0a3f5c34781e917c927eea968af916ee2ce41a1832113f60a4414e914703ba1b2cb578be493f72ddca968af9066627cc80582951532077436596af2d8e27ea563c70f05aa574c8ad4a698a4e455252cc353289a4e02442cf87110928ee9f581971aa1289638f86cf0d3a572c51d871f2b96289c9d8859b179e16945eb92430e3e1a74b988e4126ce28945f04a3b8e062ddc39188810fd20a7454c829517465bac8e18b39065a064c4c98ea11a91289e5bb832d06624b3459c4a25944a2f3c04a870d0e4621dc42588750d36289c52c8a3a944f12a40e88a270bf6011c5dd4a2796ea2ee451386bd279929661578591058e455c9e281d108220de451193ed006e3dcc37186ef2b36469ca8e946317a928ee2a283a914d1289604a869b147629642a38a251f7e442c534c86f211d29665e7851917b528ee04a869b0d8a4d64512cbcf17ba151c0d588931f51281e1988b7693e70c0400749b786721c4a0e7c2b72a3a25320bad5a524d903a68e38bac804327cc26786ef02ea1a4c07481ab0fe6382c2c6875b0a721ce48fa81cf242a43cc93883a3219a060c85b802108ff1bdc377973a839f14e43ad84cf24a103a60ba86931476134c267859501d213ec29c8eab0e6647bc5d9910711de2f2c74a40e982ea1a4c50389f30dee13b407481a7053a11fc781831725d503a627681750d26281c4f984d1144a42dc1d680e9039e112c22d8bb3034626dc93841cf8b2a05d450384d10dee1bcc52c91ef039d03a634981bf27ee03a495941cf839e19640e29356839f3b3c0e786c51c95296634986ef0eb603a439c4a3b89a21bdc37793af0796125473d91ee944b13b402180a694330a5455e417593e6134426984cf0dee1bcc377913723de06ac2ca8a190e6a37443a48e0902ca04b40d7809d01a605d421b86b704624bd20bac6ef0e6a1d242ca913709a21bcc79394cf1716538c0f8817494331bbc89b81ab0b2a47bc26884d3099e1bdc379853b29c61fd43368a191d561d3c398922c94330a2c37791370dee06ac2ca84d3099e1d2439b86750d4a0c5c17093fe940f27cc3478a0709da3b9a503c4d10dde1bcc814868f29c6134c37b87351ba21d2404996ae93e70294036806b099e1bcc90c81ad0b1a563c3ad85390bda4a1c90a41ada78a06b24e5d6c521e217b24d9cc871bea0f8c6fc49739ad633ca48ec6ed0dea503cb2048f984aa408a457cfdf115722ac10882091fb122ae69182071a11109e1459173084e196416e9202914f2964a118199174d228608a8119194d224ea1281992be22ea2428cf7b040e3dc2402cabf033a2a3a3afc595262e561c88584d3143119ae021839b1175191e02a86de8223043c0888cf28c67594c60345f387e24a6466243f58f7622ea1edc8a707b60fd467445a38a3250f203dc07b135515062c486c510a25cb2280d2f70dea06ca09bc6e72166224a03dc58b0d8a10bc4d98d03026e1bcc2e7807a895749747a6937088f70e5c465860327121b2460c925d1cfa027c25589f108ce00fc45044618a2216842bc84c71e96565444c889d103a210ca9893ac88bf1bfc323444587365262221c6fd0d82212c3df885f27ce111412443eda73e1b2492343eb8cfe17ec325416d888643ec0b643ab807e49340f1434b90ee21d441790cb229d07b69c981ed08f50c46b56950284eb0c449a94259a05e09562808efb09fa3bd211cd1ef10c24db436d41cb893a08e40e58e93022a32da0e5c2392d8632720a5caaf052a2e3a095c51b0a2e30b2054ce63266d023628b877080a72b1c6c34041882e17b424a9542801f0c0c007871700760d2c02096e90c021a3c04682c100a622bc37c874b0eb645eca5594f0811b1a3c0e5846080830c0c01d834b001e023407480a9260a0102054c0e906961c5c16080a9008609640f1920f038622ba054c9a91ba21bcc398805280830b1c05480a727f6)) (q (ReplayFast.packedGroup 6 0x1ccc38b86c3267e18ba5e5cbcb06fb0d7cba0837c95130e349f445df816210da0ebc1d70bbd25ce21786c52c2e16248c081e1214e1e1c72489730ad5196665a82e32c6d0fbe65781091d6a0fbc75441279dfa34bc0848e8a80730ac41628303260a33dc34f869d0c4618a49a693cb00720c64b7a80eb0cb2438c1b986b080731a7c330930503b20ac467b82c506061a749a6862b0c525b2c0ee8a8928e642dc9e5871b0c7203348c3833f1e464824863831d0d5a15143098039024e22f406cc1ab039500e65e48545290a072c89080d90072081473f4a89a60a1a7c0ec866119ee0ac416283030d3a4d34314871b15120dcc018928301d6461c18e86ad1e452a2634f9305056233dc16283030c461a743158629269a5b2ca39871b24ba3d343ed86590dae25341968313278e4d648698a8884e354341938ca90fc103461c08012819b586414e81a723aa0ac467b830304e20344066824b062e0b8c72d869f203e32d2125c29d04964c12138d3d12a2903560d391d501aa4a4c13894ba980f069cb5d4bd386562f4a347c68f2dcd2fbe210942c97cf0cc45d84be58afe36325f0c1572af90f767d18f9907ba33ca5eec53b17b70c0c9dd41c9872a164c29b853b2a9e483c37181c901be4b74499961525cd2f661cd8bd497af5194b914bd58d223b9a513c68f144d2566b10928a85bf0b7c08048c180ce25640a488c08c6358743184bd38b061b044354bcfab7234c25e6c3a1072a1a6a33ec6091db1158e29b9448877751dc33e906b07d2351215fc563218d077e38883bb2cdd075e30181b303ae077c15f843500612f2e1bc94348b530cc42d44bc789920d2a25ac4b522d11fae0f481808c5f18043178f5d0fd52f168f391db04e11fee2d28b9e85df0bbc32196750ff5097e03f825e9787163c98e4bc1ad8e06025ddc33123fd2ee619382950666513a5dad34b2cfe54ec2b3447581fe039c27b416d88ea05b25c5c4052b452dde60d852718852dd694e800296b7125c2468414965f525c6884a998a4e2372428c8511f2527860718eaa8977116425d858d075123d6201910e9123152c87843fb893202ca197c3fb002506066838e77065e3dbc0848ee10302455c081432f865e341a215c0f913c10ed62a5821c865f044c73b42f3a98a0ed417989ab2aa50bce1da8b5b11222cbc5ad842b0e8a23d454c8c29065e1c3c14a87d105e6513a597cb5b05960d0c59788f515320cbc5ba960702462d6c1da88f50e1e184c362842b046a53142b78745052a074c14e944f1f761b3c3dd962a96eb23d45ad842b0fa61f8413d4b2f96b60ed4448cb2f085e1b143a2833911221b3c92186b50b36086c8ad91bf06112cbe5ad83b508562cbc13d944d2ce52d6eaac83b5298a1b14a96935896971fa45d14b4997462ce6a538c6e95f310bc255477b8ef606fc3bc442b88560ed218dc13504560c6a215c42b2e361b349ac94c495c701549d8442b88565c6a38ec13309ae4af2215d5530e3a53141da856f277210ac9be9561010a589436695e11122076c0ea86cf17991c76a6283b50ade4ee4aac842b810a589438c8c53055e0c040ea8fd31e3610acae642638d8e098c917807f0e392a665ad8b4891231c3c3a283390eaa22643e9830911224692534cee5253928a638b8544944f1c5c39a431b8636376a512c5b1056204c47028ffb2d9d27ee63c96ee937306645344973827248ea4abce572c9925569fc92cf051a3fd2340c51b0d01254622590f109724c9c1d448e595c2001c56d486f8c560ea23b0c2b127fd09fe158827e8cb31964145938a80a7014c91246059abe3e7c0898eac8bd714f478a84b12b6d156627683ae87c30f844b941f7ac9607da1f0c55907d20f8467645599f3a0fec67442cd8a9616ba0cac03106d6462a0bdc71729d9004e4fd8be7291215645e389fb17ce065402a936702f628a41668b770cf23b9c1bc8af90e12255c8a88877110220743f4876d17ae578c0098a9917462ce22acc9fb17ce065402a936702f6577c51442cd832a0b344fd8be700aa4d9c361817b145212863ae92a2859b2f6c0ca867913f62f9c02a93671dce0de45e385792cc22f3a0cacb7713f62f9c8d68875219621dc4178195059a0cb40bd8a2906622ce41998af9056e0c640918ca317ae27ec5f38bcf099a539c36787511cfa10842ac42cd832a27ec5f391ad11021fa44fd8be72a1a578c54c4195859a27ec5f391ad11021fa443a90cb12aa25449b38195167247048938ed306620a4c14b817123fe12143c087dd0daa18e4512419593f62f9c0bd8a2917c206542c891ad11021fa44ab84a115321d840e982952a1a064c7e1832d2662501447f44a1944e27ec5f3817b14524d9c7fa86cf23fd0b360ca89fb17ce46b443b817b14521d0c3a28b4b064e2ce454c95e317c20b345e395ab26260de443784a121b202142f580c2859b0ac40bd8a2913f62f9c4728bcf05e22f5a0cac9fb17ce46b443b884b02f628a45ed875d032a1d0c5a5832716722a6415888d72bc62eec5f080b9178e099497e419593f62f9c8d68877032a2f6c44087e913f62f9caf1819f0ec106564fd875d17b605ec5148be114ee235c5dd417b93f62f9c5bb832902f62f6c2be819d032a35fc30290f9144e3dca0cacb7702f62f6c0ce89fb17ce0ca402a8af919ba463c2cf850f1baa4c5c5eb417b93f6) (q (ReplayFast.packedGroup 6 0x14045be46df905e0a7c1398ae71e9e2ca418d85011711191e237850d0336001c5bf8273185914069628501215d14360cd8007053e1c7c5bd8bdb172a110c5c3446f88de0a7a0cdc29f033611be38f8bda83371a240cd42738e0e09cc28a92e883371c0c39182f3069a21d486580750336001c237829f029e14345f588810fd2580c7b18cdf238247dc2cd819305221b3c8de81ef09051436003960316c246ac59e446f954229bca6a8a9c869b001c14f807506421c0c391887710ea21fc8658843069a11bc616850d029e23748d58b468a1b29c4a6a8aa8869b0c841a68aa1029e2d821a6c3210a1a053c59d834d1679143654d834d1539140609184210a0111be35e8383017234245b044438d1202e2144d2e311021fa418d960315a247dc9b0960923821b3c2cd8193052246f40f7c58b04c64cc44fe41c985620a220a7c2b112a90206343912c80eb07bc35f82350e3e01d40a7844300aa324c43b884b08de165430982af04d2576cb8f81d10dc619d4310808106f2442c0e492fc88df110c6498877109601540f7814f0b2a01d435f82350c261c7c15782692bb65c7cb8e4443829e07bc11a871f06063952191cbdd0ebd053e14f8c9310ee212c35f870300aa01d411a8819236a07bc0a794c72e6a4f9a0a7c29f192622043f48877109601540f78ba327ce5cd4b86407583de053c3098075053e324c44087e9046a1c7c1af832314123ee451843238eba535a05ac28d13ed01d611a8cf703de165438184db029e1afc309871f03ce16bc98281d10dc650143ae92a329ae5c5409686890e46438443b85fd109618841bc910b01fe151c1ea848306f24c149d8832d259623fc3548f352662465c0d787f9016a01d40028db3021232520f3c4cf283604d40f38d9724b507be0a7823508860c9c191846f03de2d84a65951a88df2844a618a0a83df0ac4221832700224b8c43b881d05e611bc6168b9503de0bc45bf89ab173911be221832700224b8c179823508de2e1c96186892a4a02e44d58b7a88df0ac428695192769110e221805505e61afc6bf444385e61afc11a868903a6001c36f8327217a2ea405c8b828657165c3628ec108de0204596414f83a6051411a861309520cac35f829f00aa1b7c8d39405235a15f417986bf10ee220442587e90c3617e40a794c708862e9a0a7c14f2385110ea5b973e86bf12a40e8835f053e1af402a878d08860cac87244438f1a12a40e8835f053e01543238a11064e0a54649844310ed191e25481d10d7a469c14f8055055e15ec05c86472a1620641938a910e06324c38d804719ae1b94b188a0e8f1b12a40e8835f053e015438f86bd234e1e344ea89d90e06324c2bd80b90e3646d443f950b1086335c6489213156e17223c6c29f0d7a12a40e885830c8e202c1948c9310fe210ca6d8a0c86bf10e453e94b906be275c547880501d210e437d83570fc23ed442f435f8d8210e4a5c8a7d0952074437d874710be1fa443b89eb00e21e341af829116620a5459993b6966312a4a4294b7241e133ca028037204e32124f5ca1304f6324c4f5435f8df61e341af821b22620a545cf8ba5166244746498ada9caf12c49bc4e4b9e26004a724c75d1d0938d601786c70c2238d271bc06b079938d611483cc9c4b5694a0e4b2d80da2cb21e6c6b322061ada08cd393079a1ad2088d08b022204623b3c5fb0cfe1d9a1fdc18507f537d66fa9258993f32841018c9e9bf33834b3f85f098db5ab4636825c9beb125494886932219333604e91d08233333408c8ed49bbf1af458f4ddb8c564da26eac2d12b460fc25adcb5b17792e5e22d84b883fb0f3c1e8802f03f92d565aa8331172d14862908c489b5316342c78e809b1f3be40848d2a88570c04b47800e85df5a840cc842a84ef09dc1774d8d83ba0b0a6c3c53b13e5360614a8ac09ad72b0414a8ba89abf146c7684c91acb657cc4e44b8d8dfa2e325dcc51b285d288e9e28a22829f0c9c35f87bf029e596205dd2bb019202ec648406982623fcc3ff86c5251251a435940679772055c705400180d201ac033893f2c5200026a9c71722d9354634a8e40828f051c98c4d498b1a54fc27d4d418d7a212c1c18e7096732ce4a864d2383ba314a68fc75b0a72342e4f98738939740a429c875b0b1a029c9e293bb262e442c16093d90ac6561c7bb89cb2a221d7c45d86e30de604bc0968f5524c21ae2132d54f2776442c1608264869b1d142d0851106993426425956d0c41341e29494788e431a542f54641aa4e4a321eed029193905be383872110fe210c99d86410b4205bc36986d12ae2171a1edc3db07b9340e3a48ddf018533d60cf888483af5c1c0eb4be18eb608ea5dcc17f17c128963878bb89373009451245ebab1e17aa2acc0f113710da61b485588b471c1c2d144e98afe13a21c7c6cd071d33ce01296ce99df1654b8549398b0624e24b2c4d512c933b6165800685bf039416f488b8ae64a5a13ac60d111506260c48274801b1b5c006433b8676495a674d3052cd5113e2c7844e92731b0449c42dd85ba54724f1c60f13c51a8630486a099cf010c8074cbd99ee4b4a65bd3650dd255d2654d60922b2363a431c7370602563c007461590c6226430a965e993b27ccaee4137866204da649c05523590f0e18083c2987b0a448dd4c2999be2d820dbc0c5036d30760e880468c5f) (ReplayFast.packedGroup 6 0x141c27f8e171c3a3d7470a82db050230ec365834485b7017c0328063177a37da140c05f00ca018c6fb86690cae37a471086171bc64dcc1038e0084e3062428041878576002c15980fd0312017c03280b11b8a050c6d78e1f233e38440c38497093e385a0c3c06500be143207ec18900160aec159805f030e02c40578493091e0d1c22480fd02864d4c32286af0df21c6438b8313137a42c42348270830f062400582bb05660b6c22481870502017c03191f91be614bc9fb91d5086d14be031805f030e050c6d38dfd21ee3c2c24fc507059110de868802d21fa4d1421b42818502485a224c2b3030e002c22491cb242d112615981890c4d0b6e0c4800b05760acc02f86ad05b61c6438b8343137a5a9485880fd04e2050c22442db80160aec35682db25c203f49a986451f6103f60c482b300c2017c6e580fd1b990b6e35682b305b6165c0b282b302fe1412224c46906250b6e0c4800b05760acc87b84371b4200b416d81432c2a0c4c224849f127511a6164805f0ea2386c2838db48627017c7098e0f1b56141c4c5859f13090b6e0c4800b0566018402f8dcb1b9a1d446df82db1b79062615d85ae80170acc0c4800b00c2017c031809b015e04b46dd93752456264a005c2b30312165c005816481fb1d446df400b8312235c159805f00c6002c18993f71be2589c07e87311ba6369c0878dfa801711a4005809d016232f2005c1310566062446b86c5001638fc1168d028017002c225878280171b1402e800b27a5062629782bb05664b34060822b030e06243238da123761c649ae4647aa5a3f9a313c05f00c637fc6fe87511be514be159805f00ca018c1158df68a1b388c280c7511c3d0aee15991b10b160acc030805f00c6251415d8dbb2c7636fc1988920893f0cc45b042c9926a0cc448942b385920acc0308065135a25144d084490aaa167c41a889d1d22240c237c2b725ed0ace4d6894500c2018c18d82b285930b2415dc2bb13591126030806500c6251449089a10fae4c221f9c06100c646641f989372612245a1f9d14900c201942aa43678d4206ca164c9ad010a25aca96857b128a01844d089032b06265a15dc06100c604d44a282b392424c2419882ba819f5ac406742719bda389c3218e18819f574413886c52ba21aec2c8875b00be018c0678539089227ccb0c82c9058a1bdc37882b3056a1cdcacd862925660eac99885e70bae572488786a91365033eae886bb00c2018c8ee844906ce11bc06785010d523d4c7a883f319a111beae8805f093e0012067c5910eb6055ca7c91e1019d0d9e23783a884e357442c8875b2b1e14f428689cb04e2548c1b3852f233a055c2fb452f8b22019402f806302ce06946fb8c8f27262f146f482051c010d9e3ad96c906ce04bcb4786c30de23a02138d58f0a1a272c29e952d2ba2164402f80630a5e0594002934b0c4e09c43548dfa84e31aec02f8271021636b2138c05f00c61384468893111e60a5419982708c4f019402f8e1d021636ba24fc06500be189c354849f1c39189e02f8063190e045c6fd452f8a7a0184031852f02ae14043548e471ea6045c668452f8a7a1644a7c853d2a5a4c9400b85298202072a280c06100ca1402286c6c52ba114067af8cd9022e394224fc117191d11be3ad86270c5a27ccb8887368893017c0318929118e252c4a48327052a267422f4443825e3dda15dc7d9113e46ac4cb41a9804a00b4b4d86e2817302e4a968c6a817302e45648baf192622043f481a9175e0c9c25481d10576324c43b87bf055e0c5c273821b1896316c17882950e82090215dc2bb19250d363608ac88577299405c8baf05760a5456442bb91021fa405c8a911fde2eba05cc70300aa0aec25481d1069a1c8c43a90cb2bc602e45fb8a3f008d0d36af18c668577578c6338c9311021fa443a90cb0e061b345d780551c9e0abc1158a3f259a519ca5d832d23fe0b1c36781d10d6a4384214874301660d4403e8c3c85131c0c51f8c1d2609066e0cf931a817302e44a98c9310ea432c38f92cd065a3d5c2d28c5a8173319c649887521961c0c02a871f045628fc96686c7065a4ed47ab91ff0b36169436784a903a2076c0239235180251c460440818d924d62008c71f0022020405c829e802301d4560819b00ea020400882bb14da21a438182888577184c384828910d24d9a144c59b053e0a2454b9354851315ec35e85950d0e0dfc297849f0e4621dc43f880710861124611806f0326059a0cdc075000e066c55242738de6134c26784d11c6a5b64332803083370a7c040871f0173165472440818022001c17980b9010230b4ab3827316022edca4386870a52066c43b887511021d0c425881d0f8e1fa427186e50dd25594144861c84e7001c0408c2d0022559c17986130d7a4d9c0cdc6871a0d02060cd84430022184c9b3819b07020aec37286870a4a1c9c43b884b0c3a02e444087e905e651e43a188750f8e13243748081000e0a7c03a8a9d04e65594144c1ff225d09ce1448afe8337066c0038bf0833709cc343819a84e700443099366833702e4179834d1c0d02e6008819b171e001c5c1861301721a1c9b3419b80221c7c5bc82f3000e2dfc57d8c2d1fc22dca008c19b08de0044286800700ea53d443b88752196191c2808a8504e62a1a280c82f000e0a7c36f8ae50a023d3c59345018636)))) (q (q (ReplayFast.packedGroup 6 0xb1c02fc1d1128a017c03195fd11c5017607b930501ee03040ea961900ba0ac40b490b703a24bdc966832d000a08ac43a90cb105e063c09c82470df218244de80df00c219ec002805d02d2075485b86f90c1226f438285f903a2011c8b389610b4a257a030c0052bc6018403296971dee267a06fc05d02d242dc37c8609137a17e400295e310961c7c03180df02b60de41ca8bcd00aa18740098799200a0edc4c8424785ca056a0c7d61904560ac46448169259a017454189df051a063a07bc0c10fa6001402e82472bc60a2407b8689001607540ed90b703a21f4c144884b000a017415d838f000e037c8f48379291a26f215dc7d3051220bc425806100ca243435e89130c423bdc1bc8037122d0a264a2806100c60a22123c7bf128a001402f80630952074407b95fd118903de3e980f683af1b1421489f10d61056ea00800481ef056c4a240c192fe03040eb882f0fa6018403292c1048e002c4b580f7133e2514002805d00c2018c0ea81db0d124c2400389172cc60adc115832d25ee3fcc0188131116e14b42df40f78d8e001438f805d12a607540ed8f451dca4af497780f7256e1d74977842f00ca018c2ea85d90bba442479a90071de2043c7bc40f7885e1b1c002871f01ee173c9ac424783ae578c00241d7905e0174030806503ae180c00581d1048e4b0415d88cd11aa162484e8177050e4dc403d897322e90aee0e887bf128a017c03195fc848f1efc4a2805f00c657f446841d7936a1efc4a2805f27e6238a060c0050182091c25487bf03a2075c4714289a612246a123c0052bc626d20ebc94500be018c1938246818310e443a90cb100e1f4c3df8945000a017c03186bd03ae0a2414f88f3216a503448886cf0182234419392c881831b1c11594c106360302144c00500aa201c0eb86bd11021fa43e9894500c2018c984891105120aec6bf85831e0e22c215dc945064e0ca4468831b11610a2600280550d7a21d48658879128a1bec4ba9657064e0a2446842b3a25226f2140d0c9132d0916649800483af019402f86bd262103f6a0d90e2801712a4002c9450016001416d83291386018402f819701fa230ca3d87e10f3a4b1c0a988d90aee160446a932711a103f616d80050016065c19489c300c2017c18080fd11b2335492488d10a1e234c2c080f1098e13943cf815281fb001400582db258e1e8c42394db11a5002e16d832900c2017c031829501fa002c122874102a61e843f391c281fb065c16d400b8f821f948e140058016075c0308065000a266c07e879b22923bdc4c540fd801600140eb82db133615dc49d832900c2017c15d4005928a03f416d8281064a00144e1875b1d0a16344b8400593860a04301875b03ae00140308065258220dc3ec88bd027a0b22140c1d7134103f616d81d701fa267c0eb893706521b1c4e1875b1d0a2f0c2c68961050225d207ec9c30eb60b6c005806100ca017c07e83f3126a0ca41898e850b1a25e426482b286270ca42bb806100be0c4c1ac43f38aee270c3ad806100ca017c77b883310123a142c68325127a4c3c498432580c20194266805f06520ace0cb882c81fb0acc2bb806100be0ca407e883706271e8c15dc19702a503f6030806525821b1c4e1875b1d0a2f0c2c6895a81833f9cb16400b83ae00140308065001622b445b855501fa20dc45287d90576556c4e1400b83ae270c00583250652242449b92cd065a54b406088ea801715f40eb806100ca017c00589370aaa20dc3d1819902a5002e0eb89c300c20194963819d0f361e848a483f30fce1554aad800b06a5075e0eb89448503019402f86bd0706117c404844683af0a04030806305b60ca42be92c70f361e8c8cc9309062625ac1ac892103ae26d21acc6fd12ed0d16158832b84561b1c97b92cf0ab60cb49e786b486270184031828105b64b1c3cd91992612254c49042db800a22fa140c6c713860a046dc89ac8593018403189212612251215dc00500c2018c454930911590ace4e1892b049a24ea140c75b135909c629b927a82b701840319308819f4c542d882271dca0d62002c9c3019e001207ec33301830184032855522c25932005c33311ed0016a9680fd056209c4005805d018204c41629305016a001438b87290e561cb400788d702b60a64a0281af9d0248c20adc2b1062e1d847f38ebf1b2902d6158859516de361c88593d90cd60e2c3ff83170ec23f9c05a400581fa4c140608131025a0ac40c6827100160174032805f000a056c0ab9639035e47bc3b080d304623f4c1958da11b5e0424647415ba60a0ac41628131031a017414082b302b627043ff82bb062e4a1cad2808a85770ac41188f351fa61b0c5748ee68567019402f8daf020e3772140d305056204c402e9413050214146d080b10ec21abc67f428182620ac4a0990e313823cd447f80691fce3682002c0fd018204c4158818d04e2017402f800502ae2704470828128261362140c0651c76399c0868cac818303f4158800b13264cacad292af01821d343a589c1283109c607e952d03130ac449241878e2e4ad207ec06100c603f44a289212bca1c344cb40fd935a16844cb400b830e0acc07e8dc500be01940318df70016062470891771c55062603280fd00be0acc0c482711c450626159805f00ca03f40058dc523f238440c382bb028636bc0c48e1f0592) (ReplayFast.packedGroup 6 0x12740a1923302c206520aad157003e00946628407012a0c0415781550b224ecc34f80390d3a5ae43d681e103b218a4311871b269a544487a8f2521aa43420aad157003e0094662840706021a7c34e96b90c52188c38d91210536127204ad157060202540aa81ab0f52224c0664155812a007c012915707fe101c18084b9198a1a7c3149358819b007c0128a1c812b455c1808546808718dc34f401f8086007c012871b012a455c17384632861010e00f8025019a010c94a81550199010e021815586021a7a021c0430e360abc1b582f7035221cc0bc8030819b007c0128095055e0b1417386092c79007ea9682af058e0abc00f8699012a455c175836b05c60de401281d100864da40bc83ad0b2603340ea82091aba1b3482795891d421be43ae85e90baa143c0dc85f9257a05841f08d9f077605ec3a8815482f72e6c0cb8a4c82ab2bdc97188771102212c3f4861d16aa1fec28e834f23822d92066c0430d32491445d86e30de60da4168845b02aa48d200fc0cd012a54b48ab82e718fa0a7400f862508a5007e8ab82af058e025491982eb03b2007c05080fe819b1a743158c52817b324403a8a5681470e8c85b409587fe02f4180802501461bbc38d8d29019a025416881cb176643d44ae941e812b02f418080a30e36033404a8d290a8a13c42a3817b196a17a48f5417b812a34a465a95790bd23a12066c0cd03ba18b405e830101461c6c69482e90dda009414e815505a2151427885470e9e17a450d415590c2487424683631d8503360ee862d017a0c04051871b1a5200940aa82d1019a2b5c9ac84b882ab02f418080a30e3634a417280250a8a13c42a3874f037217546cf802902f5033601282d1253e072a051c2af019a189437c80cd03b2028c49f80bd02aa0c0469481f10c5a009497d801f0a8a2f2407582d108b211740b2929f0939028e05e8155060234a406681f103b218940218025055e0bfc9c580a30df2007c94d80eb0a8a0b4422c845d02ca07ce3f981ca83e307643128043055e0e4c0f882ff2716028c85b878483e30764157893f216e1be2066c0bd060205546948043004a0abc1b59369075a05e40f8848708960b44276924522221be482086af242e247406691ca83e30abc0aa80bd0602010c1b583ad03e2078c45d81c3250d07c6157936900860dac1d6859302f2025469481d50d9a413c2a3921f1969055602182af02aa498c0aa80bd004a07c4021830103c61a7c13a41f1817a05540bc8043055e075432782af041207c4196830124ae151c3668d5d243e449480f865883e30c0492b85471e521b3401282af2dea07cc5ba8d5d084e06e432985d5203e367c0bdc3bb0ea234920bcc043004e44f40f186cd274505561578155138e4d320aac625004a18acb1e81f30cda18b40aa806b00da029493441558c4a0094315866d03b20abc7e9912b0c4a0094315963d03e602f417081dd0c5a0c04157934d0a8a03ac168899305da112c7379268817b0abc05e871b29260be40f8893f0586024c16d817902aa376c312817b23123f9216dc1f10e360094157809302f2376c5e485452906416a0bcc2af081206a205ec025055e0b6c17c82f50e325c440218d29271634dc051809d016205e490780bd005a534a16dc2db0d3a0abc17d42db855e0b6c17dc71905f645e462942db855e0b0cb0c82af22f200948bb87cf02f2586c68241799a6e36341e0809509761d3c8268d3d07ce416c2f28546817b48ec25e402980aa3932012c02902f20b6c0128365129e0abc474804307fd00961b280bd129e0abc01280172d7e568c887809f015e1f3c17f866327b6355c1d742db80520d944a782af062657e416d431380521824ad14179805200ac0bc82dbad7e02bc07f4179ad7e02f41b2894f055e1f3c17f81f1079d02f605e86112d7e08c482340bd99ee0d944a78179002e02f416d907927b65afc006924a85b702f400b83650c12180c1d996f127f505e667b82af1fa60ffa014c179005e00b4157802906de006c9d396d706e21c6416d83f123e6151216dc179055e0b6c1b8417986260c041a3803902f20c9418982e10602253c1e785450a8e1daca71434782f21f3c1e54325864a02bc1e54325862649541f8817906020f2c0588039068d08ce2c885ec82f3253c15783cb079e02bc0bc89230cbe194495f4179879602bc1898301129e15142a381790ed60a6a0bcc00506260c042a385bb0a8a0f2c23880a5221e0f3ca709255129e0abc17f865f084a07c411990b7041217d48f3901f195e012c0bc8f39007e049c05d83ef0ff235bc2538d7a862749541e79043129e0abc88d86510cbe3b5c5c892a929250b6e38c865b0d390b265f18c6c85771f6418442b394c61d9c4ee428986720aa437e870f098e16848d585110c2a3662140c42d08f5094637e86ff1615091e545819f157109160cc81971739085e50c8ba0841305a485b418f83aa07c4114942882b7056c10282111ffd056e7ee903081ef082476f40df9a2a358c3218d7a8183094445d40658d2e1a74315841680c7317c0f48b1880c31c3c844405f873657dc22291fb006e31042d78f6503565c6414e8f7e80930c9c3b3400b809a012410b4005800a002c43b828080bb0c0c0c0400b8fa60b24005805d0489002e002800b0562017452782b280171efc02f800a80bb03dc158805d0f7e)) (q (ReplayFast.packedGroup 6 0x22043f4803316be2e846c28a52818b578c14f8c5880671c0c03b82b119ee0314309829f00aa324c012887710ea220442590cb0fd20c0436392cd04564bdc51f832d067e0cf4939930523fe431c00b802d03a21b3c8f490e10c3a1ad41bc8311035600cc25984290166035c148835117410c4667b84b70e3e5a94ba34301818a0a7c64988770f7e009430980772262086cab683010e820c4410b82408623481454f8bff15550c06062829f192621dc03b93d715790bee9c48c5a818b031401282fb00722c5217dc025002601dcaf1815283e3193432587511b21054e5d08a19162e1a3486d9564818b316425481d10c06578c37d8abd14a62e8450c8e5318064e240f891ad11021fa4839407794a60ca45d04033895200cc0ed8cf70d7a0abc96692f7065a47fc3678a8302720312019c6bd0d7e1d043818c9311021fa443f884310ee1e7402a84a90c662734464964f033a4b641ab8337066a0cb414b92cb132622ec091803302a601dc29984c308ee4b7a136d677146505de1af957a818b015457190251ec216fca758b7e80730b2c14f80391759025e308802b04620af4168817728a900e618982cb053e0bec04b8311066609b4180947b018a0ca4384871f2da203a4b3c89b12a26081c14982a900710c4e165829f0666025c13683011fee0c4436790cf01d2318438f901f0a1e0074165829f095207546a4940a86230b2c13683292aca0c063f1887921820b2c14f852085ff06fc254426d853e298204bc2fb06660b2c14f87090e4647dc9d8887511021b3c3e387e9012e0d44a0389ff065259e452f409794c209b4242833328f605c406286d5009b1f7441d8043012e013416942fb85960a7c19986390e121c7cb688a610652065c96c403995aa23c456384850daa05c441d803885f3017c01242f78c1200341ba831126ad0bd61129621242d0bb619088e685331b0c34893e9053207de1cf81312b4a3f9c91581f685cf03c480e42e38026009402d8ae1068634c2170c19727d65024a3d426b8bf60ce4154870b03d219fc4db8ac70f921f3445c885b0a06192a064c9f30e7901fe1998b6c80f301e403f9663056e4f4497b91d302621ffa04ac26b01920252002c519000901760f4805c85b744ec737893280db01ac036928685a30af490842c3911642b460f42b9971e55448f684e2856717ec33f865c84c70744131409982a2042404c8126843b15dc42f41f18cf2480443d41cf934a45fa06fcd0d01bd065676481798c7a41c20b7c72f0e6235ca0adc75b13e62b3a0aac601140e19ba0a4c3032025050e84085c11f25024e0ad8b2e805304d463f858b0f7500060008bd90049000604986010e36015438f84a9004a0abcaf181d90bb61a44014854301b63ae4000841b006248cc3c8409381260cb4300871b00aa0094348802905c2583c3374093abc612a40a480250d224e242ed81d9055e180438d934d0286024cb838f2481270abc38f969912de48f440c92cb063225343f680eb0125052601286912712176c0ec82af0c021c6c35d88cf27d22a2499f8f2500624a7410e80eb132612aa0a1c2af269a00949c485db03b2180438d85912e2a4ecc0758f252d022f520a0c2af031e082206ec8db00ea269a002c00502dd033600280dc817f001405f40a1800a461204bc005282902560028776808700143c04039800a1dfa014c6910d865c1c15c82c4804b004c00fc039012a455c180801f004a0abc1ff8029008606e418f924f03c207649a68601012e1d3c2f48cab01ce03fc2a280a109a24f6a04bc58d0a89010e8ab83010d861a7c012801f012a0ffc01486c30e9a1d2435d9157060200e402181d10a1e0c7c13a85e706820eac06683db2572123480f80972c7a39ac37985f9013a0a3414393ed097a0f04965844f02f2206486f87732c15025e1738cb48053455c1ff8039012a0c0400f80250a8a163427c84d109a6050434d8029063e07540ed8edb0372445c04b83c0828307840ec90e3222e1a7404b89151fe100a60ca80390a1e455c18080950052050439388771096007c2a280370b1a0ffc012869b063e3c842e981b907b635dc1a08659196a050c0b080fb029227440aa834f142631bc50a41958072455c18080950052007c2a2858d09f2134c268804307fe00940e74141803e025401c9157060215142c684f909a61344014804307fe00940ca81f10282073e67b81cf21c60cb434d8f210cb107c62c684f90de61a7414e9719130e3c840bc8f80832b13e40ea81db1ab505068ab8301003e00e42a2803718d602542c684f909a6134402183ff004a0abcacd8a95028228e40ca87f30f563aac4c44195a90a23040a490e30565010e377804282f35c6480f81559d16044c69740cd8cda1bcc021d3ed0a8900e68ab801f0602025401c80431aaa47d45e44043a2ae0c04aed801f004a33148ab83010d3e455c0218039003e00946628407012a0c04314815521ea0f9c0bc80cc808700e400f8025198a101c04a91570602010c34f86292bf643d45e480cd1aaa05e60898ea68073007c0128cc5080e02548ab8301007247d4aed869f0c5243d45e4860482ab3314203869f180e1eb431490f502aa5c6429a860482ab406c693403987b2007c0128cc5080e02548ab8301055e576c0aa858f0d3e00e434e87ad03c207643148623117a1c6c87a96491e4a) (q (ReplayFast.packedGroup 6 0x9be0098ee7249634da123c1532e0e5004af184a903c2429c1624241852a2a9210bc4a90f0e40820b7d4b52489056e37b820882a71c7c1818013203e016c34f8d3c82530ccc512960d0abd032681f948307ca0ff469a40b597a24a3a03bc8ef0025003e5d08077001e3162032c7170eb6218a007c065016a048400783dd01920ccc38782f30d1e04a40a98ab88253120ca8b4121ab1e056a05ac0b5162e316c1998065024202d400781e902522af410b829d144a1b3c42286030d861acc7ec95d12b4a3f9c9158c55033e3db2094c0650242003c05a8bc10d9639046a882c90e66004c64e805b184e14ac688412180ee3162064c0b5162d01de03b80b5aa5a019203bcb17025201dc090833305961bf4309800f053a085c06480b50686074ca578fbb0ade5c7205ac0c9064e01dc10b81290242019419982cb0dfa003ca58832706a21f843df856f056233dc9f9806f1c0a34fc72a80b5058d04a603b8abd0dfa019403b800f02520484199951704f652bc613859b0fc20bcc78a884b2b16004a094c1af1ca9032655e8077801e019419980771806032462a816f0252309c0cf8385187d05be007806505960ccc03b8c03019231545af8343064205bc12282f3184e0a2461f416f801e004c34588fd0026019402d853102de34c2064c5970eb643fa03bc43900ee15ec032800f1a7e31541228b2480ef003c165806500ee165461f824529f6004c4f9947480ef01dc00783330e1e0b2c613838301920c840a78b5e80ef003c03283330cf21a2c03b80130482091629d8cef09a6561a120c0650e2e5a3c62a8c27187e46ac9998888835f3c9c4f941538b762ac490982470a364ce2090c6bf1579031603c866680cb0314301970700ca31740078ba1162e048455e832704f628943f186cf10f212a40a9967b235a44a40ec80130cf250d462d829924025c8a062c06518ba003c5d08c59162e1a24384872310ee21d444087d321961f1c3f4940d1d2209ec2428abd029e2d7c73490b50f7a5992032cc5d035e0194af18c5880cb31742548217157a317464988810fd221dc3df81d100ca2e848e096eb064e0cb4180824104364b2c5af4065835e085c55e8025001e0a7462e8c9311021fa436290eb26b24f94ac684b1045a091419688ff018a180c900938921c649f41378065246617a472e4245add62e820d7c1af048a074c55e424598ba01546498877035e003c0e895e1048909c62568270848b07440078c03055e0094aa78d41184d06be3098c5d192621dc4258055001e009412285fb234e18740d786bb0a120de42dc9358848b0abc0078c5d192621dc02a89a318b61c6c30486f9035e1b1c0a08c271a82300c2cb9359010a00340b382f521d906be5d088810fd221dc3df8217157a470435f96eb064e54d45af41a98c061b0c1e693710bbe12aa090d5e318b9023e8d688770fa64ef40478308823f180c361925d2cf60f3454497012595047615b93d1062e3cdc18c4111a3d203ac0b240d78d2a1c64b47408f8d9e19f2019c383294613a2007c03301ae003c529808f2b1e09140d5829d042e16bc2418f7e811f023c62c8c5b022200cc55e8b170f6e2e8203bc67f18b500ce5d081110066035c03b8a53162e065c84d824d09050446a9680d68067023c62c80d72a5a00cc516807718aa294c6018b1706b21fa47fb8ba08067035c3ad80330b1a3a12019c1110cf200cc03b8c0318b6241c613411181ae003cb4786ef1b16003c06b853d00661d6c08891651bf25a3c3a786f1011e06bc01781f9051e0b1a088c00f01ae5a3c378853d0eb64594019808f0b1a05a408885e3035e00b42944111883a107c6ca83c5076100ce06b800f2b1e28b4601800f01ae563c03b83590fd231545d086bd0dfa035c38b8a531fee400c7ea8b17065a0f0c5af400f8066009400783032c320b8a064c6fd0d7a0d64877932f222a1da43738a54801f003c0128013011e03245288b15173e30940cb805b0a5603c4090954728f5032600780250026016c0648a0f171e2bac1c0852b01e213ac411878f023a03e45c940c98026003c02d80250192279c4f28b09032e0e042958d9a819303240cb8a5281930ccc009800f00b601dc1a987e30f16032451e852b023e03e452340c9801e004c064852b0a3e305a064c07706660d4c3f1878b0026003c02d8121023e03c407c8c16801f003c009829d042e0becafa400f8622023c007802500262bdc38b913703560bec39d85af0352120c69d400f8622023c00781ab1c1609343ad858d0a72486465f400f804a04440d480c90eb6003c0098103220a13046ea41a99b0e040415a81a927f504462b68d8702210c46012808f0d3227cc38b8d1f0356345a17dc025001d023e0478795011e035c6918a53184e30fc58b82e11741035e0198c5c811f00cc62e808f22ba023c814807714a60c046138549187d023e06b8d4f01ae009414e8abd1806294c58b8ba114320c040388333295e31e4639808f0685035e5d08abd0066009462e86c9162e545c5e18482818b2d7455d8ba3173d00ce06b8311018a00cc5af831f053e2c5c62c967105f50c7e5af8abd192622043f48ba317410c4e84f930b0ab90c466a783110952074406286fb00ee48f46bf829f18b22af46018a530d86180c5e54311818a0c06b9e8abc81af031403b8013004a054a062c0c51926) (ReplayFast.packedGroup 6 0x14dc64982b710ee212c163822122150b567da923c82df09940b782d485ff0a3c026416f899e163414f8613095207440b7871b192621dc4258055009a02e45398de085ab0994309801505fe44c2134c37906fe595c0098cc7001d099613282690d7e0a7c6498877011e1beca29885e84d30a7c02a8c9310ee023c30995a9167e09a46c189cd1a362a72134caad2c150996132829f192622043f4826905aa16044ed42d5971e0e044e74269853e324c44087e9011e0b541348b8f0703052c83942d5853e0154aea8d7e84d3324c43b881d24a5099614f8c9310ee023c02684b127ae0a7c6498877109601548e793e706f244d2129d2812cae2a820bbc5732479023ea308253011e05dc548408f8e86023c15791b9234d05de3a1808f00aa324c43b81772a1634241bc82af1a8255ec425871b058e1d0c30981d10dc6501430d85f9102e33fa129c08f192621dc42582af00aa05dc3a186130e3e576c0e886e3280a469c30d80b90bf21c6c37c84d900f600a2047c71f06065864047945882ef1d143a18613009a0a3c129801100ea01546498877109620bc0bb954f04d2165413281d1297e4b7466b955709da003c16a86e303c65c54acd93311382048c09691ef232e154cb0887f90b3e2a8216ac00f192621dc41780550e8a006445d920f038654444998123065a155c210960f0d71094e381804d0c2614dc00a8689262e094a00ac04d0a6e352400a81e30951094e02687430c26006439188771096099425488bb22622062120c3790d12184c59582411f6a094c16a90db071d0b560268b8f125a37846bf837d099e2902129cb2b00ea2a845428a790b7a43e42e093b084832cac34486131f6a2e0c120838f0eca137c903408f8d12184c165870919da054c14f83810e4621dc440884b0fd2023c1918fb50c42094c16a838316562e0c1c7c24106a10b56a8d814b06a22e3a129c2cb11ba0e0cb09408f8e121a24165829f0022184c39188771096054c1c08ced27360df41c786130d121c2467682cb02a61c8c43b884b10ea1f1c1c086c7072a0b540f4808f04a61882047c7432d4e1af40478c12872b1b9c15496a70c35094e1bc86130e3e1a243848ced0596054c008829f0b221c8c43b884b10ea1f1c1c086c727360df41ca81d503b60d0c1818f1b058a00b430782a71cb20b5433a8253179d0eae30985f90c125b5430d439585960d0c1ca83031f890e56165838f91ba584c1c2c6bd2e850e0634482cb053e33b40e8954f07022374646961287031c7c16581d12b260a9c384872310ea1f1c1a182d503ca5004b1a437d8a6e029a0fbc38d0c065c1c36181d921c65c4c1e681f717ad09be2ca828f27b249ec017861104dd0dc619692cf15b50dbe6148ba486d7144c0094369851e088a1b3c3271ab254f21b2d2852299088e012959e8077009401d411b81e24fac28b811a819f162c09a931509ce4df43b78223019e16ac87695bf27a10d8e015932c86b3512c007425f826208ac1b381b30d6a097c304969e814f442c05395870ebe3efca7292f2869f13242bc843e85ef1b3c17b400592ce00146054347a9764b9200fc3d5003d0d060ea94bc8673101c20b8012866f0a3c1794325888a013218fc33f057d0c06ac78c4a809b009402642f58dfa4c8214cc2f502f60a3c18f829906020c9214cc6132cfe0a6218fc17b22a606aca96967f047602a217ac17b16c20bd42c784b1051e0c7c72b91df0fe6382c90c91130d8a3b345f6431f8eb62daa17ac007192621dc40e828f066d05ee147817b05ea0c7c5b58c9310ee207419bcb5114064fac5ab431f85ea0a3c18f8325096217bc0c98bb12c121f8461c8a67103a4fac6274325985a29746238a3b17550c7e0bd8c9311021fa417a828f060212c42f78193063e58245cc431f8bde064c64988810fd221dc40e9609171e4fac50b4301992622043f48875219621dc40e805501b630b418093eb14224eac188c5a9001d0c065248d8517290bd6a96817b8c260a7c0bd800f0b122ed41a182991e2a06ac11d82f511263b2c0858f8e85eb184c14f817b001e16245da82991e2a08ec0d583431126398214cc3430606239477f903902163a320bdc17b06860a6478a81ab0476224c7c8417b8a960a3c1a1817b1e2a30b40d59025047603c474d88a11cc105ee1a1830311ca05ec7c190391d1a3834ada42b58356295c0748f7e85330d0c18188e520750a3e793859317fe1d748f5426f837e0f32123d4731c7903262c4800e809b054c0dc80c9048e1c7c009869d095251cc31c95e3053a1c7c31594990e061c8c43a888121961f1c3f4826f051e0a4c14a829714ea276c1998e91281a51ec24286d502e20132147c62b06064032137c7030e4621e4af184a903c25c1c0ec90b70df62a4c50b8bd329b22e0a123c1b90192054c25481d903c2074436186032e0e578c38f86fb1dce261cb21837921c61c0c39188752196091c5c18a9306fa285c2ca97132b7606a2123c60303c2076485b8ee72b8a1be414e8247052a0522123ca75281a1b3cb3d8e7d2d5a4e520dcc68d00250326123940102a612a438f828f01920a6434e40c983c21b0c0098ee704de492c0dc80c88533054c147940109521b0c009862b28e60a640dc8d0e8533054c25494730c56500403b428f82a6091ca0084a903c21c7c00984b904de18ac34e947311dd))))) (q (q (q (ReplayFast.packedGroup 6 0x324c43b8bbb11021fa48e0887521963b4c00496090d9e46f414881930b361f4c363813706620c84381881d0df607bc00784c90e4a1534296943901e603bc1bd80a082fb57b41c240cf800e2fc40038c93001205f40c482b7019e003c69f82f1183d033e72780ce831355cc6498877055e001cb5a884b00aa06248dc933c8313324c37d88790376003c0038c37055e00240b4939b031233cc9ce818f0f5d06261578c9310ee212c02a800903a207541d58f250e3630da0bec0072d6a324c43b884b10f2015400486fb0952074430d933d0bf205f40ed81d5031206ec53b885f001e30b42c18a4312ca22cc534418992f605f602a80072d6a324c43b884b0952074430d85f9267a00240ed81d501721c6c9f7813c812b0ca444087e910fe210c292819d1e0a17341a9835708ee05f404a40a1992622043f48875219647045dd8ed3055a0a5c14984850b4e02820bdc19d26010376366846b2d261192003c04d051e00240038c9310ee212c02a86cd0e3e4f9406e817b03120894115818b06f206c42108429085e114422a90ff0eba48dc0e18221a1da059a0e1c00f009a0a3c0038c9310ea432c43b882f103a1f4c425805500121b3415c876d038617ec09b8b4e838718643a082c30b4a307a0d8c0090d9a001c1578c9310ee212c02a86b10bf246e430e418b8c261a5c0d895cd0316163c258922283170a3c0d580db0a86062c7d482990b5e5a8c85441b1851e5a940e141898d9a184c34b8189051e5c5c03986b50bf206c40e1c1c30eba150c2268414838712c420c41b18d9a0de422a926f0c3905ee36686130d2e0624147884b2d3e4e940bd922727ee485c0e896fb0a8612c420c837908aa18742fc928682f71b34b4f828f0c261a5c0c483412bde4e9411286ab0d5a487420e854302f6114a0c4c28f06ea3fcc1c481770a862d6a06ec0090d9a4f94026828f000e0abc38d86090df2063c05e80dd002e006c26c40dd8012013400382af0d9a4f9438d86090df2063c06e858f02ee00c407592f71c660024304804d09621b349f2871f051e0abc38d86f9031e02f4aed817b084207446498875219621dc40e87d3109601540c483790362093c03986cf001e324c43b882f239e0b0c2d28dd923fd062630e8a2b057204dcb9b417b8d9a4a1c127910882ef12c42c7842d1949037600382af0e36182437c80090d9a1c7c9ac80dd259a06cc18f92f681bb0024366871f26b2013400382af27ca1c6c30486f9031e02f42d7828f001e13146498543069605ea05ed1af1e49023e114877880eb1bb42a040578b26533200fc565001d002602b800900ea16ec0c482af0d7e0374026828f0386007c04780bd16a205dc110800e83cf1d8c00741c3801201d40f3800f0386015c06e801f009a0abc110c28f0e3a3144766877b058d079e0e18057011e184c17f83948387002403a85bb0311015e00480750b76001c0c44009803e023c38f86fb009a088400485bb0022324c43b888114ee1fa402b81e7051e0bcc42f8fd50d764d64aea4057801216ec344804d011e184cb2a81c3066e35fa004ca9300ae2b040c4808f04421a24026828f155e001c296800902ee0c42110c01f14fd08762ca971f2e3a0b1a0e1c08f002201d45468c93150a29dc43b418980ae06240e18c9311021fa443b8689055e08745c78d4117050876344801f043a3504b95421dae522d0a0f3ca7906620e3a0e1c01f0c2601340cdd3c506f90626344871f0c26054c90d91010012023c37d885f003e0d0c30981892e26066c14e871f0606054c805903d276247dc2cd86cf0202011477f84ff0a0e416420590348337591c46e40098c263ed435d801f0c26001cb34965527ca01345dd84b100121b3cb158ce880af015c06ec29f011e184c0268265002a0a3c29b8019095222ec0e881c301ba079c35e819a83cf324c43b884b00aa1bec310837926520874007419b803e1aec35f964f0d6629e43678bba81bb0134132828f0c26037435e826c81bb1bec047829f00aa324c43c887710960994026828f01ba12a40e8801f0c4209a4120833113e903764e4964f141209a49f340bd99262d2c4404057853e015400f808f0c2601d45468b61017a449a00fc05700ea007c179819b01ba27542c182ff154103763098057002201d400f819b01ba0bcc3a08c9310f2023c37d81e7001e0bfc129419b85e615ec2b8857d001e38a40f382ff1399007e02b8011192622043f4887f108601543098075011e088435e819b04f25754b2a88df2a1e14cc8b592df20aa11dc0be801f012909e602b80751581066e02b8075158208841bf800f00ae00447278c9310fe210c43b882f00aa14cc0cd964f0b2e44cc98d859f26f6126c0c98901065a09e45c7419b8a66066a1bfc0570022015404789ab1946594c97f964e8443015c0088055011e35fa0c4c007159a1c241bf416f960a35e45fc40578d1205bc0478cf70312324c15b88770702003c02b93d72721015e0b7822119ee06241c0800f192621d48658877105e0adc2b9857517e2307c026958d0d8a16442d29167065a264c18b8123025a08c41178ef7096e108402b846a872b59540bb8b8e870304d46519191067a4f1a0c4c16f04421c0c0c4837f8e4621e430980071f6a023c37d800f2cae46d42b98bf0844305bc38f861304422f6c0a9422185fe184c7da816f009a) (ReplayFast.packedGroup 6 0x12a400481d9072e07442ae806f010e027484f96230436003c43b87bf239e21941788045047e2ad203ac00f0e06001c0b7405d8d8a0a7402684b127ca00e4649887521960abc000871f0a82085c2178075226a1bcc3088697023255bc22940478d8a4f94026828f087200e46498875219621dc1ea80070df6011c10b8ac518c226c45308c332e060254b2a4047801e01341478007008e180c63080bd14c1011e00786c5009a0a3c01c8007008e0174210847b18c202f607e8c3280bb003c6498877105e017461684831115017602a80fd0b46307a023d129148a2f1c52d40398072578c000805d159200e4af1800100ba12a40e880bd175e180c3618001025209ec1a687e3182621e402391ac817b000459040a395920a545d7405d80720004422871f00ba028c01c95e314ea02ee14a8af2814712a40e880a3225222043f489ed20e62bca051c683217101b6003822b05624b3418e89df065a04e461d93b0802b12448e48be880030004003801505060054ad740578c125ab40fa86d900e500e60038039163d0056157801480531b1432a817724c9005638d80010c12001c036801500520bcc9ef94c88053015c000806d1f6a0054003871b00aa023c30486f9098a0b540db8a7b0372003c0149304811f001c53e818a802b0004003805700da3ed4304871b0df2324c43e87b510ee015437d80e9011e4c1405d81d10dc650143a4821303ca028c67b804d0e360e0426c894d002a0cf419f823113a60694808408f800e01347da8c9310ee015437d8a7b10be023c0cd8b4102a62e640b68b8e811f001c04793df092102ee933800700ae0004036804d1f6a182438d86f9192621dc37d93050dc6501404180a394fa023c9ef849110bd023e0038a7d17d20b52041c38109b214dc137406d809a0a3c36280570c121c6c37c8c9310ea432c000808302ee023c367806d1145023e3049357230232c426c86e301ce4c1416d406d8b36013404184b10b1e0004003860900da1c6c37c91ff065a31242d2800f085e44d42b483991dca3a8423f40838002001c64988752196182404185b50d9e471445140838d8a015c00080070e3e16bc61d829d26b20ad202bc6090e361be4649887d0f6a0154000871f0d8e346405d800d011e134c14784d100261a7c3fa94e304ea19b40f289df0146020c02b8d6522be1ab412d81d100b60852047c1bb0176000402680070b1e346436386090e361be40bb8655011e003c26c80eb017a4bdc5308c49175a0c2c5b340bd9a320214088408f811e02f205dc0bb000205020b6c98d1701050668c86090e361be40038141031e2d3205dc2c70d8e02ec3ed86d70c121c6c37c818f08f208940dd8d1900023cd40b68591044105b6304871b0d8e000405d87db0d9e06cc0038b6714c22eb43818c108177182438d86f90d8e063c23c82250002001c026800f1a3205044c783d5037616ec2628c9310fa1ed443b882f00aa18e438f84211b62584487b86ad0f8a155c26c809f0f2e19dc1639157024648cc15183c903ca074479a921f04264ae453080bb1b82371c6e18bad032e05b464041b38df2474c0d981e12c2106ee36386090e361be42628c93000206ec179818f038507860d9822b1e75063e304871b0df2135c68c818f02d24e720e1c875219621dc4178007001e30ec2a8842112fa1f6a0ddcd190c121c6c0a086f88373324c003859f25e229ea0dbc001000e520455f400180125c1c361804d151249dc000871f2ad506c62f98012831752e46bf41898ac601320bec007175905be530936f186505ae5d68153800e0c846bf963f186504de0038b6681fb1494971887f108621dc417881d223d033eb89970701f9011ea1a83970371004612782c68013078425440078012001c02380110de61bdc26884cf09521b1c0ea80cf079900de26784d10de61b1c71b82728023011c309871f006e054c90d801081431b1c12e895904c100de8ab804701421af402a8c9310ee212c02681370952074431083791bc206ac30d85fd0bfe17e499e83d5055e21d441290cb059600dc27b93e1001e143c37c871b05d2229c62584811eea539c13b8f5a826f1654a5f954e81df34dc00940cf80d6082205bd34f23d102860508007170502860508007008e00248d688751102432c3f480cf066247dc36791bd016e4704148960903263b4c2cd8d851bde28c45fa81ef2756003a05bd1c10522013429b80b71a91033e0c480a1000e011c00480cf2cc60cb48fb86cf25a21bcc0778bf9276a302a077c58d09ea14dc02640cf8012053c14f40a1800e011c309871f00aa054c008853706064f0c0b740478d12011c050829f0012001c11a8703160a259c5c18723066621dc43a888123ee4ec43e987c70fd212140a78b432c0e5994b0490b5238205ac0db404781420a7c004814f0e3e011c34487030e4621dc425817c808f033c05088dd0d1202845c783210df646b443b8875110221e43e990cb0fd206ec1a8800f05220a7c00486c70e0604dc76980470b36098a067cb510d123232050c055019e323405080cf01de06260038b4281df1c0c00486c7192621d48658877105e0adcb31822b25ee0cb409191ff15c61b3c2cd91bd0d6a1084960800f065604e425481db1285028638f80cf192621dc425805502fa033c64988810fd2001c5c189670142361451b40a1800e)) (q (ReplayFast.packedGroup 6 0x319a004c00700160cc47348009163d002e01c81368013000438f86972da222043f48039000e2d9cb0481930cb2455a002c009000a001c58f80090002001c63380090072001cb388b66801301d4b83800500721c7c6e4830324f9001600480051f6a017402a8039000e29ec16a816b16810016003800900021c7c34b805d192622043f4887d0f6a015401c8005028a10e4362804d21d60f5453d829d01d24d6400585bb096240b4a0590310bd217547c09033018e11dc251880f102a02fc3d281a1066a0d42004c001095200e403a8af9001e372400284ab08421b0c30181ed2e0e01746498877105e1c7c02682af00120764a6990e319160e5c84f829d24665a943ae806d096224cc20b80ed0bd2048c960814b1cb901d601c800109521b0c3018005001201d40d4802f005a427c05690d1013a022ca88815f0b2258e203ac039095212acb838005086a5c4c871405d80ba001400b859500720134aa7828f2d06566a02ec0050b2a324c43e87b500aa0004003871f00ba1a5c14e80e9009a553c14781d1241e544410c8ea10131017619280048073001402680392e0e1b0c30184a900ea164400481d900ba0a041cb81d7096a0474add405d8072013425480051ad25c1c03a81d90b22017417e923880bb001401c8d69064a180c36180010df650d48d6887710f220bc02e809f1832108403c8123026a003c9609709171e2fc42ba96570aae0c9ca564079807200146b4807509521644b8a405d807200140268d692e0e12a403a80090b221b0c0458e0521c6506c08f822f00ba12dc87a93c880bb00e40028d69095201d42c897150e3e001401c8d692e0e013425480750b2200240458e0521c6506c08f822f001e1b0c4f18001286a46b443a90cb03b20174301905d025a4d2405984311cfa0ddca3786cf053624cc1818181179e10f4a738afc80eb001401c970700f2003c03a86c3009a12a4287826f218501e601c84a9000a35a403d80ce80eb001401c92e310ee207403a8c9b05620c946168875219621e404094b280eb001401c92e310ea432c192807900ea30b4040c421293e39f203cc0390cc200040028d6925c621dc40e805d0d860134254860320ba0f5400380790eda10841bc803d08f639f47a68c1910c24874238808b2dba110421d8e031bd6081411b40758a961c7c00280390c061b0c0008087011e020403a408f811e0012043c005010e023e09880050072013425486c3056219840ec832510ce30b4a9791ac810f152c01c84a9000a35a430186c3000205840af85970b2a00fc0458c2d013e264c732832d286a4dea03cc54b0e3e001401c8d690952180c36180010eda0de4a1a91ad10ee20bc96081230eba235c03c815f007e022c04d809f056258644c98c1926560b946d0407991ae1b0c3018075856258644c9962f05ca47bc86b86f880bb00e40028d69053900e602e829d000e000438f96d10d2e017401c80e90291017601c814f000900e60028001056e393c03a803900021c7c34b8055000e017203ac0010e3e1a5c02a80070d8e0176074829d20264f2c093404787ea0b1a01cc31b0456031403c92f7297646ec09896232d3e069c94986a1045a58b200aca35001d001600280152bc6219403a4005810e00e400a86c30c06578c02384a903b25c1c0028009009a547c64988810fd221dc40e8879055e1bec3a0890f2e12023ca86805d065a0bc428a945b1326003c1bc80b502723962047c0010072005436186032bc6011c0f6890f0e86021c14e8c9311021fa4157808f06a20d5c196894d1e3a0baca21408f808e0054af19707001212a40ec804d000a547cb8489db1a360112043c039002a578c0238c9311021fa4043890f2dfa2e8cb04819713b5021e00a95e3103201d600a97070012011c25481d9009a0014a8f947c80db02b49708f42800b001402380152bc600e402a8ff910ca35fa002c001002a00e402395e3192621fc421887900aa01341ea86fb0e82243c02e806d0d820014609406d93b605ec560405d956a2fe45e98a4a802b0054023803900aa324c44087e9000e52e443a90cb00ba0abc0b486c727461c7c3ae874f00da35fc906870300ea0d149cc4075800e52e402a800f26f60cb4b31808680db12a40ea800713fe1c0c1a2813d0b321bb40364015800e00e464988770df6005403a808f14fa217a047c0010072023c67b871f0d2e011c157804d0d8e0624b31822b067a0cfcb1184b70dda183c4c79717083101d60478cf7008e00e415780010d763ed40b481892cc608ac19e96230d42476403a408f800e2d9c5308c491a3a2eb200ac047009a001c00a4087800e324c43f884314ae541c61d85c906dd0176003808f06be18cc5518a3329422e02023c04d051e10e401c8c9307aa001c02395e300ba31844d88a61186602545d6405d8e060134147804700020d0438f95e30d2e001c36293e50caa436402e816f001d01762c784b1085e3b942b285d52b6d011e36293e50072324c43a90cb0002001c023805d042e319a02ec001008e00e405c8a010df6324c43b804d051e0174179885f001e021c0038c312c6603f452f4087801e013414782f3192621dc417800108f610846258481215901760008039008e02e4026828f0d8a017403a8603095200240ec83970625011e362804d051e00e464982af0002011c02e80750c06) (q (ReplayFast.packedGroup 6 0x19e403f87170e2a0074058848d000619c200ec01b03ce039410785950cf201fc38b9137003a09bc30593fd06c61174752426f80360394107867900fe1c5c33695410ce5083e03f801b0e2e007433c86f329d2001c85b87490e2a224413a866d0ce65ab4246828b24d1079e0728679003601fc38b9137003a079c147840d0802354c75f8749041e1bcc00390b70cda19cc44882752d5a1234934420f83ce006c03f80e50e2e0e2c00e86090f09079e0f3848b0cf2006c03f8717226e13042db41e78e2a19e400d807f0e2e44dc0d581e70cf2006c03f8717226e224a0f3c20f03ce224413782d505263e6c2a78f4085ab333c2a78cea841f1c5433c801b00fe1c5c89b84b922462e5c26080e5041e5b04015833b112649e43988f850526338a137ccf105263e82107c679003601fc38b91370982425c4a892a70329039633c801b00fe1c5c89b839d2089006e00d839d05a9006e072839b004a083c33c83030035087e0158cee81cb407c10780e5003a158a072c28f016a100420681e100fe126c1bc919d0016074c10f80e50129087e33c893900e220343e18e3905220844642920f1905083e16e901f043e01fc24d801d0cf20a3c206839d07161004a9b8ebf2b3212fcb7b8081035203f4137860905d61bbc26990b7110619ccb608275012a336c47d820f08f90bae2ce84cd23d22ee401c426f800e1034137421f80fe19e4244821f0e361e5a174c081215e03f210fc07f091219e424689410ce202c466d82c6832b089400f40ef873a468a072c01d0cf249ecaa7821f04ea412200dc01b01dd01fe03f80e507365b4206ac51b0b420ccc65b407f80fe0b7406a827904ee319a06ac07f05ba035416585b30cf20a3ca9b8ebf243a0d241748c67175a0ccc0fd819485d30b2ca9b8ebf06920b2c94981fb0cfe22ac1998bae85bb0e6cb0240d581aa01fc13c828f081a0e6c33f95372a7231246308bad0a36067c95391c51f4d0356590807f0cf2312c06a853b0049035638c873b18c62ebc0cf851b110a2da416e80d501250b8e003826f844a13d203fc26f081a0e6c17196d100fe0ba433f8bae85d301fc1748329051e272c33f8a6485d301fc19986fd0cf25a3c380875b051e163433f96d51826272c842858314c901fe3ad828f0b1a303c6248bad13960ccc98e8a610d760ca42e286dd00fd0b8e137839b05b719e4b68968f0e322c8413dc67f163d09be33c80e513e62fca072c2790341006e33c8bf30bce397c13c81a104de005c00d81010e360392137c67917e600742f38e5f04f2068438a826f05b6163472f8ea104f60d8cb5c80fe85b70e84204958081cb179c33c8bf31cbe3a8438a84ed04de039416ac3a7203d03962f3801d0062039437c86010b8609ee22e8aef02be0252137c02b04ea0402077c0ef04de34e41498715209509be077826f04f61c5469a40ef81de34f416a905b05321c5482642d59a7a0b6cb9940efa0ae34f4139829b20b64134ad182d50ba64ac407742d59a7a0b5416d88f51f1241342f3829b20ad0b5616a8f8905b7044c74b42d5a0be41442f085e905aa13b400f8e970a9e04247ac89e11e110b562a28a290e6d0ae60c28962816715c42ba80b2856b032412e8262855f0f541c342ad87aa1292151c3d50779004e1eb8012853f0f7c009429b87c6004a14cc3e700250a4e1f4801285070fdc009427b87ca004a02dc05b002509e6342801284ef1a2c009427387f2004a137c3fd002509b628f801284d30edc00942658a961362007c567001d098e2b4800e84c315ac007425d885e003a12dc433001d094e21a800e848316ac007423f8b5a003a09cc139001d04d609a800e846f1354007422f89ae003a116c58b001d08962c3800e8443161400740a7a606029a0cdc05f033500ce35e803284330c848a342178a6e35220ccc5110331017e814805e837715c42e541998af22aca04ec025026d022e79f87e120e501ee045809d00f60a3c01281ba813b0da403d408b816a160c04a407b809a160404a40558026015403d80bf013a0ca40a0909a80ab148c02a819901160ca4782819d22c5066629184db05e61c3c0cc933880ab148c26d82f300aa1c3c0a09338842b517428384fd1dd1080e7b58cb5042a044c0838cb9040632ea10acc9f041e38b2109cdd5002508267c0967d1eda18fc62541b1a46206c20f7c27f1c4907b62879528826704cc00741bb860606ea000c00106cd07860008c688387000417c41bb80020b8a02fc00100bd06e60008b62836f00045f341a980022ff20d0c00118d5063e00091fc8317000450241898002428a0bec0011d8d05ee000966682ef0004804416f80022b4a0b6c00117f505ae0008d5882d3000454a4153800252520a4c0012e3105060008f64827b0004553413780022b82094c0011301047e00094d0823300044b641118002271207ec001189d039e0008b58819f000462340c580022cda05fc001175502f60008bb0817300045c240b580023052059c001181902760008a5c812b0004533408f80022772045c00115e9021e0008ac281030004632407b80022c7203cc001168901d60008a8080db00045b5405d80022d4a02ac00113dd01360008c3880730004591400b80022b2a004d5bd001d001e267800e800b0adc37c4001800a578c000800702f9000600096d32359001e0048001000e) (ReplayFast.packedGroup 6 0x4e07e804d22721aec040801304ba39f43678017007f097473e86030d6e0a1c0648635017e11b49b8803d801203ea011c25d08f5004e06d8081009a03f4263861308721d0435d859d00264e241cb81a10e22008c0ef850b077200f4a2d881b22921544210847a807b1674263803f107e20744178e8f0aa200f42118803055d00fe2e485c7018e0ab440988110fde20041578f47007a2b62011c59d098e209c414881d105e21047478de7028e0252009c08101fa167406d804d0c061d0435d853f00460de4b8782470d3a02c441e85c7002600fa011c08101fa1674a2d881b0162008a01fc11f059a426200bc3790331001600b91bb0456567ca5d9663065a0adc97b94670d8e0304039803f05ca43f40d393a1057e001430486972da2196201fd1572b3d005eacf91572b3e0adc97b822b29761b1c9f28073007e005c0168139012e022404f81a2812f1b1c9f2959f007e00b415b92f701d6005cb31822b00e601f49e884290d6a1b3c36393e523d20cb407081a0807f08ac039803f012e3fcc7d2403f856e08acb3182e50d8e06cc3ff803f068d038604a80bd0652065c52c40c185624c1a05fc0c904ba119205cc00b2ac602f2041d6db1af901fe01582bd038206fc64496c080bb04a408c4059833e0cc49b5402383421c441349144801f003c3a680090b2a16442cb822d00461af40f097070c0605ec02680bd00da02040ee9585077e0cc44658229060e0de4012852712ae00e2011c5970169003e11685970b221654011805900ba003c5c780b900fe02fa02ec05900461644116874d001216542cb807916c2017403fc6ff0a4e0d3a007c33100b2008c1168595001e1bfc026400f8ade4654626856f110e432c8ca86e1001d01662c8811f0459008e3a6800902ed003e2b7874d21d21d6436796ec801b002436180008013567c15b807f063a086c18c832d001e01340398009000203940a28305001a1d0c1938025029213242b98613173256c42d2870d26c620ac3ab935f11321e4c3df881d105e1fbc9d6802300b250b4079835d055e07442208242801b01fc004800f009a15cc67b800101ca020c0be860319161d748a080fd023a16943868429001a075c73a81a106f209a41b591448107003c02686ff001215cc15b807f06320cb403980bd029243ba03fc009001e01342b986ff00020394041807f004a0e3431a81d1017a0c9ca9e828102f9020e09882b719ee1904000407f82620adc67b800121c60b1a007c59519ee000415895272932526c0e1839303b256ea000c0830012000403f800f01ca078435f86fd00e60ac416381d1018201342648149049e437410d92cb063a0cb409190ef2a56167c05f40c18106000425040838106005c00080730e9a27040b3804702920a74166811f1a5a3a24755809182123bea041c07f00e60ac467b80910012020c8d1409185620b1c03980010e9a011c0a482b100fe003c07281e10d7e1bf445d92cb063a0cb4091954b26c62e62041c02b005e184405b407f80024e32007c2f300e602cc0b04001801e1b1403f808302da0002041c1d50b4a03940f081d303aa0ac40f3807302920a74acf807f0262020c7e09033280a182438d82650df1020e048800f0d8a0ac40f38591024607542eb8083058e4cc4060408381064b2a048c591001e1b14111807f0562079c09681d50e9201cc07080912ad503860de85f0812333dc1588591034a047498284af280a17b474080e080ff003c36282b103ce04c40918cf703aa01cc163961904463a84a02807f11da0c0c4998083865a058a007c20f058e567c012800f00e633dc1208131010604b410785910e9e00240489405034a43d42f48e81023a0f2420f400f86d202f4039800901ca01342b9800e841f1bd41078241062a1ada107c20f04830ac40f3420f8842075407281e10d7e1bf40918241009a083c127c3270179090667b8131010701cc15882c70446501490d808311d9083e2b990e6816f00c411892350d6e124c8414091a9e64cc445d86a1246a0c5c35b828d0122225c24980b706e6420a0f3c31d0b2201cc1fa930483ab16440398047826a0ac4023831c8003078437e80e500e600045cc41bda3c24a920d1d0832741058609a80071b2e165409a951081cb01cc005400f83c230d4000c1d30001002609a8cf7045a1d3c00480e5001e1bdc18c831d050a55a2007c22d001e17740b040e58482096c0724009845a002412d80e504c21264b594009845a05cc16881a324b600c47db800883471eec9824173846e094c1304073a59a0cb40398135024606f467b817302c703f4ad080b480e701cc4c940e1892a0ce2039c46f037a068c0d2816319ee4cac7f386f5061e038403941a3a4fe06f20b1c1bd03460cfc0de859102c60ac418e824f2b2506f60de822d1c9106f697c8081029e167c09881d5105e20fc0de80bd124e01320eac1230aaa1084363825e837b33bc01240e5826a08b413140e38d9a4d6403681b702ee02142cb86cd01ca46640de81db03aa4d140d1918321ea487c71f816501c605320decc971d8a0c349ba4173810a165c36689b90b6205cc0189091044503963ef80bd00da58240c99344816345248658609010203f417484210d621b3c7a5407f8a6e16349ec81bd0061007603a807100f1006e33c807f00361c5c89b82dd003654b400d80e5041e)))) (q (q (ReplayFast.packedGroup 6 0x72a00ac0010e5616542c6800b205213bc002956f058e06ac00a400b85f6002a00ac2df0395002e000874b0e721bbc27b800100161d2c2c685930022289c5c58e4a801700043a582fb16e100163ca80010b1a06ac3a6800b09ee4e8c11285930ade1d2c1bc82cd000a354c1c580151d42466c16f8319002e0b24081926b013602bca9b81d10112365433c80230dfa104442680291f1a424c3b8851b12d100a6906823b16c221ac6eb8321142d008e0d58a5706e23e340318f70802f54b400040158b1a0362002c58d035600140e54011800240a425c400ba7ba13dc27a858d24ae12e400084f50e9600240058d0a801b425485082991ad9002e00087170e56568c725400980021cd438b8212800b00042c987f12a5a0402000c00900021e54004800100be070c0a4829d04460c0c04e8c7080030014008800102d2005c00580bd009a005400681e10dfa00240cd80b3023e1d7c443850f03da20947ad80ce800b005401c8005009a0054004819b00124f14005811f059a1654002804d002a003451180a708063abc96e8d6102123c7a00bc01502dd002e00a816f002e002c0c481e10dfa01ec3a387e90046023c01980bc8017005c014803b017a00540f086fd0352020402c800a807700240268001002a066a014c00100d9005e0028177002e01ec0048007009a005402e803b005209c201dc015035100a600b807b0012087c0264017805202040048017009900a6002806d017a0cc405e81e10dfa3792011c189002a05bc01481e0802b005401f800500460024147809d203e1a7c01d903c802b00fc0028009051e005202ac191254900fe004828f05f6052480f869f25ad008e004828f278a505c17d82c4802b00941a1400d802a00440048023001a0054011800900224f141a08a2302b600fc026c011000202740088001004a4d4201fd3bb073a0e2c8f483028047002400893c5000207840d0803f01ce031403a82691446158c147837916c206e428d802300f2067c35e80ab0b9100fe0d08009002200042ca80fd04d20a3c0cd80bd06624b7467a808700124eecaa782c1051e33bc01b80ed024604cc0599362802b004400081e1007e068400a8b991692039a01fc009002208d4006ce55001a0bea01ec2fb1ca900360008009051e553c19186e30e36003200ac0090022078435f800102a608d42fd8269051e553c0cd81d10dc6003437789a906f2187c8f2885300461fa45d180bc8023004400a8039817a001404a806d031605bc0f086fd00f61d1c3f48d848023005400580bd027a062403d81e1012a1bf40084033829241ca014c6fd00f621c43e080b5017a57fc04a401580f600a40c4803302d6078437e800901fa1c34a138015232900ce014818900f6078437e816b036e02e4036402980520024147901e805300a4004828f0d3d00a60028009051e009409b834305f640f2011cb610af601e200fc0070329007603f800722210036004805f051e0034aa78cef27760b0410e40178a6e0b8a009c517227e3aea007d3ad0b4250aa004c009001e01ec02680bd012a1bfc00b8005002601b200bc009001e013404a80bd031e022a007c04d0dfe02f400b800f00120094006817700da06dc00e80b501c6002c0a494af2a1a0bcc2b987e109621efc00f81d103a60fb40f0401f849201bc362825d08d50076006806d036e05dc05e86ff0afe117c44696ef05da213c410818f2bda576c0ee81e1070600cc26e811509c5005e00b800d00d9005e05e8039002e007405a857f009900761548321060a0d0c09b8009060631ec42f90bb0f92064c38782d7123d005e1828343026e002400b801d02920a744fd401d860a038a00bc305068604dc17980170d9a44e49d183031e364a8434f901f2079005e0a4800b144a08643e886cf0342086c5df4013832e0bb2008c7470f86217c3f081d317464fcca9e801c801300240bd80090e8605bc00280bd00da004c1a180390e1e0cc430181dd0142086c18487d10faa1f2c008966480270024a1f816e802307fc1028cfc801300240b5804d00221aec05e800500da038c0db8095004a1a7c01c80130246049415a859b00aa097415a858f02e6173c06e40138e8630bc03082f70341004600481e1009a03f40b5801700720014036801f0022038c0db8012803f03f4004816b060a01b404080bd01c6050444240118012097407e870d02d6044435d84b10052001488480bd01c601b404a80110d9e3042008c6bb00221ad200bc0fd0e1a131c3a086bb0e86005c064825d003e12c40029109017a01b403e82a900461f6c35a81a104360aec375402385521cfc35d87430d9e50340308899024621b413185f9047e359c35b401f803e03f200bc2cb002d007e0408289000a01b200bc005026e038c0368013911e0252004c7410d76180c89c804d01fa131c009858f002e007c31a85a500121b3c6698899105e1544210846d08ca00f42554009a272013407e8013002e169438686030e821aec3588421058620c441a881f113a1d5c0db806d00124fac04a401fa272013407e8013002e1d041bc839706d6516c40d914917de1d0407e8379009a0e5c1b5945b1036432c89c8013002e39f43678cd2802f163c30197070e821aec12e8023007e39f435b836b06f20e441d2870d0d9e516c40d90cb0ea61d542cd801f045e00c411881b700d9) (q (ReplayFast.packedGroup 6 0x6ac30483412dce003445a874b209e1e14018807301d638cc722400d812e02bc05081ab23de58e4001874b2a72034c0428db702c9000e00b8097015e0284001812523de573c17181ab035a1d2c06784f502ae3ca4010828f07460f2c47f919d0019016605081ab0e964b6a001c059171e025c0578003014206ac45a80c301c258e49c38017024a2a4c5798bad0a4e074c0a091f1288e336c7e34059812e02bc00180a1035622d406182f303260484557832700b230ca090c097015e000c05081ab01c2005c1798193024258e49c381250a4e0c9c1908141028a29ac80b41418392024a090c097015e028445a80c3024204de53a89bb1569048614a83570fc24f5c8e2813681871d2c3a48097018618040a08a8921c60484b8a40e1812e02bc050801705e6064c61686ff01c22c6c5608097015e02849f8955d0d9e0554b1940e1812e02bc0508ba88007005c04b80af014203849c28ccd091a1224001867081c3005c04b80af053a02843a49639024a00440b0815b01c24064141901482c3004414e87b90126016c66d81f50c0e351c68080e903a629aa0adcd2b20560cbc8184157819e13d4a9181570041054e00284fa829305244f680d100de2c6c58682e71625052647e8597004a021c0608af3029e0d0c56f92db066205320a3cfe7069246a41468266828b0a5453f41418116480209ec0250672022420c413997325a8482940778142166c2d28076826f03a458f9451175900be0fc81fb005e5102099c59b0b4a088405085f080ab3f9c02a4129800a3622006c11f001a16943b84125ab4a4aaa090c0eb2295047e090811f04e60a7c6a141219a8a41ac14c9074823f351c14d906c803300bc013801911fd00ae015802700321ffc11886b281c32a6407040ab81560092006c00d023e358414f8d70823f09cc14d9098823b36041aa4119833e2e62088c49501af00141e9923f09a213ca000c0d700010196032800081fb091400040fb830e0002079cd53000103b66c3800081cf10ac00040e58c5e0002071c721000103865f0800081bb272c00040db97860002010c021000103662f5800081a3093400040cf9ba20002065cf770001031e8ae8000818b1e2400040c3ad5e0002060d6b1000102feb478000817b574400040b9ab1e000205bd4e9000102d678a8000816745bc00040b18a7a0002057c735000102ae397800081431d6c000409f8e5a000204ec72b0001026e38c8000812f1c5c00040958a760002047c6930001022e34a800081131ccc00040878e620002040c539000101fe180800080fb1694265406180c2291203dc017039101e601a827e80ef08842f6401f8002089400384f30716354c6fa96a5003d01d6000853b00e70bec0124071800200946c3800480df00040d7802480db0014ad1938e80d3382c0c292a480c7005c031800115e614ec0048b9900d206ac4498d5f175101a65798b9901f20004579853b001201a40368005051e2ebc4a381e90ac600045c1875b01962a4c0e980711b462f8c6d2406d800240a45d64069800214ecac78ba903562e644498d5e80c70004814806300d201b437e8b1e80db01b40cb806e80db0004814828f00d901be194828f00de160c582406f800240a485d82ed065a2c7c58d890515be016410b92cb044e29d2034c00100c60ca4814828f0a7616ec0ce857d035601a40368b130a3651aa036cddf2d522c0a034c6fd18ea146c588406380c60ca40348197213501a6000859b0a760b8c2d28c45000214ec00284fb0eb6110a031c0010a7633742cf82e280c32e3c60f801700c230b46ce8b0c80c3005c5868001004a307c17d853d2b1e2e3c199875b0652065c07c909b28f632a42cd85a50fc608843e590870be20b4c0c1817f03d2264c5a7405d8fe643f202cd3d72a6500fe0918839026900ee74f8211194d000e00081fb00061bcc9bf4033826a0c62012c0012a5a00ec0128032807300441a14025802e58643b88025066647c2012d619004a08ec5798cf515bd00a6000801119ee48e434a8ee6804b5864000803f004a00a4ac78be300722b740c081e9009b1df4579403f800200e401280290eb600443b8826d00b634e429c88dd007e2b6c13b80d11a7a34cc67390d910dd00fe0008039004a004402d802903ba048414e8a6b17c62b7469087eb017500e60128039007758641a1403980660096000875b22ca14f40124033858a1e9c48c402980021d6c014853d185500a600091190eb600940198717159e1ce429c802911ba2b6c02d80d119f634cc0e983a921b229aa014c001004a1d6c01987170e7214e40328acf22320d0cb1a80290cbe09f48db92931b9e01da019c025223200cc7f1805b1a6a07f41e881a71f5d00ce012911906863eb2014cd311f8a082c805401196de0002005c74b0e92030ca8093311e6a01a405b4009800a54ec27a400580021d2c2c9858d0b2a0894005873d0e6a1bbc38b8719059a0014004849b00223ed44498029035621942d2803318ee06ec5d440338b4a31dc84d81bb163500a65cc8c4b188a2c4c19981ce801300043a5800b0e6a16542c681ab0e321c5c0048d95015e040c0e5400b80021d2c00581ea804701140d588931ad6005628d859d1f4d002e00085950b1a06ac00a94210e96002c6a9802907a602bc01140298b2a16340d580150b260ce4a9b802388ea) (ReplayFast.packedGroup 6 0x29d40258e8515be15bc198832121760524b544069829229d2031c02b002e012457980870326065c0cf89ed1636158405e405589c2054c0a54049807a00ac0248279002e004401c805b15be0cc46a5404980aa00ac3678049002e2c34b3d8bdf1dce031c37f821b03a22c142bf81dd03ee29d4602886501764372024c0630cfe0122031c02b009b005c58f404980aa00ac2fd8049017e026c5868b130a2e197406c8b048093015401e802b05e6005c5868b1b00c6012453a819f0a4e429419692cd0099018e2d08b1280ab005c01e802b00aa0a7453a80bb00e601d402f800904f62c7c77e9031021e364a02ac02b00e6010e07e806313d900f6015801715e500ae039802b05961c2c31c86cf03d200f41a191f1166a0aa438987c91096010c02a884503f22eb48de8c6f1525015631c86cf1fda05e433f8bad2d4a39f2021c84b0c72021c04480ab01162eb437e85fb18de21b454984c50d8e1d3cb4280711fd22e3c29384c904422ea201ec1e905961b3c158807b031a00f4043808b00962eb454987b1173207a407c8ee9022e38ba01ec1e90c721b3c01e867f0c762eb473e8b992d4a03e416c403d9dda00d607c8b98805700ac1938235066618e43678295053a51441a887b703d21f8c3d987cb10b20b4c01a863b2d1a0b2c4228e7d2d4a3f6a01ac1e906660b4c14e82cb0e1618e485581f103a2141c624884517be3f64045802080570ccc367802b064200d40f480430d862b1433f803c8087219405e8068807b0b2ca3082b1031a01ec432874d008e00f4165807d01f2169477180551dd500f6af38eec806b1b3c015832106520b2c039803501aa2d5c7fa8a4a806b00d450180c116c100d67fa804b0162296a015c04306660b2c367803500d6024404c802b00de2abc01e80db158100f60cf8136805719fc37e8aa51f6a171448389db155e00f403a875f22160ac401580ee813319fc37e86bb0e921b1455285c5120e276c5578075221602dcac3409180d619fc02186c703d20ccc165863905923fb40ba91d701323452035c043006a0b2c38586390d9e2b1436381e905920ccc165806b00960d0c5b38fe91cf20aa408a88f080d702740128c6101aa312201ac2cb0c721b3c01a809d004a3904034cac101aa2ad201ac8452cf65c1c361860317be073431881dd006a024c0278aaf000a413a027c5171569010e021808b00e5010e36780430e1607a4055808706660b2c31c8ac5237a07e474280711866012c1a18b671fd20aa429388f118c2065c0608a6080970ac40c693f91fea07ca021c5fb0cf20ccc38581e90086012c027885c80871bf42fd806900d60aa40f4833305961b3c02182d301f201f60558ab516ae1b1ca60822b0e9e09fc7fa92170d6a115c0f740438dfa17ec034806b05520aac15381e90c260ccc36886d30e161f343b487cb10b6227c3f183eb1d220d441a9829702e2010c11e87fd03261b4431c86cf00fa1bcc0488ab525a22d5a048ce91010e53542d28133046e08bc5b08ac1135e39cc982407d83263a442cd8089010e0b2c03e94d502662d84b4280c3042901f605580892d0a1be434c8ab516ae0a8c363860f1fea08ac3a7835b027236a47e8406b8e1621b43e495c280d30ccc368870b0dd207a4ae18ac711e21f343e5817110b61f8c1f58351009e0d8428180cd0fee0a8c039405180d6000c4308287177a08e41fd921d1c160284119403f91ba149c11d403785c60a3c1ce838b07360de400180c500d247bc1da82390356571c1478037030623fc0534037800a13d417191ef057206acae3927b051e134c00180ff2c4e033c03e803f00a2302c2b886f301ba00dc35c851b01460714af540519a5a0244744403f85c615d4b1c91ef2226589c00284f509a603fc15c81ab0006037412c8051007e46f40514051806e03a201fc2e30aea001435e805110924524704803f02c903765cc8c4b1892012401b8ab4819f0b8c8f782b900fa11ca034c00509ea1bbc171828f0006028405f812f01ba01a2062c38b00060f4c20280cb23dd0096073802481874f2c012409f838e009204ec09f0049022604e8024810f02240124031810e0092010c0170071000e001808f00e5003647c825904aa2662001c025001a000c2f39221010e235ca9c400d801a000c287819300ca06ac01880210ade16542cb822d02b2005c092899328c23ed406780c310be031426487e1047604745bf931f1749033e37e86ff0dba2e3412880e915da0d9460d40c59f6a167c9ad4021802e0082061cb8f02965372010c0652c7200840fa8cdb2979019e0a880990212084407b402180e6009400180970c1219cc799808700ca06ac3a7866f0d4647acb1c8031018603b49c38403078e00840da826304ca031422940219c1a0494b1c938700ce0082061c025010e025c00887610e9e182435289f8806301940d58031010b005c0a74031804a000c07680250006019404381ab012e47bc00b812511fa00c40618a21001a263c04286090d8e1adc37c96ad2a760082061d34702b9008601088ae806300940d582c12b8e00c493b8a21184100c600b80312405021604b808506da480ca094085a10608b4742402188ce095a006c003004a005c0724003812e02bc0508a21002e58e40d58003068207d4304867300420034018c3c700e500860ed8c20801b000c04b80af0142))) (q (ReplayFast.packedGroup 6 0x7e03d9305002e0ac40c68027143500760588a1e8013000400380f1002e27b4011801100f64c14013801d003e0022013c01700f1008e0118001000e03c400b89ed0666280c85f82a906ca292a011c001000e03c400b89ed06661c3c148829513b63904530801f140642fc1548023112600740f288f08047000400380f1002e27b437f8065149609ac532401f8002001c0788e4114c201ec00e806501a2292c5328a370a2e0aca00ec1ab112633e2003c00500c2001400e82910002001c7208b8f002e2c346198333010a0d0c5a8801f0226067c08a8d4b185a351c0588276803f00141548b8f06420ccc387959111e2010c0f28c370006214200ec005002e2c34002801d00262e3c616819f0002001c1a0801706660d543ef90cb2c9a08b400f8023000604940fc88ae80470d641a18f7a803f4b6c0ba8a212ca100760028001004a0274378800f058e018400dc0bd0276006a003c00500020a740a58073000e02c400d800f800a028400b8df90b220182003c00502960a7400b80010026003c04b809d0de2001c706801b9b1e045ca2f4007800a30b400b81cb000e063446e4013800a0182007c005171e30b40cf814b053a005c000800f0a1e045ca2f80af00b23382007c00502960a745c78c2d033e005c000800f056201ec0c681271cba363c0d591ef024a3c04019859f1a25003e00282f302960a745c7801711ba0d0ca8d901718f243bc7bd80310d765c2487581aa801700145c785171731001e0e592ed1d4259fc081810102be3e34016953708ba06c2000c001002e01ec0a8824b04fd000600b8343002a00748ea829100e6001c000800b2c4e030402e400b802e00541a18e61001602c408180a88017005c00a819f16362d8419082a906ca3112003c005002e2bcc5c78073173203e400985170016028400380b104420d0c00a8df91e19002e0028b8f098e0bcc0078ba880030014005814b002e006c1588001000e2bcc5d48045206e0b9c009832d0066285a000c0050016006c000814b052a2ad400b8a7506664cd417080131582276c110804680170a740058e8a8037005c011400b800a0004005801b175a3184619819f125e312200dc0010016005c14e802305620634718801b006a2bca00dc00505e6006c002819f05ea2abc4978ab4803700141798fbd15822c6cb1983272961002e14e800100e6019405882db0036002c5cc401b81f2006c28b8e868037001414e80171c624bb406188dd1d05000600b801b0002008c00f832d053a009c0d588931cd9009e67b8ee718ae0e7a00fc0010036008c03d801f053a049467c88931dce2f7c1cb81f680470d0c00a801f853a007601d8e828037005c008803900b6329c00ad6452415000600b80050002001c00a8b0d14ea2c4c03984c70a2e0c9c0718b05180a2f9200ac00100e600260028007016202e414e807b0186002c07c80090a2e42f40a58c370086537a005cab500fe010c51240099e5e3be41038ee8800f00145c78b99002e01cc032807b0186145c57980b122e22eba000c00500e602c405c80010686001c5c78af317322ebc01e91f103d2145c83f969d1fd1001e03980012c8a00140398001053a0d0c003814b1d05001e03980b100020a741a18e9b1d060a54027400580e6001c04a800509e9001e00580070dde01d40574007802e021c002807309ea1bcc27d838b073a0b8c044800719ee4c1485b801d038200640968146800f005c00f85bb000e01d40398037221606aa003c073012a007c2dd802700e60254002801f0686002400a8f8d0036104c2cf8006802b002400f85a10ee10026039809505c601cc04a8343001202a403980950012007c14787710a360054796819f05de00ac053401b9f1a001400580af00461bbc00d84f280574ea44854023828641f200fc073003e08ec065801f0476163401580230102014a015c01f047602042c68073006e13ea00fc073003e2e64005805f01660a3c625802f0096008c5b08c43161e2fd419086fd0d7a1c3c01595051129012e0258c44805f0254002802f00a7103c27d402f812a001400580af0dde4ff200fc00b003e01cc04a800509f613d420780b6803f007c017804b8102000c2c6800b0bda04440398037027900be00f834300ea000c094802f006e01b408f402f800a000c279800723de0b3406b8052803f008c03a801f004f0b34171401f801601cc0598075001201bc5b0834300a6007c01780d7014a029c2d2888f13d23faa011c00b0b1a02042fb400d8a360462005c74b006213ec039838b073a018c0188037002e0024025828f00be1d2c05580a105c613d416686f30dee134c16381e3241e4124013800d0016029a006c29d0046003409c805680c701cc3a5874900624e8c031839d0682413a031c74b006213ea02bc2091ef9012e018805701ae02848f7804a80af000c025c017006200240e5404980861b3c02580491641012e025807b00220ac402186cf16422bcc58f8a75017203ec37e832703a61afca9e860d0ade0bcc04a80ef09f5012e0218b2115e62b7c03980b9163633d458940498c1246f402b80fb00e5010e367802b009219e4043801700e6022c5798b1f00c6012c56f833106422ce453a8043161a241c0a48b0480972bcc158804b031a0a8453a80bb2d9a364a031c6fd002e00ac0248af30156021c36780631b26) (q (ReplayFast.packedGroup 5 0x41cc4f681350b4a2c4a003c009009900160048003000a2eb4002801f000219e40218d7d0106215c425898315262e0c0688025005603245d48559142d00160f48043281a0ccc003889b113e08443e587e905a604341aa40038006005c010800b00420034002813e801b001400185bb002e008428795a52556072a005c5bb0072149c00583330045001603992ed000616ec00b80212696264c002850f006a149c0068ce52c7247bc36d8d4d00860072001c0210062005c00883430042143c00180f5029a02340144003802e00441a180210a1e003c28b877119823834001400f802e00441a180210a1e003c0148cc0802301cc004800101120ac400880b5005a00849828027018601ec00b850f28be00bc0198c991986138402a8085002500ce03980210a1e00d408584ff2dc63282017c0211996042c65940118042143c06180111e92072a008c0730012008428780010562030c0448035039617440178011005900c6018851700e6002400580170a1e00d40198c4b007a2c3a010c03b004100f633f80068077021c000402180e600d40108d47002e3f9c9208d75008601cc01a80211a8e005c59092ed199203e46254021865a008400b82b100f64b2c0c68d1119920b3c0048017009235d4028849c801300240394005800a00fa01cc005025500460088e42806f00446fc4035802203ca019c00516ed00c60028c2c805f0044020402d800a263a015c01121fd00a600288dc804b004447e4023800a2c1a00fc005171d00760028c3680370014586401181560002004c08b0001001e02181e90666503456a889b0dce1dd2001c6a71142398408b8ce48003005c0008175002e0d0c03d92ed0036286a000c0090002001c0788a17003e0ac40199305004e005c0c6807b00220074004800b1732007c4c98123260a009c00b82b1031a01ec50d80670126064c00191ef047202743408ba72a86037a00fc01f0043005c00a401f8012000400b801f004a002c04e814d1a8e38340898f8e803f005c00f8103015a47549cb88ae803f0004014801f00322884455401f9a960424788401b8032005c0108343024a0ac40c6801c8033000c00b809f17c60b1a004c0170002002400c8015003e0a440118a21004a383404e86f100360b1a011c01700020a741a091b723aa0d0c9a28023054a4634014d651020e044c6604023802e080c9fd8104803f005c00a8343003e22bc1068017000245ec0818f8b2ca228bc10881071981007e00b80150686000c1068be3115d00660028009002e0044158807b260a0634013801d003e000c8f781252c5e006465e8a1f0262034c018809d0052235c4c795430279) (ReplayFast.packedGroup 3 0x398003011e0002001c005003a00146258073000e02c4002801700122bc40018a1502363af40c98132800701cc0018007002e145c0588591006e072c00c899501820a72004c4c70a2e01cc0018007002e02c40028b21137e0cccaba813300ee383400c84af132a3c0c0a64007800a00740028c63000a2ebc0048005002e312c06a804908c1001600180050012005c385804304f6001c2fd800d001e002c30d820510a9003e004801700362bcc13d81d3040229d4324885710963cfc4c189ed004a2c12006d6a90d7e01a2005c009002e2bcc00385fb04f61c2c0218fcf0c360cb400a884910a6264c86587e90ea6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36599 : (runProg 6 (evenMask 217) (s36599,get4 s36599 0) p36599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7630,(R u1 Z5 1)⟩,⟨(R u20 Z973 20),Z4974,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1845,Z5727,Z1845,Z1845⟩,⟨(R u121 Z2535 121),Z6986,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z291,Z3864,Z7794,Z291⟩,⟨(R u71 Z1165 71),Z5233,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z6716 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2674,(R Z7105 u74 74),Z2674,Z2674⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4358 u56 56) u120 120),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u90 Z1424 90),Z5457,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2198,(R Z6802 u68 68),Z2198,Z2198⟩,⟨Z3018,(R Z7250 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z736 71),Z4584,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5602 u96 96),Z1726,Z1726⟩,⟨(R u62 Z2367 62),(R Z6886 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,Z7442,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,Z7713,(R u65 Z26 65)⟩,⟨(R Z1049 u53 53),Z4994,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1871,(R Z5759 u107 107),Z1871,Z1871⟩,⟨Z2586,Z7025,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z324 71),(R Z3939 u107 107),Z7843,(R u71 Z324 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5261,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2048,(R (R Z6735 u68 68) u74 74),Z2048,Z2048⟩,⟨(R u117 Z2746 117),(R Z7145 u74 74),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4411 u56 56) u120 120),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u62 Z1504 62),(R (R Z5500 u56 56) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2252 12),(R (R Z6829 u28 28) u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3092 u64 64),Z7276,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z782,(R (R Z4639 u56 56) u120 120),Z782,Z782⟩,⟨Z1755,(R (R (R Z5629 u56 56) u96 96) u120 120),Z1755,Z1755⟩,⟨(R u63 Z2407 63),Z6902,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3456,Z7471,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7742 u28 28),(R u65 Z68 65)⟩,⟨Z1098,Z5015,Z1098,Z1098⟩,⟨Z1931,(R Z5794 u107 107),Z1931,Z1931⟩,⟨Z2629,(R Z7051 u74 74),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1316 90),(R (R Z5295 u56 56) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2081 u120 120),(R Z6755 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z2792 62),Z7179,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z650,(R Z4452 u96 96),Z650,Z650⟩,⟨(R Z1600 u96 96),Z5536,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6848 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u62 Z3191 62),Z7300,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4722 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z5665,Z1790,Z1790⟩,⟨Z2461,Z6924,Z2461,Z2461⟩,⟨Z3531,Z7519,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,Z7769,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5044 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1968,(R (R Z5840 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2652,(R Z7073 u74 74),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4242 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,Z5429,Z1372,Z1372⟩,⟨Z2151,(R Z6782 u68 68),Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z7217 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4523,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u1 Z1674 1),(R (R Z5569 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2336,(R Z6866 u68 68),Z2336,Z2336⟩,⟨Z3326,Z7393,Z3326,Z3326⟩⟩,⟨⟨(R u90 Z910 90),(R Z4953 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1824,(R (R Z5695 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2493,Z6942,Z2493,Z2493⟩,⟨Z3615,Z7586,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,Z7683,(R u1 Z14 1)⟩,⟨(R u20 Z980 20),(R Z4980 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1850,Z5733,Z1850,Z1850⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6993 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z295,Z3874,Z7801,Z295⟩,⟨(R u71 Z1172 71),(R (R Z5238 u96 96) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),(R Z6720 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u20 Z2681 20),(R Z7125 u74 74),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4371 u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1469 u61 61),Z5465,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2209,(R Z6809 u68 68),Z2209,Z2209⟩,⟨(R u57 Z3022 57),(R Z7255 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4594 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R Z5609 u96 96),Z1739,Z1739⟩,⟨(R u126 Z2382 126),(R Z6890 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z7451 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7719,(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R (R Z4999 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),Z5768,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2599,(R Z7037 u74 74),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z328 71),Z4067,Z7849,(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5268 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2055 u56 56),(R (R Z6740 u68 68) u74 74),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2755 117),(R Z7150 u74 74),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z625,(R Z4423 u96 96),Z625,Z625⟩,⟨(R u62 Z1516 62),(R Z5511 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2256,(R Z6834 u68 68),Z2256,Z2256⟩,⟨Z3104,Z7284,Z3104,Z3104⟩⟩,⟨⟨(R Z806 u76 76),Z4654,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1759,(R (R (R Z5635 u56 56) u96 96) u120 120),Z1759,Z1759⟩,⟨Z2423,Z6906,Z2423,Z2423⟩,⟨Z3501,Z7484,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R Z7749 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,(R Z5022 u107 107),Z1102,Z1102⟩,⟨Z1950,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1950,Z1950⟩,⟨Z2635,(R (R Z7058 u28 28) u74 74),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z344 7),Z4209,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5304 u56 56) u120 120),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),(R Z6760 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2815 126),(R Z7192 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z654,Z4471,Z654,Z654⟩,⟨(R (R Z1604 u96 96) u127 127),Z5543,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2294 u76 76),(R Z6853 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3201 126),Z7323,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4924 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,Z5670,Z1797,Z1797⟩,⟨(R Z2477 u64 64),Z6928,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3574,Z7536,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7774,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5208,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,(R (R Z5860 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2658,(R Z7077 u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),(R Z4318 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R Z5434 u96 96) u107 107),Z1376,Z1376⟩,⟨Z2161,(R Z6786 u68 68),Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z7223,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,(R (R Z4542 u56 56) u120 120),Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R Z5578 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2345 u125 125),(R Z6872 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,Z7408,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z926 20),Z4959,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1828,Z5709,Z1828,Z1828⟩,⟨Z2499,Z6965,Z2499,Z2499⟩,⟨Z3619,Z7601,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7693 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z989 20),(R Z4984 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1858,Z5741,Z1858,Z1858⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7003,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3878,Z7815,(R u7 Z304 7)⟩,⟨Z1182,(R Z5242 u96 96),Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R Z6726 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2695,(R (R Z7132 u28 28) u74 74),Z2695,Z2695⟩⟩,⟨⟨(R u12 Z555 12),Z4383,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1485,(R Z5475 u107 107),Z1485,Z1485⟩,⟨Z2243,(R Z6814 u68 68),Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z7263,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4599 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5615 u96 96),Z1744,Z1744⟩,⟨(R u126 Z2390 126),(R Z6894 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7458,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7728,(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z5005,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z5774,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2608 u122 122),(R Z7042 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4083,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5277 u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2067,(R (R Z6744 u68 68) u74 74),Z2067,Z2067⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7156 u74 74),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z631,(R Z4431 u96 96),Z631,Z631⟩,⟨(R u63 Z1557 63),(R Z5515 u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u12 Z2260 12),(R (R Z6839 u28 28) u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3116,Z7290,Z3116,Z3116⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4681 u56 56) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1763,(R (R (R Z5650 u56 56) u96 96) u120 120),Z1763,Z1763⟩,⟨(R Z2449 u107 107),Z6912,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3509,Z7494,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R Z7757 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,Z5030,Z1109,Z1109⟩,⟨Z1955,Z5817,Z1955,Z1955⟩,⟨Z2642,(R Z7062 u74 74),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1361,Z5420,Z1361,Z1361⟩,⟨(R u121 Z2117 121),(R Z6767 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2842 63),Z7198,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z675,(R (R Z4501 u56 56) u120 120),Z675,Z675⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5548 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2316 u61 61),(R Z6857 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 Z3231 63),Z7335,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z864,(R Z4928 u107 107),Z864,Z864⟩,⟨(R Z1816 u107 107),(R Z5678 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2484,Z6933,Z2484,Z2484⟩,⟨Z3589,Z7570,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z267,Z3841,Z7780,Z267⟩,⟨(R u7 Z1143 7),Z5212,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z6029 u74 74),Z1977,Z1977⟩,⟨Z2662,(R Z7084 u74 74),Z2662,Z2662⟩⟩,⟨⟨(R u12 Z453 12),Z4330,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1385,(R Z5438 u96 96),Z1385,Z1385⟩,⟨Z2173,(R Z6790 u68 68),Z2173,Z2173⟩,⟨(R u121 Z2957 121),Z7232,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4555 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5590 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2351 62),(R Z6878 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,Z7414,Z3376,Z3376⟩⟩,⟨⟨Z958,(R Z4966 u96 96),Z958,Z958⟩,⟨Z1832,(R (R Z5714 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2503,(R Z6972 u28 28),Z2503,Z2503⟩,⟨Z3641,Z7607,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z7703,(R u65 Z22 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4989 u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1867 u68 68),(R Z5754 u107 107),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2581,Z7019,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z319 71),Z3882,Z7827,(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),(R (R Z5255 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2023 71),(R (R Z6731 u68 68) u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7137 u74 74),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z564 12),Z4392,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5488,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2248,(R Z6818 u68 68),Z2248,Z2248⟩,⟨(R u121 Z3048 121),Z7268,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4614 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1751,(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),Z1751,Z1751⟩,⟨Z2396,(R Z6898 u74 74),Z2396,Z2396⟩,⟨Z3449,Z7466,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R Z7737 u28 28),(R u1 Z42 1)⟩,⟨Z1079,Z5010,Z1079,Z1079⟩,⟨Z1924,(R (R Z5786 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2613,(R Z7046 u74 74),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z4096,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5285,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2077 u120 120),(R Z6750 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7168 u74 74),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z644,(R Z4440 u96 96),Z644,Z644⟩,⟨(R u63 Z1566 63),(R (R Z5529 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2280,(R (R Z6844 u28 28) u68 68),Z2280,Z2280⟩,⟨(R Z3120 u122 122),Z7295,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z825 1),Z4686,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,Z5658,Z1779,Z1779⟩,⟨(R (R Z2453 u107 107) u127 127),Z6919,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3519,(R Z7512 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3787,(R Z7763 u28 28),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1121,Z5037,Z1121,Z1121⟩,⟨Z1961,(R (R Z5825 u56 56) u120 120),Z1961,Z1961⟩,⟨Z2646,(R Z7069 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨(R Z1366 u28 28),Z5424,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2131 u107 107),(R Z6773 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u117 Z2864 117),Z7204,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z682,Z4508,Z682,Z682⟩,⟨Z1659,(R Z5557 u107 107),Z1659,Z1659⟩,⟨(R Z2321 u61 61),(R Z6861 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7360 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z899 90),Z4932,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1820,Z5687,Z1820,Z1820⟩,⟨Z2488,Z6938,Z2488,Z2488⟩,⟨Z3596,Z7579,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z287,Z3860,Z7789,Z287⟩,⟨(R u7 Z1149 7),Z5224,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6497,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2666,(R Z7098 u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u12 Z503 12),Z4340,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1390,(R (R Z5451 u56 56) u120 120),Z1390,Z1390⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6795 u68 68),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7244,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z722 7),Z4567,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5596 u96 96),Z1712,Z1712⟩,⟨(R u62 Z2360 62),(R Z6882 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z7428,Z3384,Z3384⟩⟩,⟨⟨(R Z967 u84 84),(R Z4970 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1836,Z1836⟩,⟨Z2507,Z6977,Z2507,Z2507⟩,⟨Z3647,Z7616,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7639,(R u1 Z6 1)⟩,⟨(R u20 Z974 20),(R (R Z4976 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1846,(R (R Z5729 u56 56) u120 120),Z1846,Z1846⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6987,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z292,Z3866,Z7796,Z292⟩,⟨(R u71 Z1167 71),(R Z5235 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z6717 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u20 Z2675 20),(R Z7119 u74 74),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4359 u56 56) u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5458,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2200,(R Z6804 u68 68),Z2200,Z2200⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7252 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4590 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R (R (R Z5605 u56 56) u96 96) u120 120),Z1729,Z1729⟩,⟨(R u62 Z2368 62),(R Z6887 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3425,(R Z7444 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,Z7714,(R u65 Z27 65)⟩,⟨Z1051,Z4995,Z1051,Z1051⟩,⟨(R Z1894 u53 53),Z5761,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2590,Z7026,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3963 u56 56) u120 120),Z7844,(R u71 Z325 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5262,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2052,(R (R Z6737 u68 68) u74 74),Z2052,Z2052⟩,⟨(R u117 Z2748 117),(R Z7146 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z599,Z4414,Z599,Z599⟩,⟨(R u62 Z1509 62),(R (R Z5506 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2253,(R Z6830 u68 68),Z2253,Z2253⟩,⟨(R (R Z3093 u28 28) u64 64),Z7277,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z788,(R (R Z4640 u56 56) u120 120),Z788,Z788⟩,⟨Z1756,(R Z5630 u96 96),Z1756,Z1756⟩,⟨Z2408,Z6903,Z2408,Z2408⟩,⟨Z3458,Z7472,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7743 u28 28),(R u65 Z71 65)⟩,⟨Z1099,Z5016,Z1099,Z1099⟩,⟨Z1937,(R Z5796 u107 107),Z1937,Z1937⟩,⟨Z2632,(R Z7054 u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z341 7),Z4195,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5296,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2082 u120 120),(R Z6756 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7185,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z651,(R (R (R Z4458 u56 56) u96 96) u120 120),Z651,Z651⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5539 u56 56) u120 120),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6849 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 Z3192 62),Z7302,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4723 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z5666,Z1791,Z1791⟩,⟨Z2463,Z6925,Z2463,Z2463⟩,⟨Z3534,Z7520,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,Z7771,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),Z5045,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,(R (R Z5844 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2655,(R Z7074 u74 74),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4243 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5431 u96 96),Z1373,Z1373⟩,⟨Z2157,(R (R Z6783 u28 28) u68 68),Z2157,Z2157⟩,⟨(R u57 Z2941 57),Z7218,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4526,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1675 1),Z5570,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2339,(R Z6867 u68 68),Z2339,Z2339⟩,⟨Z3328,Z7398,Z3328,Z3328⟩⟩,⟨⟨(R Z913 u84 84),Z4955,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z5696,Z1825,Z1825⟩,⟨Z2495,Z6953,Z2495,Z2495⟩,⟨Z3616,(R Z7588 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R Z7688 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z982 20),(R Z4981 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1852,(R (R Z5735 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u121 Z2547 121),(R Z6995 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z3875,Z7808,Z296⟩,⟨(R u71 Z1174 71),(R Z5239 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),(R (R Z6721 u28 28) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u20 Z2682 20),(R Z7126 u74 74),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4372 u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1470 u61 61),Z5467,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2210,(R Z6810 u68 68),Z2210,Z2210⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7258,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4595 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R Z5610 u96 96),Z1740,Z1740⟩,⟨(R u126 Z2384 126),(R (R Z6891 u28 28) u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,Z7453,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,Z7723,(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z5002,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1902,Z5769,Z1902,Z1902⟩,⟨Z2602,(R Z7038 u74 74),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z329 71),Z4068,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),Z5269,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2057,(R (R Z6741 u68 68) u74 74),Z2057,Z2057⟩,⟨(R u117 Z2758 117),(R Z7153 u74 74),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z626,(R Z4427 u96 96),Z626,Z626⟩,⟨(R u62 Z1520 62),(R (R Z5512 u96 96) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2257 12),(R Z6835 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3106,Z7285,Z3106,Z3106⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4662 u56 56) u120 120),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1760,(R Z5636 u96 96),Z1760,Z1760⟩,⟨Z2429,Z6908,Z2429,Z2429⟩,⟨Z3503,Z7486,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R Z7750 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1103,Z1103⟩,⟨Z1951,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1951,Z1951⟩,⟨Z2637,(R Z7059 u74 74),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z362 71),Z4210,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5310 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u57 Z2091 57),(R Z6761 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2816 126),Z7193,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z657,Z4475,Z657,Z657⟩,⟨(R Z1605 u127 127),Z5544,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2295,(R Z6854 u68 68),Z2295,Z2295⟩,⟨(R u126 Z3202 126),Z7325,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4925,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),(R Z5672 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2478 u64 64),Z6929,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3575,Z7537,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,Z7777,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5209 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,(R (R Z5866 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2659,(R Z7078 u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),(R Z4319 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z5435 u96 96),Z1377,Z1377⟩,⟨Z2162,(R Z6787 u68 68),Z2162,Z2162⟩,⟨(R (R u57 Z2948 57) u61 61),Z7224,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4543 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R (R Z5584 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2346 u125 125),(R Z6874 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,Z7409,Z3341,Z3341⟩⟩,⟨⟨Z943,Z4960,Z943,Z943⟩,⟨Z1829,Z5710,Z1829,Z1829⟩,⟨Z2500,Z6966,Z2500,Z2500⟩,⟨Z3620,Z7602,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7695 u28 28),(R u65 Z19 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4985 u96 96),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1861,(R (R Z5744 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2560,Z7006,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),Z3879,Z7823,(R u7 Z316 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5244 u56 56) u96 96) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2019 71),(R Z6727 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2700,(R (R Z7133 u28 28) u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u12 Z557 12),(R Z4387 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1487,(R (R (R Z5478 u56 56) u107 107) u120 120),Z1487,Z1487⟩,⟨Z2244,(R Z6815 u68 68),Z2244,Z2244⟩,⟨(R u57 Z3033 57),Z7265,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z758,(R Z4602 u107 107),Z758,Z758⟩,⟨Z1746,(R (R Z5617 u96 96) u107 107),Z1746,Z1746⟩,⟨(R u126 Z2391 126),(R Z6895 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7459,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z7730,Z35⟩,⟨Z1070,Z5006,Z1070,Z1070⟩,⟨(R u117 Z1911 117),(R (R Z5776 u56 56) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2610 u122 122),(R (R Z7043 u28 28) u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4084,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5278 u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2069,(R (R Z6745 u68 68) u74 74),Z2069,Z2069⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7158 u74 74),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z632,(R (R Z4434 u96 96) u107 107),Z632,Z632⟩,⟨(R u63 Z1560 63),(R Z5516 u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u12 Z2261 12),(R (R Z6840 u28 28) u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3117,Z7291,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4682 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,Z5653,Z1764,Z1764⟩,⟨(R (R Z2450 u107 107) u127 127),Z6914,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3510,Z7497,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R Z7759 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z5033 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1956,Z5818,Z1956,Z1956⟩,⟨Z2643,(R Z7063 u74 74),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z369 71),(R Z4219 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1362 u28 28),Z5421,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2843 63),Z7199,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z676,(R (R Z4502 u56 56) u120 120),Z676,Z676⟩,⟨(R (R Z1629 u28 28) u64 64),Z5549,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2318 u61 61),(R Z6858 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7339,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u20 Z877 20),Z4929,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1817 u107 107),Z5680,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2485,Z6934,Z2485,Z2485⟩,⟨Z3591,Z7572,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z268,Z3854,Z7781,Z268⟩,⟨(R u7 Z1145 7),Z5215,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6057,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2663,(R Z7088 u74 74),Z2663,Z2663⟩⟩,⟨⟨(R u12 Z455 12),Z4331,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1387,(R (R (R Z5440 u56 56) u96 96) u120 120),Z1387,Z1387⟩,⟨(R Z2183 u122 122),(R Z6791 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2961 121),Z7239,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4556 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5591 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2354 62),(R Z6879 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z7419,Z3378,Z3378⟩⟩,⟨⟨Z961,Z4967,Z961,Z961⟩,⟨Z1833,(R Z5717 u107 107),Z1833,Z1833⟩,⟨Z2504,Z6973,Z2504,Z2504⟩,⟨Z3642,Z7608,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z7705,(R u65 Z23 65)⟩,⟨Z1023,Z4991,Z1023,Z1023⟩,⟨(R Z1868 u68 68),(R Z5755 u107 107),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2582,Z7021,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z320 71),Z3883,Z7828,(R u71 Z320 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5258,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2030,(R (R Z6732 u68 68) u74 74),Z2030,Z2030⟩,⟨(R Z2716 u84 84),(R Z7141 u74 74),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4399,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5491 u56 56) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2249 12),(R (R Z6819 u28 28) u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u121 Z3059 121),Z7270,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z772,Z4623,Z772,Z772⟩,⟨Z1752,(R (R Z5623 u96 96) u107 107),Z1752,Z1752⟩,⟨Z2401,(R Z6899 u74 74),Z2401,Z2401⟩,⟨Z3451,Z7468,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7738 u28 28),(R u1 Z43 1)⟩,⟨Z1082,(R Z5012 u107 107),Z1082,Z1082⟩,⟨Z1925,(R Z5790 u107 107),Z1925,Z1925⟩,⟨Z2619,(R Z7047 u74 74),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),Z4102,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5286,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,(R Z6751 u68 68),Z2078,Z2078⟩,⟨Z2772,(R Z7171 u74 74),Z2772,Z2772⟩⟩,⟨⟨Z646,(R Z4443 u96 96),Z646,Z646⟩,⟨Z1574,Z5532,Z1574,Z1574⟩,⟨Z2282,(R (R Z6845 u28 28) u68 68),Z2282,Z2282⟩,⟨(R Z3121 u122 122),(R Z7297 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4698 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1782,(R (R Z5660 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2454,Z6920,Z2454,Z2454⟩,⟨Z3524,Z7513,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3789,(R Z7764 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1123 u94 94),(R (R Z5039 u56 56) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1962,(R (R Z5829 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2647,(R Z7070 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),Z4228,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,Z5425,Z1368,Z1368⟩,⟨Z2136,(R Z6774 u68 68),Z2136,Z2136⟩,⟨(R (R Z2876 u120 120) u127 127),Z7210,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z687,Z4515,Z687,Z687⟩,⟨(R u1 Z1663 1),Z5559,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2330,(R Z6863 u68 68),Z2330,Z2330⟩,⟨(R u126 Z3302 126),Z7363,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4934 u56 56) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1821,(R (R Z5690 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2489,Z6939,Z2489,Z2489⟩,⟨Z3611,Z7581,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z288,Z3861,Z7791,Z288⟩,⟨(R u71 Z1158 71),Z5229,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R Z6533 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2668,(R Z7100 u74 74),Z2668,Z2668⟩⟩,⟨⟨Z519,Z4342,Z519,Z519⟩,⟨Z1391,Z5454,Z1391,Z1391⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R Z6796 u28 28) u68 68),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7245,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4570,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R (R Z5599 u96 96) u107 107),Z1720,Z1720⟩,⟨(R u62 Z2362 62),(R Z6883 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,Z7435,Z3385,Z3385⟩⟩,⟨⟨(R Z968 u84 84),Z4971,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,(R Z5723 u107 107),Z1837,Z1837⟩,⟨(R u57 Z2509 57),Z6978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7623,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3670,Z7671,(R u1 Z12 1)⟩,⟨(R u20 Z976 20),Z4977,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1847,Z5730,Z1847,Z1847⟩,⟨(R u121 Z2541 121),Z6988,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z293,Z3868,Z7798,Z293⟩,⟨(R u71 Z1169 71),(R Z5236 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z6718 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u20 Z2676 20),(R Z7123 u74 74),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4360 u56 56) u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1447,(R (R Z5461 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2204,(R Z6807 u68 68),Z2204,Z2204⟩,⟨(R u57 Z3020 57),(R Z7253 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4591 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,(R Z5606 u96 96),Z1734,Z1734⟩,⟨(R u126 Z2377 126),(R Z6888 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z7446 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z7715,(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),Z4996,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1895 u53 53),Z5762,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2596,Z7032,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),Z4063,Z7846,(R u71 Z326 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5265 u56 56) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2053 u56 56),(R (R (R Z6738 u28 28) u68 68) u74 74),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2749 117),(R Z7147 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z609,Z4416,Z609,Z609⟩,⟨(R u62 Z1510 62),(R Z5509 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2254,(R Z6831 u68 68),Z2254,Z2254⟩,⟨(R (R Z3094 u28 28) u64 64),Z7278,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z799,Z4644,Z799,Z799⟩,⟨Z1757,(R Z5632 u96 96),Z1757,Z1757⟩,⟨(R u63 Z2413 63),Z6904,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3472,Z7481,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3763,(R Z7744 u28 28),(R (R Z87 u68 68) u74 74)⟩,⟨Z1100,(R (R Z5018 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1942,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1942,Z1942⟩,⟨Z2633,(R Z7055 u74 74),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z342 7),Z4199,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5300 u56 56) u120 120),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2083,(R Z6757 u68 68),Z2083,Z2083⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7189,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z652,(R (R (R Z4459 u56 56) u96 96) u120 120),Z652,Z652⟩,⟨(R (R Z1602 u96 96) u127 127),Z5540,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6851 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u62 Z3193 62),Z7303,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4724 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,Z5667,Z1792,Z1792⟩,⟨Z2472,Z6926,Z2472,Z2472⟩,⟨Z3550,(R Z7522 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,Z7772,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5048 u56 56) u120 120),Z1129,Z1129⟩,⟨Z1971,(R (R Z5850 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2656,(R Z7075 u74 74),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z427 65),Z4314,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R Z5432 u96 96),Z1374,Z1374⟩,⟨Z2159,(R Z6784 u68 68),Z2159,Z2159⟩,⟨(R u57 Z2945 57),Z7220,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4532,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1689 65),Z5572,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2342 u125 125),(R Z6868 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,Z7400,Z3333,Z3333⟩⟩,⟨⟨Z917,Z4956,Z917,Z917⟩,⟨Z1826,(R (R Z5699 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2497,Z6955,Z2497,Z2497⟩,⟨Z3617,(R Z7595 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R Z7689 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z983 20),(R (R Z4982 u96 96) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1855,Z5736,Z1855,Z1855⟩,⟨(R u121 Z2548 121),(R Z6996 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z297,Z3876,Z7810,Z297⟩,⟨(R u71 Z1175 71),(R Z5240 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),(R Z6723 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u20 Z2686 20),(R (R Z7128 u28 28) u74 74),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u12 Z551 12),Z4379,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1471 u61 61),(R (R Z5470 u56 56) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2212,(R Z6811 u68 68),Z2212,Z2212⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7261,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4596 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R Z5611 u96 96),Z1741,Z1741⟩,⟨(R u126 Z2386 126),(R Z6892 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,Z7456,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,Z7725,(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R Z5003 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R (R Z5771 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2605,(R Z7039 u74 74),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z330 71),(R Z4071 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1253 57),Z5271,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2058,(R (R Z6742 u68 68) u74 74),Z2058,Z2058⟩,⟨(R u117 Z2761 117),(R Z7154 u74 74),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z628,(R Z4428 u96 96),Z628,Z628⟩,⟨Z1553,(R Z5513 u96 96),Z1553,Z1553⟩,⟨(R u12 Z2258 12),(R Z6836 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3107,Z7287,Z3107,Z3107⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4663 u56 56) u120 120),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1761,(R (R (R Z5640 u56 56) u96 96) u120 120),Z1761,Z1761⟩,⟨Z2431,Z6909,Z2431,Z2431⟩,⟨Z3505,Z7490,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R Z7752 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5027 u107 107),Z1105,Z1105⟩,⟨Z1952,(R Z5809 u107 107),Z1952,Z1952⟩,⟨Z2638,(R Z7060 u74 74),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z363 71),Z4211,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R Z5418 u96 96),Z1355,Z1355⟩,⟨(R u57 Z2095 57),(R Z6762 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2818 126),Z7194,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z663,(R Z4478 u107 107),Z663,Z663⟩,⟨Z1609,Z5545,Z1609,Z1609⟩,⟨Z2308,(R Z6855 u68 68),Z2308,Z2308⟩,⟨(R u126 Z3207 126),Z7326,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4926,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R Z5673 u107 107),Z1814,Z1814⟩,⟨(R Z2480 u64 64),Z6931,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3577,Z7562,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,Z7778,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z5210,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,(R (R Z5957 u68 68) u74 74),Z1975,Z1975⟩,⟨Z2660,(R Z7080 u74 74),Z2660,Z2660⟩⟩,⟨⟨(R Z436 u74 74),(R Z4320 u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1381,(R Z5436 u96 96),Z1381,Z1381⟩,⟨Z2164,(R Z6788 u68 68),Z2164,Z2164⟩,⟨(R u121 Z2955 121),Z7225,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4548,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5588 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2347 u125 125),(R Z6875 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z7412,Z3372,Z3372⟩⟩,⟨⟨Z954,(R (R Z4963 u56 56) u120 120),Z954,Z954⟩,⟨Z1830,Z5711,Z1830,Z1830⟩,⟨Z2501,Z6968,Z2501,Z2501⟩,⟨Z3632,Z7603,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7700,(R u65 Z20 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4986 u96 96),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1865,(R (R Z5750 u56 56) u120 120),Z1865,Z1865⟩,⟨Z2566,Z7010,Z2566,Z2566⟩⟩,⟨⟨(R u7 Z317 7),Z3880,Z7824,(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),(R Z5245 u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2021 71),(R Z6728 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2706,(R (R Z7134 u28 28) u74 74),Z2706,Z2706⟩⟩,⟨⟨(R u12 Z559 12),(R Z4388 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1490,Z5482,Z1490,Z1490⟩,⟨Z2245,(R Z6816 u68 68),Z2245,Z2245⟩,⟨(R u57 Z3034 57),Z7266,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z761,(R (R (R Z4610 u56 56) u107 107) u120 120),Z761,Z761⟩,⟨Z1749,(R (R Z5618 u96 96) u107 107),Z1749,Z1749⟩,⟨(R u126 Z2393 126),(R Z6896 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z7461,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7734 u28 28),(R u1 Z39 1)⟩,⟨Z1076,Z5007,Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z5777,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2611 u122 122),(R Z7044 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z334,(R Z4088 u107 107),Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2071,(R (R Z6746 u68 68) u74 74),Z2071,Z2071⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7165 u74 74),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z635,(R (R Z4435 u96 96) u107 107),Z635,Z635⟩,⟨(R u63 Z1562 63),(R (R (R Z5518 u56 56) u96 96) u120 120),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u12 Z2262 12),(R (R Z6841 u28 28) u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3118 u122 122),Z7293,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4683 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5654 u107 107),Z1765,Z1765⟩,⟨(R Z2451 u127 127),Z6916,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3512,Z7499,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R Z7760 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,Z5034,Z1115,Z1115⟩,⟨Z1957,(R (R Z5820 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2644,(R Z7064 u74 74),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z370 71),Z4223,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R Z5422 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6771 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7200,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z678,(R (R Z4503 u56 56) u120 120),Z678,Z678⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5553 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2319 u61 61),(R Z6859 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7349,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z895 90),Z4930,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1818,Z5682,Z1818,Z1818⟩,⟨Z2486,(R Z6936 u28 28),Z2486,Z2486⟩,⟨Z3593,Z7575,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z269,Z3858,Z7787,Z269⟩,⟨(R u7 Z1146 7),(R (R Z5219 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6333,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2664,(R Z7096 u74 74),Z2664,Z2664⟩⟩,⟨⟨Z493,(R Z4334 u107 107),Z493,Z493⟩,⟨Z1388,(R Z5441 u96 96),Z1388,Z1388⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6793 u68 68),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z2962 121),Z7241,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4559,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5593 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2356 62),(R Z6880 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,Z7420,Z3380,Z3380⟩⟩,⟨⟨(R Z964 u84 84),Z4968,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,(R Z5718 u107 107),Z1834,Z1834⟩,⟨Z2505,Z6975,Z2505,Z2505⟩,⟨Z3644,Z7613,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7707,(R u65 Z24 65)⟩,⟨Z1044,Z4992,Z1044,Z1044⟩,⟨(R Z1869 u68 68),(R Z5756 u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2584,Z7023,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z321 71),Z3885,Z7830,(R u71 Z321 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5259 u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2035,(R (R Z6733 u68 68) u74 74),Z2035,Z2035⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7142 u74 74),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4400,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5492,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2250,(R Z6822 u68 68),Z2250,Z2250⟩,⟨(R (R Z3069 u107 107) u127 127),Z7273,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z774,Z4624,Z774,Z774⟩,⟨Z1753,(R Z5625 u96 96),Z1753,Z1753⟩,⟨Z2402,(R Z6900 u74 74),Z2402,Z2402⟩,⟨Z3452,Z7469,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7739 u28 28),(R u1 Z44 1)⟩,⟨Z1088,Z5013,Z1088,Z1088⟩,⟨Z1928,(R Z5791 u107 107),Z1928,Z1928⟩,⟨Z2620,(R Z7048 u74 74),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4110 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R (R Z5289 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),(R Z6753 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z2789 62),Z7173,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z647,(R Z4447 u96 96),Z647,Z647⟩,⟨Z1590,(R Z5533 u107 107),Z1590,Z1590⟩,⟨Z2285,(R (R Z6846 u28 28) u68 68),Z2285,Z2285⟩,⟨(R Z3123 u122 122),Z7298,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4699 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5663 u107 107),Z1787,Z1787⟩,⟨Z2458,(R Z6922 u28 28),Z2458,Z2458⟩,⟨Z3525,Z7515,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z194,Z3792,(R Z7765 u28 28),Z194⟩,⟨(R Z1124 u94 94),Z5040,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1963,(R (R Z5835 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2648,(R Z7071 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z398 1),Z4232,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨Z2145,(R Z6779 u68 68),Z2145,Z2145⟩,⟨(R u57 Z2937 57),Z7211,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z693,(R Z4518 u107 107),Z693,Z693⟩,⟨(R u1 Z1666 1),Z5560,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,(R Z6864 u68 68),Z2332,Z2332⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7367,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z908 90),Z4935,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1822,Z5691,Z1822,Z1822⟩,⟨Z2490,Z6940,Z2490,Z2490⟩,⟨Z3613,Z7584,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z289,Z3862,Z7792,Z289⟩,⟨(R u71 Z1161 71),Z5230,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R (R Z6713 u68 68) u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2669,(R Z7102 u74 74),Z2669,Z2669⟩⟩,⟨⟨(R Z540 u76 76),Z4352,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,(R Z5455 u107 107),Z1392,Z1392⟩,⟨Z2194,(R Z6797 u68 68),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7246,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4578 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5600 u96 96),Z1723,Z1723⟩,⟨(R u62 Z2364 62),(R Z6884 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,Z7437,Z3386,Z3386⟩⟩,⟨⟨Z969,Z4972,Z969,Z969⟩,⟨Z1838,Z5725,Z1838,Z1838⟩,⟨(R u57 Z2515 57),Z6979,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,Z7627,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z7674,(R u1 Z13 1)⟩,⟨(R u20 Z977 20),(R Z4979 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1849,Z5732,Z1849,Z1849⟩,⟨(R u121 Z2542 121),Z6990,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z3873,Z7799,Z294⟩,⟨(R u71 Z1171 71),(R Z5237 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),(R Z6719 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2680,(R Z7124 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u12 Z547 12),Z4362,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1461,(R Z5464 u107 107),Z1461,Z1461⟩,⟨Z2207,(R (R Z6808 u28 28) u68 68),Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R Z7254 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4592 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R (R Z5608 u96 96) u107 107),Z1735,Z1735⟩,⟨(R u126 Z2380 126),(R Z6889 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R Z7450 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z7716,(R u65 Z29 65)⟩,⟨Z1054,Z4997,Z1054,Z1054⟩,⟨(R Z1897 u53 53),(R (R Z5765 u56 56) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2598,Z7035,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z327 71),Z4064,Z7848,(R u71 Z327 71)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R Z2054 u56 56),(R (R Z6739 u68 68) u74 74),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2751 117),(R Z7148 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z620,(R Z4422 u96 96),Z620,Z620⟩,⟨(R u62 Z1515 62),(R Z5510 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2255 12),(R Z6832 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7283,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4652,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1758,(R Z5633 u96 96),Z1758,Z1758⟩,⟨(R u63 Z2417 63),Z6905,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3500,Z7483,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7746 u28 28),Z88⟩,⟨Z1101,(R Z5021 u107 107),Z1101,Z1101⟩,⟨Z1949,(R Z5800 u107 107),Z1949,Z1949⟩,⟨Z2634,(R Z7056 u74 74),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z343 7),Z4207,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5301,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),(R Z6759 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7191,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z653,(R (R (R Z4460 u56 56) u96 96) u120 120),Z653,Z653⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5542 u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6852 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7320,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4923,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R (R Z5669 u56 56) u120 120),Z1794,Z1794⟩,⟨(R Z2475 u64 64),Z6927,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,Z7535,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,Z7773,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,(R (R Z5854 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2657,(R Z7076 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z4316,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5433 u96 96),Z1375,Z1375⟩,⟨Z2160,(R Z6785 u68 68),Z2160,Z2160⟩,⟨(R u57 Z2946 57),Z7222,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4541 u56 56) u120 120),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5574 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2344 u125 125),(R Z6869 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,Z7402,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z921 20),Z4958,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1827,(R (R Z5705 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2498,Z6960,Z2498,Z2498⟩,⟨Z3618,Z7598,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R Z7690 u28 28),(R u1 Z17 1)⟩,⟨(R u20 Z986 20),(R Z4983 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1856,(R (R Z5740 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7002,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z298,Z3877,Z7813,Z298⟩,⟨Z1177,(R Z5241 u96 96),Z1177,Z1177⟩,⟨(R u71 Z2016 71),(R Z6725 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2694,(R (R Z7130 u28 28) u74 74),Z2694,Z2694⟩⟩,⟨⟨(R u12 Z553 12),Z4380,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1484,(R Z5474 u107 107),Z1484,Z1484⟩,⟨Z2242,(R Z6813 u68 68),Z2242,Z2242⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7262,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4598 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R (R (R Z5614 u56 56) u96 96) u120 120),Z1743,Z1743⟩,⟨(R u126 Z2388 126),(R Z6893 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3439,Z7457,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,Z7727,(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),Z5004,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),Z5772,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2607 u122 122),(R Z7040 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4072 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5274 u56 56) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2061,(R (R Z6743 u68 68) u74 74),Z2061,Z2061⟩,⟨(R u117 Z2764 117),(R Z7155 u74 74),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z629,(R Z4430 u96 96),Z629,Z629⟩,⟨Z1554,(R Z5514 u96 96),Z1554,Z1554⟩,⟨Z2259,(R Z6837 u68 68),Z2259,Z2259⟩,⟨Z3115,Z7288,Z3115,Z3115⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4664 u56 56) u120 120),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1762,(R (R (R Z5644 u56 56) u96 96) u120 120),Z1762,Z1762⟩,⟨(R (R Z2448 u107 107) u127 127),Z6911,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3508,(R Z7491 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R Z7754 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5029,Z1108,Z1108⟩,⟨Z1953,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1953,Z1953⟩,⟨Z2640,(R Z7061 u74 74),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z364 71),Z4212,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨(R u121 Z2115 121),(R Z6764 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2825,Z7195,Z2825,Z2825⟩⟩,⟨⟨Z667,Z4486,Z667,Z667⟩,⟨Z1614,Z5546,Z1614,Z1614⟩,⟨Z2310,(R Z6856 u68 68),Z2310,Z2310⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7329,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z859,Z4927,Z859,Z859⟩,⟨(R Z1815 u107 107),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2482,Z6932,Z2482,Z2482⟩,⟨Z3579,Z7569,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z247,Z3837,Z7779,Z247⟩,⟨(R u7 Z1141 7),Z5211,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,(R Z6021 u68 68),Z1976,Z1976⟩,⟨Z2661,(R Z7082 u74 74),Z2661,Z2661⟩⟩,⟨⟨(R u12 Z444 12),Z4322,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1384,(R Z5437 u96 96),Z1384,Z1384⟩,⟨Z2167,(R Z6789 u68 68),Z2167,Z2167⟩,⟨(R u121 Z2956 121),Z7227,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4554 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R (R Z5589 u96 96) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2348,(R Z6876 u68 68),Z2348,Z2348⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z956,Z4964,Z956,Z956⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨Z2502,Z6969,Z2502,Z2502⟩,⟨Z3635,Z7604,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7701,(R u65 Z21 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R (R Z4988 u56 56) u96 96) u120 120),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1866 u68 68),(R Z5753 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2576,Z7016,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z318 71),Z3881,Z7825,(R u71 Z318 71)⟩,⟨(R u20 Z1199 20),Z5250,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2022 71),(R Z6729 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7135 u28 28) u74 74),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z561 12),Z4391,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5485 u56 56) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2246 12),(R Z6817 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3046 121),Z7267,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1750,(R (R Z5619 u96 96) u107 107),Z1750,Z1750⟩,⟨(R u126 Z2394 126),(R Z6897 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,Z7464,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R Z7736 u28 28),(R u1 Z40 1)⟩,⟨Z1077,(R (R Z5009 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1919,(R (R Z5780 u56 56) u120 120),Z1919,Z1919⟩,⟨(R Z2612 u122 122),(R Z7045 u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4091,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5283 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2074,(R Z6749 u68 68),Z2074,Z2074⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7167 u74 74),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z641,(R Z4439 u96 96),Z641,Z641⟩,⟨(R u63 Z1563 63),(R Z5519 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2279,(R (R Z6843 u28 28) u68 68),Z2279,Z2279⟩,⟨(R Z3119 u122 122),Z7294,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4684 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z5656,Z1773,Z1773⟩,⟨(R (R Z2452 u107 107) u127 127),Z6918,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3515,Z7508,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3786,(R Z7761 u28 28),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1118,Z5036,Z1118,Z1118⟩,⟨Z1959,Z5821,Z1959,Z1959⟩,⟨Z2645,(R Z7068 u74 74),Z2645,Z2645⟩⟩,⟨⟨(R Z386 u68 68),Z4226,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1364 u28 28),Z5423,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R Z6772 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2863 117),Z7203,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z680,(R (R Z4504 u56 56) u120 120),Z680,Z680⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2320 u61 61),(R Z6860 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7357 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z897,Z4931,Z897,Z897⟩,⟨Z1819,(R (R Z5684 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2487,Z6937,Z2487,Z2487⟩,⟨Z3595,(R Z7578 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z270,Z3859,Z7788,Z270⟩,⟨(R u7 Z1148 7),(R Z5222 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6337,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2665,(R (R Z7097 u28 28) u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u12 Z500 12),Z4339,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1389,Z5443,Z1389,Z1389⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6794 u68 68),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2963 121),Z7243,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4562,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R (R (R Z5595 u56 56) u96 96) u120 120),Z1706,Z1706⟩,⟨(R u62 Z2358 62),(R Z6881 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,Z7421,Z3382,Z3382⟩⟩,⟨⟨(R Z966 u84 84),Z4969,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,(R Z5720 u107 107),Z1835,Z1835⟩,⟨Z2506,Z6976,Z2506,Z2506⟩,⟨Z3645,Z7614,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z7708,(R u65 Z25 65)⟩,⟨(R Z1046 u53 53),(R Z4993 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1870 u68 68),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2585,Z7024,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z322 71),Z3886,Z7832,(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5260,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2041,(R (R Z6734 u68 68) u74 74),Z2041,Z2041⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7143 u74 74),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4404,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1499 u125 125),(R (R Z5496 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2251 12),(R Z6827 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3071,Z7275,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z777 12),Z4627,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1754,(R Z5626 u96 96),Z1754,Z1754⟩,⟨(R u63 Z2404 63),Z6901,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3454,Z7470,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7741 u28 28),(R u65 Z67 65)⟩,⟨Z1097,Z5014,Z1097,Z1097⟩,⟨Z1930,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1930,Z1930⟩,⟨Z2623,(R Z7049 u74 74),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4111 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z5292,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),(R (R Z6754 u28 28) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z2790 62),Z7175,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z649,(R Z4448 u96 96),Z649,Z649⟩,⟨Z1591,Z5534,Z1591,Z1591⟩,⟨(R Z2289 u107 107),(R (R Z6847 u28 28) u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u62 Z3188 62),Z7299,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4700 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5664,Z1788,Z1788⟩,⟨Z2459,Z6923,Z2459,Z2459⟩,⟨Z3528,Z7518,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R Z7766 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),Z5042,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1966,Z5838,Z1966,Z1966⟩,⟨Z2649,(R (R Z7072 u28 28) u74 74),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4241 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1370,(R (R Z5428 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2147,(R Z6780 u68 68),Z2147,Z2147⟩,⟨(R u57 Z2939 57),Z7216,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4519 u107 107),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z5563 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2334,(R Z6865 u68 68),Z2334,Z2334⟩,⟨Z3319,Z7384,Z3319,Z3319⟩⟩,⟨⟨Z909,Z4952,Z909,Z909⟩,⟨Z1823,Z5693,Z1823,Z1823⟩,⟨Z2491,Z6941,Z2491,Z2491⟩,⟨Z3614,Z7585,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z290,Z3863,Z7793,Z290⟩,⟨(R u71 Z1163 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z6715 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u20 Z2670 20),(R Z7103 u74 74),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4357 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1393,Z5456,Z1393,Z1393⟩,⟨Z2196,(R Z6801 u68 68),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7248 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4579 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5601 u96 96),Z1724,Z1724⟩,⟨(R u62 Z2365 62),(R Z6885 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z7441,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z971 20),Z4973,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1844,Z5726,Z1844,Z1844⟩,⟨(R u57 Z2516 57),Z6981,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3656,Z7628,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36599 ok36599)
