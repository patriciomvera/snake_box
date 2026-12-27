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
private def s29792 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900883859898412) (lf 155653) (lf 155653)) (node (lf 90673421184014633310388236) (lf 1117002666804314176) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5302214727) (lf 7674566193072293806102) (lf 5302214727) (lf 5302214727)) (lf 130857051963562)) (node (node (lf 112711552966797) (lf 8264916049926136627228) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 14227783764) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 6125057710773940551712) (lf 1777753) (lf 1777753)) (lf 1153058409375531192)) (node (node (lf 1269787) (lf 6863008545114027376684) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 6493929530858903093260) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 828755801064947750) (lf 14832803997) (lf 14832803997)) (lf 3309867)) (node (node (lf 1008894837821505680) (lf 1008906378532094006) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933703852103) (lf 720658405899026452) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076771388835266596) (lf 1044949475108126800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375457))) (node (node (node (lf 1597579) (lf 981886979388424203) (lf 1597579) (lf 1597579)) (node (lf 4228259887) (lf 136347495612480) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 7305703369191469744150) (lf 1712209) (lf 1712209)) (lf 16040911023)) (node (node (lf 1433759) (lf 7822257242551085383708) (lf 1433759) (lf 1433759)) (node (lf 135801968320663) (lf 14630469718) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 7453277327278972731424) (lf 6510288969) (lf 6510288969)) (lf 17249009888)) (node (node (lf 1286173) (lf 981879282807078956) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 8191048000041778364428) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160269275294) (lf 7674701309857208188966) (lf 123160269275294) (lf 123160269275294)) (lf 3350935)) (node (node (lf 15235113123) (lf 1026920777310191670) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 909815090625380372) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118569510) (lf 8560226103384309628990) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3309929))) (node (node (node (lf 13221601413) (lf 13690830855) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 8560145016600784257046) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 135255098540210)) (node (node (lf 1450129) (lf 1116978477548437532) (lf 1450129) (lf 1450129)) (node (lf 104466155389082) (lf 8486529217773582450784) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765570287955624935450) (lf 7674728328156437577760) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3211535)) (node (node (lf 1302559) (lf 8412670155297269645356) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 8191102043237306908684) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490641) (lf 7969885246033140170794) (lf 141302345490641) (lf 141302345490641)) (lf 3293511)) (node (node (lf 127005875298467) (lf 1008908577555349562) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698537163) (lf 114361557975060) (lf 14698537163) (lf 14698537163)) (node (lf 8781695141208057757862) (lf 8191327260602071187536) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539321))) (node (node (node (lf 1155211) (lf 1117012563684425818) (lf 1155211) (lf 1155211)) (node (lf 3959840787) (lf 8265123241897275113548) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632852) (lf 8781623039076013375510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943)) (node (node (lf 5704491029) (lf 116558702215196) (lf 5704491029) (lf 5704491029)) (node (lf 105015911309471) (lf 747674506507747340) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241869901) (lf 7010510435711887654948) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 12819095707) (lf 837769590544482358) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 8191210129628363997196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806307) (lf 7969885249331675054128) (lf 6778806307) (lf 6778806307)) (lf 3391829)) (node (node (lf 102816082665643) (lf 8486457139288823463994) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 999913472794427412) (lf 121509793849541) (lf 121509793849541)) (lf 136904835899593) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 100059853537291) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 1026932871938015296) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 8781370837496880168982) (lf 7449731143) (lf 7449731143)) (lf 7315497005)) (node (node (lf 7527046286980976582794) (lf 9150359765465805717532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512784544503480342) (lf 119860995244116) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401685) (lf 6494001599448057430048) (lf 5973401685) (lf 5973401685)) (lf 761917)) (node (node (lf 85232590957989897410068490) (lf 7822239236948668891180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 7674521151578461880332) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 7305703377987562766374) (lf 53332690034775) (lf 53332690034775)) (lf 3522861)) (node (node (lf 2885984291) (lf 1116992771199598646) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 999881586956746772) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062977070778040516) (lf 1044957171689521246) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3514795))) (node (node (node (lf 873787397950750852) (lf 112159514787904) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449468971) (lf 1117012562409111616) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 8191147084731138834454) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974931)) (node (node (lf 1187857) (lf 8412553052910864777244) (lf 1187857) (lf 1187857)) (node (lf 16644513974) (lf 1117015860944044118) (lf 16644513974) (lf 16644513974)) (node (lf 136904298930389) (lf 8560081971703559094304) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 18143888187405) (lf 11543248940) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 7010483400919983849484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 8781505954281794551846) (lf 53332690018385) (lf 53332690018385)) (lf 3473729)) (node (node (lf 11611185315) (lf 8412724203990356328502) (lf 11611185315) (lf 11611185315)) (node (lf 15638077641) (lf 855774093314916372) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 8781695118660283990078) (lf 131407277777095) (lf 131407277777095)) (lf 3482023))) (node (node (node (lf 581639) (lf 981901273039798283) (lf 581639) (lf 581639)) (node (lf 4362477613) (lf 125357748158536) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 8560172038198548529174) (lf 6107619411) (lf 6107619411)) (lf 991351)) (node (node (lf 14027202705) (lf 7822338307344378200092) (lf 14027202705) (lf 14027202705)) (node (lf 4094124077) (lf 126459138850916) (lf 4094124077) (lf 4094124077)) (node (lf 122610379350171) (lf 7969885240535582031904) (lf 122610379350171) (lf 122610379350171)) (lf 3326223)) (node (node (lf 6375612447) (lf 11543429164) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 7453250294686092181516) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 855785096081817648) (lf 123709890896033) (lf 123709890896033)) (lf 3244363)) (node (node (lf 126456052433063) (lf 1116994970222854202) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535388921925) (lf 972881979022753812) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 8560289168072744091736) (lf 1908841) (lf 1908841)) (lf 3391869))) (node (node (node (lf 1155085) (lf 15033524320) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 8412724216084984234060) (lf 1466515) (lf 1466515)) (node (lf 120960776315090) (lf 7305631313796454940698) (lf 120960776315090) (lf 120960776315090)) (lf 1693419988264583272)) (node (node (lf 5838921751) (lf 8265123215508996046876) (lf 5838921751) (lf 5838921751)) (node (lf 105015844126878) (lf 855760899175251980) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510321693) (lf 7010555471708161441828) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 14966841503) (lf 837769592020877366) (lf 14966841503) (lf 14966841503)) (node (lf 113812943986883) (lf 7674737324360576057356) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789603) (lf 8191327243009885143088) (lf 15369789603) (lf 15369789603)) (lf 3408215)) (node (node (lf 12550774955) (lf 1116994970223034426) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 1044953867785797652) (lf 114912724033677) (lf 114912724033677)) (lf 136355080093896) (lf 954848888546885643)))) (node (node (node (node (lf 548899) (lf 12214255623) (lf 548899) (lf 548899)) (node (lf 792728653582860428) (lf 981901273039798336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 7305658333195195957270) (lf 14966989007) (lf 14966989007)) (lf 15906676941)) (node (node (lf 81605370723245044590002182) (lf 7822239228152575868956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 9150593983432754987092) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901719) (lf 8191102054232423186464) (lf 8120901719) (lf 8120901719)) (lf 1941725)) (node (node (lf 120409073885339) (lf 7527109346167288709164) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 6272586616372495335436) (lf 15235342531) (lf 15235342531)) (node (lf 6376087583) (lf 909828290939273254) (lf 6376087583) (lf 6376087583)) (lf 3424567)) (node (node (lf 11208532131) (lf 8265060179407863906358) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 891797393312530452) (lf 14027399367) (lf 14027399367)) (node (lf 1062977070777794724) (lf 8560172060188781084734) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 123151745286155) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 1117015860944044096) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 972878684648833046) (lf 123709085573325) (lf 123709085573325)) (lf 679987)) (node (node (lf 3288604689) (lf 918820090991345692) (lf 3288604689) (lf 3288604689)) (node (lf 11584834534455804051482) (lf 16643981398) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123159866671304) (lf 7231979448788838760480) (lf 123159866671304) (lf 123159866671304)) (lf 3383707)) (node (node (lf 88521223397517) (lf 918828887755554860) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853827) (lf 7674566187574735667212) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600517712) (lf 8560226090190170095654) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178821)) (node (node (lf 15369347237) (lf 125356540198966) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 792726996127137812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 7969903275824812474438) (lf 131407143526567) (lf 131407143526567)) (lf 3539315))) (node (node (node (lf 1638532) (lf 119852807929867) (lf 1638532) (lf 1638532)) (node (lf 11879694508) (lf 8265096220299510841420) (lf 11879694508) (lf 11879694508)) (node (lf 14698569923) (lf 7674755344256643710998) (lf 14698569923) (lf 14698569923)) (lf 974951)) (node (node (lf 1812127763) (lf 8412634117704157593628) (lf 1812127763) (lf 1812127763)) (node (lf 4094009373) (lf 792710508083281932) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 7969930276531855818784) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 4228112407) (lf 119858310889516) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 7010555458514021908492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191888) (lf 7305766433879904206896) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490125)) (node (node (lf 7046832167) (lf 8043699252721969889338) (lf 7046832167) (lf 7046832167)) (node (lf 42336231399437) (lf 936856480001851412) (lf 42336231399437) (lf 42336231399437)) (lf 66527500738633) (lf 3506557))) (node (node (node (lf 81000834017446539126980612) (lf 15435874315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 125358016593996) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 828753601236353050) (lf 52232775721031) (lf 52232775721031)) (lf 136905775325369)) (node (node (lf 12215050386) (lf 8412724189696705167388) (lf 12215050386) (lf 12215050386)) (node (lf 35738356162593) (lf 936825693675880460) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 1044936279626416164) (lf 15101305051) (lf 15101305051)) (lf 3260711)) (node (node (lf 53330676293661) (lf 8486340043499488362550) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177416278210) (lf 8191264172823892541452) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1859779) (lf 891817192172601406) (lf 1859779) (lf 1859779)) (lf 3391835)) (node (node (lf 6862972516324592599178) (lf 123157785346106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 7010456384819777716246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906463915) (lf 819749693805658123)))) (node (node (node (node (lf 1335429) (lf 102263910039610) (lf 1335429) (lf 1335429)) (node (lf 1062946280693858444) (lf 1117009263874179136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 8560036930209727168534) (lf 16040714443) (lf 16040714443)) (lf 7449927759)) (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 7674611234566125731872) (lf 66526426865737) (lf 66526426865737)) (lf 210014640652350)) (node (node (lf 8043492070650799079562) (lf 9150422824656682041388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 7305604284502109274124) (lf 1613893) (lf 1613893)) (node (lf 123160269373646) (lf 1044936279760633894) (lf 123160269373646) (lf 123160269373646)) (lf 3391803)) (node (node (lf 11476983971) (lf 8412670160794827784246) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 792721498568917012) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731273252903) (lf 8560181067388035842110) (lf 57731273252903) (lf 57731273252903)) (lf 3424615))) (node (node (node (lf 1155205) (lf 954875276826345483) (lf 1155205) (lf 1155205)) (node (lf 11745452199) (lf 8265060189303468556360) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 7453340372176197894166) (lf 123709085556881) (lf 123709085556881)) (lf 2023603)) (node (node (lf 10805715085) (lf 1008892084880932892) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 9150593986731289870426) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 8191210140623480274976) (lf 52232909905947) (lf 52232909905947)) (lf 3260685)) (node (node (lf 120957017759898) (lf 112161729380396) (lf 120957017759898) (lf 120957017759898)) (node (lf 125908377182403) (lf 7969732107153134878732) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212065) (lf 8781650069469870669862) (lf 123710025212065) (lf 123710025212065)) (lf 3162439)) (node (node (lf 1368103) (lf 918836583665762362) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 936845484885409812) (lf 13893214411) (lf 13893214411)) (node (lf 131407143297191) (lf 8781587036667273412678) (lf 131407143297191) (lf 131407143297191)) (lf 3424633))) (node (node (node (lf 106507) (lf 1008926169741606923) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1008918473160179788) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 8191291199919214952470) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647)) (node (node (lf 12013756563) (lf 8043735265026314502172) (lf 12013756563) (lf 12013756563)) (node (lf 4362592311) (lf 675616911396077580) (lf 4362592311) (lf 4362592311)) (node (lf 990912328639266970) (lf 8191327234213792120864) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315)) (node (node (lf 10805829783) (lf 125355869110316) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 7231979437793722482700) (lf 1630279) (lf 1630279)) (node (lf 9445746396616225063072) (lf 8191210149419573297200) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3260753)) (node (node (lf 162734700625956) (lf 954865381355978810) (lf 162734700625956) (lf 162734700625956)) (node (lf 100344827939109294114897932) (lf 1071965570347876372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13282196222757368004680) (lf 3408255))) (node (node (node (lf 112711552868493) (lf 774704902110019612) (lf 112711552868493) (lf 112711552868493)) (node (lf 1507506) (lf 981901273039814740) (lf 1507506) (lf 1507506)) (node (lf 52232641372183) (lf 8560145018799807512602) (lf 52232641372183) (lf 52232641372183)) (lf 1153058410315186392)) (node (node (lf 5972877333) (lf 8486529180390187106332) (lf 5972877333) (lf 5972877333)) (node (lf 1441187618913386528) (lf 1071933684510261260) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305045) (lf 7969876235535350530084) (lf 15101305045) (lf 15101305045)) (lf 3424553)) (node (node (lf 123705863938193) (lf 918834384642506806) (lf 123705863938193) (lf 123705863938193)) (node (lf 1646665) (lf 8191327223218675843084) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 1044939579503476798) (lf 57731139018789) (lf 57731139018789)) (lf 3539291)) (node (node (lf 24741897609229) (lf 136351925076026) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 828750302432985110) (lf 5436465227) (lf 5436465227)) (lf 130857723248842) (lf 954857684640038923))))) (node (node (node (node (node (lf 286725) (lf 1026915282369413164) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651596) (lf 112155958018112) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989323) (lf 7969714098252183502870) (lf 6375989323) (lf 6375989323)) (lf 1941613)) (node (node (lf 6346382602072256233604) (lf 8412490002516081475612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437260579116744491030) (lf 1117009263874195540) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348821) (lf 6493992592248802672672) (lf 53332287348821) (lf 53332287348821)) (lf 958573)) (node (node (lf 50031738724379) (lf 819749694476828716) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570617411) (lf 7010438364923710062604) (lf 5570617411) (lf 5570617411)) (node (lf 14832738461) (lf 7231889380094826070054) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 123156108132496) (lf 1026920777310011446) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874311) (lf 792716001010696212) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304034852) (lf 999917876880851032) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408225))) (node (node (node (lf 1335443) (lf 1026922976333217803) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 1008926169741606976) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 7453277321781414592534) (lf 53331750395977) (lf 53331750395977)) (lf 131407076245678)) (node (node (lf 1695903) (lf 837755298369716252) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 1117012562409111638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 7674638256163890004000) (lf 8120967257) (lf 8120967257)) (lf 3195139)) (node (node (lf 18143888236565) (lf 1008900880973955116) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 8781343810401557757964) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610177917086) (lf 7969849215037097885734) (lf 122610177917086) (lf 122610177917086)) (lf 3375425)) (node (node (lf 8338730055520019054755) (lf 12214517814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 936836688792256532) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777123) (lf 8191327250706466537534) (lf 131407277777123) (lf 131407277777123)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 13690830859) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 1008916274136924232) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 8781505945485701529622) (lf 1728595) (lf 1728595)) (lf 991349)) (node (node (lf 1712273) (lf 8412616103305648078876) (lf 1712273) (lf 1712273)) (node (lf 102816283967642) (lf 125359358771296) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765561280206010400794) (lf 7969876233336327274528) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244303)) (node (node (lf 2214846491) (lf 116559775957036) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 828755799320117260) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025113761) (lf 8560181056392919564330) (lf 123710025113761) (lf 123710025113761)) (lf 3342663)) (node (node (lf 100067236438178) (lf 1026922976333267002) (lf 100067236438178) (lf 100067236438178)) (node (lf 14698504387) (lf 882809985133166612) (lf 14698504387) (lf 14698504387)) (node (lf 9076843046387410583718) (lf 8560262142076933308496) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3187075))) (node (node (node (lf 1269899) (lf 1026943867054456839) (lf 1269899) (lf 1269899)) (node (lf 1499315) (lf 8412697194487219961932) (lf 1499315) (lf 1499315)) (node (lf 102762974726246480931749908) (lf 8560289131788860375062) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136356019617974)) (node (node (lf 5704425477) (lf 1008892084881113116) (lf 5704425477) (lf 5704425477)) (node (lf 860289795624386718) (lf 765688905285664780) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869853) (lf 7010528450110397169700) (lf 6241869853) (lf 6241869853)) (lf 3391773)) (node (node (lf 14966579355) (lf 7379535399074901999670) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 8560145011103226118156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 8191246178216592326704) (lf 15504023779) (lf 15504023779)) (lf 3424597)) (node (node (lf 11745468587) (lf 116560715481146) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1044949469739221012) (lf 112713566560397) (lf 112713566560397)) (lf 136355080093924) (lf 819740897712504843)))) (node (node (node (node (lf 286731) (lf 100064886784054) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 13690830912) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 7010501420816051503126) (lf 7449862223) (lf 7449862223)) (lf 1941733)) (node (node (lf 7527046286980775231620) (lf 6863008536317934354460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091763) (lf 8412724220483030745172) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769431) (lf 828753601639006240) (lf 66526963769431) (lf 66526963769431)) (lf 1711431637323710524)) (node (node (lf 102815008792731) (lf 8264961094718503436332) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 7969669056758351577100) (lf 15235326147) (lf 15235326147)) (node (lf 6510338139) (lf 855785095410728998) (lf 6510338139) (lf 6510338139)) (lf 3309873)) (node (node (lf 2886000675) (lf 109963377180726) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 1044917583901540372) (lf 119310502125765) (lf 119310502125765)) (node (lf 1062977070778040484) (lf 7305793463174249873470) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539297))) (node (node (node (lf 1089541) (lf 116553870213131) (lf 1089541) (lf 1089541)) (node (lf 4228243495) (lf 1026943867054456896) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 8560081966206000955414) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974899)) (node (node (lf 2214731789) (lf 8486340029205837201436) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 15301640278) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 855785095008075808) (lf 136903762026697) (lf 136903762026697)) (lf 3449251)) (node (node (lf 51129505521677) (lf 1116987273641459756) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681115941660810297348) (lf 7231844329804901122060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018337) (lf 7674737338654227218470) (lf 53332690018337) (lf 53332690018337)) (lf 3506497)) (node (node (lf 125905692565667) (lf 8486511180285328752694) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 972867685371379732) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777063) (lf 7674737355146901635140) (lf 131407277777063) (lf 131407277777063)) (lf 3359091))) (node (node (node (lf 1179780) (lf 1026937269984591883) (lf 1179780) (lf 1179780)) (node (lf 4362477585) (lf 126457259802696) (lf 4362477585) (lf 4362477585)) (node (lf 14698586323) (lf 7969885235038023893014) (lf 14698586323) (lf 14698586323)) (lf 8121147495)) (node (node (lf 1204243) (lf 918820091662532636) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 136354743648356) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 8781541979780278698016) (lf 121510733373595) (lf 121510733373595)) (lf 3227927)) (node (node (lf 2080595991) (lf 1116987273641639980) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 7969759128750899150860) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345441489) (lf 972878686393663536) (lf 141302345441489) (lf 141302345441489)) (lf 3342667)) (node (node (lf 1035927981531652258) (lf 109963645616186) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928820162635) (lf 999903577189629972) (lf 59928820162635) (lf 59928820162635)) (node (lf 66527500755045) (lf 8781650096957661364312) (lf 66527500755045) (lf 66527500755045)) (lf 3416479))) (node (node (node (lf 42334217805837) (lf 1117015860944044039) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 8486511192379956658252) (lf 12550856883) (lf 12550856883)) (node (lf 118761551708356) (lf 7674566195271317061658) (lf 118761551708356) (lf 118761551708356)) (lf 1693419988264583256)) (node (node (lf 84023517546408279781031942) (lf 8412697168098940895260) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 882782497342128140) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820749) (lf 7969786163542802956324) (lf 6241820749) (lf 6241820749)) (lf 3277089)) (node (node (lf 1318945) (lf 8043618185729653817398) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 8191246158425383026700) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892579) (lf 8560262124484747264048) (lf 1892579) (lf 1892579)) (lf 3424599)) (node (node (lf 11745452195) (lf 8265123232001670463546) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1071975465952673812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136355080077512) (lf 954848892238331932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907620) (lf 1008922871206674496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040730831) (lf 7674593214670058078230) (lf 16040730831) (lf 16040730831)) (lf 15906676909)) (node (node (lf 1187979) (lf 8043600157037493141532) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 8486529211176512684116) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 8560036935707285307424) (lf 53332287332425) (lf 53332287332425)) (lf 17181802716)) (node (node (lf 120409073901723) (lf 8412553061706957799468) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 828747003226963980) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 936849888703545382) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473719)) (node (node (lf 11476967587) (lf 8412634131997808754742) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906183) (lf 936833390257324052) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 7674737351848366751806) (lf 1892455) (lf 1892455)) (lf 3457381))) (node (node (node (lf 2483200005) (lf 125351036977163) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 15301640256) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 1044936278686892054) (lf 123709085573321) (lf 123709085573321)) (lf 13651122103079349665842)) (node (node (lf 5436088337) (lf 954848888547180572) (lf 5436088337) (lf 5436088337)) (node (lf 11584834534455803985946) (lf 8412724223781565628506) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136354476007636) (lf 7453340377673756033056) (lf 136354476007636) (lf 136354476007636)) (lf 3178765)) (node (node (lf 121506840682651) (lf 8043699245025388494892) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571876035) (lf 7969714092754625363980) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517664) (lf 8781587019075087368230) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195205)) (node (node (lf 125905692565637) (lf 126456051843126) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175202411205714526218) (lf 855780690384781332) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127008828350631) (lf 8781560015069509140550) (lf 127008828350631) (lf 127008828350631)) (lf 3252619))) (node (node (node (lf 1638544) (lf 123151745466379) (lf 1638544) (lf 1638544)) (node (lf 97318457409680) (lf 8412670172889455689804) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 7969903249436533407766) (lf 14698569875) (lf 14698569875)) (lf 974935)) (node (node (lf 10403111059) (lf 8486421093999130017820) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 972865488294707232) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 8191291205416773091360) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490073)) (node (node (lf 6375596055) (lf 8412724198492798189612) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 7453277316283856453644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8302034753247350751392) (lf 7453340386469849055280) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178833)) (node (node (lf 7046832165) (lf 8412634134196832010298) (lf 7046832165) (lf 7046832165)) (node (lf 44535388872717) (lf 909835981346619412) (lf 44535388872717) (lf 44535388872717)) (lf 8121032805) (lf 3539325))) (node (node (node (lf 81000834017453136398098442) (lf 16643981323) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550824083) (lf 9150611993433217990732) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 7010555466210603302938) (lf 52232775720983) (lf 52232775720983)) (lf 141303956185273)) (node (node (lf 12215107735) (lf 8486511165991677591580) (lf 12215107735) (lf 12215107735)) (node (lf 1441187619047702576) (lf 972854491231715340) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832853205) (lf 7674701308757696561188) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 6510092321) (lf 102266795671606) (lf 6510092321) (lf 6510092321)) (node (lf 126457260597442) (lf 8560199054298754662412) (lf 126457260597442) (lf 126457260597442)) (node (lf 1859747) (lf 936853188446388286) (lf 1859747) (lf 1859747)) (lf 3440987)) (node (node (lf 1417261) (lf 9150593969139103825978) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 7969687076654419230742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040878251) (lf 837764092583575563)))) (node (node (node (node (lf 1597573) (lf 918836583665713163) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 119852807929920) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 7453250300183650320406) (lf 14966972615) (lf 14966972615)) (lf 7449927727)) (node (node (lf 1302667) (lf 9150404801462079504412) (lf 1302667) (lf 1302667)) (node (lf 135802102669463) (lf 136353669906516) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 7010555469509138186272) (lf 5973385289) (lf 5973385289)) (lf 210014640521278)) (node (node (lf 8043618172539944263818) (lf 918828887084367916) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 46734412128323) (lf 7453178237092054122508) (lf 46734412128323) (lf 46734412128323)) (node (lf 1008928926708908190) (lf 1071957877524906022) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506491)) (node (node (lf 12013854883) (lf 8486457137089800208438) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 855771894291628052) (lf 128107132035269) (lf 128107132035269)) (node (lf 61029808136231) (lf 8781541996272953114686) (lf 61029808136231) (lf 61029808136231)) (lf 3457383))) (node (node (node (lf 1351813) (lf 112155958018059) (lf 1351813) (lf 1351813)) (node (lf 12819226795) (lf 8412634141893413404744) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 7674701301061115166742) (lf 123709085524113) (lf 123709085524113)) (lf 1859795)) (node (node (lf 11879456909) (lf 1026906483658850332) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 125358956118106) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 8560145022098342395936) (lf 52232909840411) (lf 52232909840411)) (lf 3293453)) (node (node (lf 990879889489084556) (lf 9150503889449974857772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747322053) (lf 828753600296828940) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025179345) (lf 7010555475006696325162) (lf 123710025179345) (lf 123710025179345)) (lf 3211591)) (node (node (lf 6912532515) (lf 954865381221597242) (lf 6912532515) (lf 6912532515)) (node (lf 120410282221763) (lf 972874282441244692) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805189808295) (lf 8191327255104513048646) (lf 135805189808295) (lf 135805189808295)) (lf 3449251))) (node (node (node (lf 221195) (lf 1026940568519524363) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 1035940071327055948) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 8560226081394077073430) (lf 51133264076869) (lf 51133264076869)) (lf 7986667575)) (node (node (lf 14161240211) (lf 8265096193911231774748) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 693631310173995020) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 8560262115688654241824) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 12819112095) (lf 9150611975841031946284) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 7305766414088694906892) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859683) (lf 8560145030894435418160) (lf 1859683) (lf 1859683)) (lf 3293521)) (node (node (lf 1400875) (lf 8043735281518988918842) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 936859778536783892) (lf 114912724082885) (lf 114912724082885)) (lf 136904835916005) (lf 3441023))) (node (node (node (lf 95118293049477) (lf 7527046286976412385308) (lf 95118293049477) (lf 95118293049477)) (node (lf 1458340) (lf 1008922871206690900) (lf 1458340) (lf 1458340)) (node (lf 65426780905495) (lf 7453376403172240179226) (lf 65426780905495) (lf 65426780905495)) (lf 1153058410315186360)) (node (node (lf 5972959255) (lf 125354795368476) (lf 5972959255) (lf 5972959255)) (node (lf 1597507) (lf 6051207673089068548108) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 7969885242734605287460) (lf 15101305037) (lf 15101305037)) (lf 3457321)) (node (node (lf 88521290514576) (lf 954863182198341686) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120453701) (lf 8560262104693537964044) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304280644) (lf 1044943977549987910) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277151)) (node (node (lf 26941055082509) (lf 954873077803057216) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 7010483406417541988374) (lf 5436465223) (lf 5436465223)) (lf 130857723248810) (lf 94563771711499))))) (node (node (node (node (node (lf 548869) (lf 11543085063) (lf 548869) (lf 548869)) (node (lf 90673421238057828838834188) (lf 981896874993221696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731147) (lf 8191075027137100775446) (lf 7449731147) (lf 7449731147)) (lf 7315693645)) (node (node (lf 7526974222789667537028) (lf 8486276978811053899804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 8265123246295321624660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 7969732118148251156512) (lf 48934106603593) (lf 48934106603593)) (lf 893021)) (node (node (lf 85231410240267290920763402) (lf 7379517379178834346028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 7231799293808627335180) (lf 13356277955) (lf 13356277955)) (node (lf 8265136760400524181660) (lf 828759099599880230) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391789)) (node (node (lf 123156108116112) (lf 1035927976698970166) (lf 123156108116112) (lf 123156108116112)) (node (lf 57730333745223) (lf 855766396733407252) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108474425509) (lf 1044953873154637912) (lf 128108474425509) (lf 128108474425509)) (lf 3440993))) (node (node (node (lf 1597587) (lf 12482723851) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 1026940568519524416) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 7674638250666331865110) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 958515)) (node (node (lf 1695919) (lf 8043618171436002656284) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 1026943867054456918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 7969786161343779700768) (lf 8120901705) (lf 8120901705)) (lf 3227907)) (node (node (lf 18143888236557) (lf 1026915279751872556) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021381) (lf 6272613637970259607564) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 8191210143922015158310) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 1351717) (lf 8412697182392592056374) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 972865486348091412) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608643239) (lf 8560262132181328658494) (lf 128108608643239) (lf 128108608643239)) (lf 3309935))) (node (node (node (lf 188423) (lf 1117004867103031372) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 13422477384) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 7453367393773962166294) (lf 5839167571) (lf 5839167571)) (lf 958565)) (node (node (lf 11879587985) (lf 8486403079600620503068) (lf 11879587985) (lf 11879587985)) (node (lf 855786745484361882) (lf 126458870415456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765570287405265141786) (lf 7453376406470775062560) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260687)) (node (node (lf 2214846487) (lf 981879282807259180) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 7010528436916257636364) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490593) (lf 7969903260431649685546) (lf 141302345490593) (lf 141302345490593)) (lf 3162443)) (node (node (lf 126455515504802) (lf 1035930175722225722) (lf 126455515504802) (lf 126455515504802)) (node (lf 8043708269824413548682) (lf 891817184522125332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266164902) (lf 8781623070961850581072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3219847))) (node (node (node (lf 1400971) (lf 1026943869671735392) (lf 1400971) (lf 1400971)) (node (lf 1532083) (lf 8486484170782192386124) (lf 1532083) (lf 1532083)) (node (lf 119311307530437) (lf 7010483408616565243930) (lf 119311307530437) (lf 119311307530437)) (lf 2039929)) (node (node (lf 1237015) (lf 10469687324) (lf 1237015) (lf 1237015)) (node (lf 105015844192430) (lf 792710503452540940) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321749) (lf 7969759141945038684196) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 12819095703) (lf 7527109351664846848054) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 7453367388276404027404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876195) (lf 7969930285327948841008) (lf 1876195) (lf 1876195)) (lf 3490133)) (node (node (lf 102815948431523) (lf 9150539925943575281722) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849485) (lf 1071971067906097172) (lf 121509793849485) (lf 121509793849485)) (lf 128108541542600) (lf 837755296490422283)))) (node (node (node (node (lf 548875) (lf 954863182198259723) (lf 548875) (lf 548875)) (node (lf 130303739125925) (lf 1117004865827602496) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 828753600967917590) (lf 14027448523) (lf 14027448523)) (lf 1941709)) (node (node (lf 253969) (lf 819740898383806492) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 8486511196778003169364) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 7010510433512864399392) (lf 6510288983) (lf 6510288983)) (lf 2105581)) (node (node (lf 102814874558611) (lf 100067101294636) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 8559964867118130970636) (lf 13624729795) (lf 13624729795)) (node (lf 6510338135) (lf 882806693175001126) (lf 6510338135) (lf 6510338135)) (lf 3359031)) (node (node (lf 3422871587) (lf 7822338321638029361206) (lf 3422871587) (lf 3422871587)) (node (lf 13490512069) (lf 855768595756695572) (lf 13490512069) (lf 13490512069)) (node (lf 1044961022799544484) (lf 7674728344649111994430) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 5771886603) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 1035951066443415616) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632368042000) (lf 8781442895090918227990) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 811091)) (node (node (lf 3288473613) (lf 102265050841116) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 15435874390) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930377) (lf 936849888300892192) (lf 136904298930377) (lf 136904298930377)) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 8043681230626878980140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115943860034904068) (lf 7305631306099873546252) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 8191246172719034187814) (lf 53332689952801) (lf 53332689952801)) (lf 3522881)) (node (node (lf 15369281699) (lf 123157516910646) (lf 15369281699) (lf 15369281699)) (node (lf 8560262142083443769540) (lf 101166210138132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 135805324288167) (lf 7969885260326791331908) (lf 135805324288167) (lf 135805324288167)) (lf 3391859))) (node (node (node (lf 13422952580) (lf 14227767307) (lf 13422952580) (lf 13422952580)) (node (lf 11215908654132681342992) (lf 136352864600136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 8560181045397803286550) (lf 14295916739) (lf 14295916739)) (lf 8121147479)) (node (node (lf 1812111379) (lf 8043699236229295472668) (lf 1812111379) (lf 1812111379)) (node (lf 4362575917) (lf 136354877866086) (lf 4362575917) (lf 4362575917)) (node (lf 122610245066907) (lf 7674755349754201849888) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 4228112411) (lf 8265123224305089069100) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 8191120057635816423436) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345441441) (lf 1044936280431722544) (lf 141302345441441) (lf 141302345441441)) (lf 3391821)) (node (node (lf 3288653861) (lf 7822338323837052616762) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921869) (lf 1044939574134423572) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047274597) (lf 8781695136252470034526) (lf 7047274597) (lf 7047274597)) (lf 3441021))) (node (node (node (lf 80999653353768227677749252) (lf 15301640199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 123158993305676) (lf 12282388643) (lf 12282388643)) (node (lf 120960574963908) (lf 7969714100451206758426) (lf 120960574963908) (lf 120960574963908)) (lf 1693419988130267224)) (node (node (lf 100066162565266) (lf 119857237147676) (lf 100066162565266) (lf 100066162565266)) (node (lf 860289795624386718) (lf 891789696731086860) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 8191147092427720228900) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 4362346525) (lf 8264979114614571089974) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 8781541968785162420236) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007363) (lf 8560289146082511536176) (lf 15504007363) (lf 15504007363)) (lf 3490135)) (node (node (lf 12550791339) (lf 8412697184591615311930) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 5903651740395191353366) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040960227) (lf 981870486713761803)))) (node (node (node (node (lf 1138821) (lf 12214951990) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907596) (lf 1026937269984591936) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 7969741119849947774998) (lf 13893198023) (lf 13893198023)) (lf 15906480301)) (node (node (lf 1302673) (lf 8264961085922410414108) (lf 1302673) (lf 1302673)) (node (lf 135802505339063) (lf 125358553464916) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769429) (lf 6494019613846566944800) (lf 66526963769429) (lf 66526963769429)) (lf 7449862207)) (node (node (lf 120409073868947) (lf 8486340038001930223660) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 7010456379322219577356) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 972878685722574886) (lf 123710025195727) (lf 123710025195727)) (lf 3522871)) (node (node (lf 12013838499) (lf 112162400469046) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 972862187813158932) (lf 14564270279) (lf 14564270279)) (node (lf 61029942616135) (lf 7969885257028256448574) (lf 61029942616135) (lf 61029942616135)) (lf 3506533))) (node (node (node (lf 4630683653) (lf 524299) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 15435874368) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 7231979443291280621590) (lf 123709085556937) (lf 123709085556937)) (lf 2023651)) (node (node (lf 5436219409) (lf 85767678853148) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 8486511200076538052698) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354476007624) (lf 7674701306558673305632) (lf 136354476007624) (lf 136354476007624)) (lf 3195149)) (node (node (lf 121506572230797) (lf 8265060173910305767468) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 7010501415318493364236) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944727638820388896) (lf 8191327237512327004198) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227973)) (node (node (lf 15369281669) (lf 136351656640566) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500821782538) (lf 882802288551657492) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805726941383) (lf 7969930297422576746566) (lf 135805726941383) (lf 135805726941383)) (lf 3375481))) (node (node (node (lf 13422952580) (lf 125351037157387) (lf 13422952580) (lf 13422952580)) (node (lf 11879694480) (lf 8486457149184428113996) (lf 11879694480) (lf 11879694480)) (node (lf 981901281160872082) (lf 8560199059796312801302) (lf 981901281160872082) (lf 981901281160872082)) (lf 974903)) (node (node (lf 12013723795) (lf 112160655638556) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 855780694075883568) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867162) (lf 8560226086891635212320) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162395)) (node (node (lf 6375858207) (lf 123156845821996) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 7969786150348663422988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005191840) (lf 7674701315354766327856) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211601)) (node (node (lf 1333122667527847972) (lf 112162668904506) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 51132458639373) (lf 936857579513495572) (lf 51132458639373) (lf 51132458639373)) (lf 7047258185) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 16644137080) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416606373) (lf 126457528238156) (lf 12416606373) (lf 12416606373)) (node (lf 48934106488855) (lf 7305703371390492999706) (lf 48934106488855) (lf 48934106488855)) (lf 141303956054201)) (node (node (lf 100066162565266) (lf 123155772080156) (lf 100066162565266) (lf 100066162565266)) (node (lf 1441187619047702560) (lf 999876089398591500) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832853197) (lf 7969849213937586257956) (lf 14832853197) (lf 14832853197)) (lf 3375401)) (node (node (lf 87046201075363972919820304) (lf 9150422830154240180278) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457663258823) (lf 8781559983183671934988) (lf 126457663258823) (lf 126457663258823)) (node (lf 1876069) (lf 972881985465417790) (lf 1876069) (lf 1876069)) (lf 3473755)) (node (node (lf 26941055131685) (lf 125356808634426) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 8559982887014198624278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040681643) (lf 918828887084204043)))) (node (node (node (node (lf 1204363) (lf 954865381221548043) (lf 1204363) (lf 1204363)) (node (lf 3288719403) (lf 123151745466432) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 7010555464011580047382) (lf 16040714439) (lf 16040714439)) (lf 1648378493358686254)) (node (node (lf 1433739) (lf 837755296893321244) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 1026940568519524438) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 7231916398394055458848) (lf 8120901717) (lf 8120901717)) (lf 210014103650366)) (node (node (lf 8043618171440365453450) (lf 954857684640202796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042021443) (lf 7674539165976971395084) (lf 55531042021443) (lf 55531042021443)) (node (lf 123160269373598) (lf 7231979452087373643814) (lf 123160269373598) (lf 123160269373598)) (lf 3522875)) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 882793492458504212) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 7969930293024530235454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539303))) (node (node (node (lf 1613957) (lf 981896874993221643) (lf 1613957) (lf 1613957)) (node (lf 16040452267) (lf 954873077937373256) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 7969849206241004863510) (lf 941365585509941392) (lf 941365585509941392)) (lf 1859763)) (node (node (lf 14026940557) (lf 1035913683047809052) (lf 14026940557) (lf 14026940557)) (node (lf 104466155454634) (lf 126458467762266) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287955625001034) (lf 7305793446681575456800) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326221)) (node (node (lf 120956816408716) (lf 954857684774584364) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840344261) (lf 7010510422517748121612) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490649) (lf 7969786166841337839658) (lf 141302345490649) (lf 141302345490649)) (lf 3227975)) (node (node (lf 6912663591) (lf 102260353269818) (lf 6912663591) (lf 6912663591)) (node (lf 13758980291) (lf 1044931877552914452) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 8560289158177139441734) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473785))) (node (node (node (lf 352267) (lf 14630469643) (lf 352267) (lf 352267)) (node (lf 3691405347) (lf 13690912844) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 8191327228716233981974) (lf 48933972254741) (lf 48933972254741)) (lf 16712130791)) (node (node (lf 945853788618670227) (lf 8412670146501176623132) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 96111964126363120197550110) (lf 720652908340871180) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321755) (lf 8781623044573571514400) (lf 6510321755) (lf 6510321755)) (lf 3293467)) (node (node (lf 14966595743) (lf 126455380754476) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 7453340366678639755276) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913040483) (lf 7453376415266868084784) (lf 6913040483) (lf 6913040483)) (lf 3342673)) (node (node (lf 90067113590792198824411146) (lf 8265096210403906191418) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 972888576092618772) (lf 121510062301387) (lf 121510062301387)) (lf 128108608659657) (lf 3473791))) (node (node (node (lf 112710479093893) (lf 7822194192156302082076) (lf 112710479093893) (lf 112710479093893)) (node (lf 1507492) (lf 1026937269984608340) (lf 1507492) (lf 1507492)) (node (lf 103367511432038939215151174) (lf 8191327230915257237530) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153058410315055288)) (node (node (lf 5972959253) (lf 126454307012636) (lf 5972959253) (lf 5972959253)) (node (lf 4765294659) (lf 6124994649384040972300) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 7969930278730879074340) (lf 15101304989) (lf 15101304989)) (lf 3522857)) (node (node (lf 1008894837821505680) (lf 100061330014262) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 8781650055176219508748) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304280612) (lf 1071965575314260038) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3318163)) (node (node (lf 90671650296583557193433100) (lf 1008916274136809536) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6376005711) (lf 7305631311597431685142) (lf 6376005711) (lf 6376005711)) (lf 130857723052202) (lf 981879282806915083))))) (node (node (node (node (node (lf 548871) (lf 11543085067) (lf 548871) (lf 548871)) (node (lf 90673421238059478307602444) (lf 1008918473160097856) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989319) (lf 8560009908611962896406) (lf 6375989319) (lf 6375989319)) (lf 7315693613)) (node (node (lf 7527046280383705464964) (lf 94568469331996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 8412697198885266473044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 8560027928508030550048) (lf 66526426882133) (lf 66526426882133)) (lf 892989)) (node (node (lf 85232590831888008332066826) (lf 7527091331768779194412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 7453160222693544607756) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 7010555472807673069606) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 2617548835) (lf 12214337590) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 936831191234035732) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909316706469) (lf 1071975470918910040) (lf 125909316706469) (lf 125909316706469)) (lf 3490145))) (node (node (node (lf 1597603) (lf 112155286831115) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 14630469696) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 7969786155846221561878) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974947)) (node (node (lf 927837191354318986) (lf 8264979100320919928860) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16711622839) (lf 15033172054) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493385) (lf 8191147090228696973344) (lf 123709622493385) (lf 123709622493385)) (lf 3318163)) (node (node (lf 15944730714125) (lf 1035922479140831276) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 6493974566855176880140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690051105) (lf 8560145025396877279270) (lf 53332690051105) (lf 53332690051105)) (lf 3440961)) (node (node (lf 6778363941) (lf 119858981978166) (lf 6778363941) (lf 6778363941)) (node (lf 14564335817) (lf 1044923081459761172) (lf 14564335817) (lf 14564335817)) (node (lf 135805726957799) (lf 8781623061066245931070) (lf 135805726957799) (lf 135805726957799)) (lf 3342703))) (node (node (node (lf 319495) (lf 116554004594699) (lf 319495) (lf 319495)) (node (lf 4362477615) (lf 119860189937736) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 7674728322658879438870) (lf 6107603027) (lf 6107603027)) (lf 958549)) (node (node (lf 14027071633) (lf 109961632350236) (lf 14027071633) (lf 14027071633)) (node (lf 4362575931) (lf 136354475212896) (lf 4362575931) (lf 4362575931)) (node (lf 122610379350219) (lf 7674737335355692335136) (lf 122610379350219) (lf 122610379350219)) (lf 3293455)) (node (node (lf 4228128799) (lf 1008900880974135340) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 7305676342096147333132) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890961569) (lf 8560262121186212380714) (lf 123709890961569) (lf 123709890961569)) (lf 3195211)) (node (node (lf 126456052375714) (lf 12482773050) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679437) (lf 936853181466918932) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 8781695128555888640080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375485))) (node (node (node (lf 1663115) (lf 15033171979) (lf 1663115) (lf 1663115)) (node (lf 1466531) (lf 119860458373196) (lf 1466531) (lf 1466531)) (node (lf 990910679573217476) (lf 7231844337501482516506) (lf 990910679573217476) (lf 990910679573217476)) (lf 13872496543863466164312)) (node (node (lf 5838725143) (lf 1116978477548617756) (lf 5838725143) (lf 5838725143)) (node (lf 105015844192414) (lf 101164465160204) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321741) (lf 828759099465662500) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 14966579351) (lf 7822257256844736544822) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 7453376395475658784780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 8191291214212866113584) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 11611234467) (lf 12482953274) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 999917870841004052) (lf 130306155323589) (lf 130306155323589)) (lf 1117020816129425608) (lf 85766202163211)))) (node (node (node (node (lf 286739) (lf 981884780365135883) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 116554004594752) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 7010510428015306260502) (lf 14027448519) (lf 14027448519)) (lf 1941677)) (node (node (lf 647215) (lf 7527091322972686172188) (lf 647215) (lf 647215)) (node (lf 101717107957911) (lf 123159530176596) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 7674593220167616217120) (lf 5973401673) (lf 5973401673)) (lf 2105565)) (node (node (lf 120407060603027) (lf 837764092986343468) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 8781325796003048243212) (lf 14161600707) (lf 14161600707)) (node (lf 6376087639) (lf 891813892429758502) (lf 6376087639) (lf 6376087639)) (lf 3408183)) (node (node (lf 6644097059) (lf 8043699250522946633782) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 882790193923571732) (lf 128107132035271) (lf 128107132035271)) (node (lf 1062975421309026468) (lf 7969876249829001691198) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 119852807749643) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 15033172032) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 855785094336987158) (lf 114912858317001) (lf 114912858317001)) (lf 811059)) (node (node (lf 5435957261) (lf 9150422815860589019164) (lf 5435957261) (lf 5435957261)) (node (lf 11584834534455804051498) (lf 1117019159478976598) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117015867454554312) (lf 1044936279357980704) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 7822338316140471222316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342723) (lf 7453205258689818394636) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332287299617) (lf 7969930279830390702118) (lf 53332287299617) (lf 53332287299617)) (lf 3547567)) (node (node (lf 11611185285) (lf 9150593966940080570422) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 855775192826560532) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 8191327254005001420868) (lf 128108608413863) (lf 128108608413863)) (lf 3424627))) (node (node (node (lf 13422952580) (lf 1117009265149542484) (lf 13422952580) (lf 13422952580)) (node (lf 97318457409680) (lf 8043735291414593568844) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 8781541974282720559126) (lf 14295916691) (lf 14295916691)) (lf 8121147447)) (node (node (lf 3422724115) (lf 8265060165114212745244) (lf 3422724115) (lf 3422724115)) (node (lf 4362575901) (lf 76973665845260) (lf 4362575901) (lf 4362575901)) (node (lf 122610245001371) (lf 7969903254934091546656) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 6375596059) (lf 8412697176895033917484) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 8781415867995595816972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345375905) (lf 7231979457584931782704) (lf 141302345375905) (lf 141302345375905)) (lf 3457357)) (node (node (lf 7046750245) (lf 918836584336949306) (lf 7046750245) (lf 7046750245)) (node (lf 59928551710789) (lf 1071961172301299732) (lf 59928551710789) (lf 59928551710789)) (lf 8121032807) (lf 3473789))) (node (node (node (lf 81000833945388945089052676) (lf 15301640203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 9150593979034708475980) (lf 12282388627) (lf 12282388627)) (node (lf 120960776315076) (lf 8191075029336124031002) (lf 120960776315076) (lf 120960776315076)) (lf 136905775456441)) (node (node (lf 10604437650) (lf 9150566931048665137180) (lf 10604437650) (lf 10604437650)) (node (lf 35738356260897) (lf 909804095509004300) (lf 35738356260897) (lf 35738356260897)) (node (lf 6241755165) (lf 855785095276511268) (lf 6241755165) (lf 6241755165)) (lf 3227943)) (node (node (lf 6509830173) (lf 8412553067204515938358) (lf 6509830173) (lf 6509830173)) (node (lf 113263121064130) (lf 7969903243938975268876) (lf 113263121064130) (lf 113263121064130)) (node (lf 15504007331) (lf 882809992917844030) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 12550758563) (lf 119859250413626) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 6493947550754970746902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040960171) (lf 10469212171)))) (node (node (node (node (lf 1204357) (lf 102258876825611) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 14227767360) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 8191102048734865047574) (lf 14966972619) (lf 14966972619)) (lf 1957999)) (node (node (lf 1433745) (lf 8412535038512355262492) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 9150611997831264501844) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 7453250305681208459296) (lf 6510288981) (lf 6510288981)) (lf 210014640652382)) (node (node (lf 6862900449933387776138) (lf 102266124582956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8338874188302428700867) (lf 7231817308207136849932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195679) (lf 999900283486847014) (lf 123710025195679) (lf 123710025195679)) (lf 3359035)) (node (node (lf 15235063971) (lf 8043735279319965663286) (lf 15235063971) (lf 15235063971)) (node (lf 15638012103) (lf 747685501624123412) (lf 15638012103) (lf 15638012103)) (node (lf 61029942616103) (lf 8191246185913173721150) (lf 61029942616103) (lf 61029942616103)) (lf 3539301))) (node (node (node (lf 4630814725) (lf 1138752) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 16643981376) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 7305766419586253045782) (lf 114912724066449) (lf 114912724066449)) (lf 2023635)) (node (node (lf 1187981) (lf 981870486714056732) (lf 1187981) (lf 1187981)) (node (lf 105015911276699) (lf 123159932829786) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 7969849211738563002400) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 87971467575436) (lf 8412634126500250615852) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907840311491) (lf 7453223273088327909388) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212113) (lf 8560289140584953397286) (lf 123710025212113) (lf 123710025212113)) (lf 3342661)) (node (node (lf 1026915284114751620) (lf 900822184887844922) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 909823886718533652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941351) (lf 8560226107782356140102) (lf 135805726941351) (lf 135805726941351)) (lf 3408249))) (node (node (node (lf 1138699) (lf 704523) (lf 1138699) (lf 1138699)) (node (lf 11879678096) (lf 116561923440716) (lf 11879678096) (lf 11879678096)) (node (lf 1744981) (lf 7969930271034297679894) (lf 1744981) (lf 1744981)) (lf 7986798679)) (node (node (lf 14161207443) (lf 9150503880653881835548) (lf 14161207443) (lf 14161207443)) (node (lf 4362592315) (lf 104465953628222) (lf 4362592315) (lf 4362592315)) (node (lf 999920078253801626) (lf 8781587015776552484896) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195163)) (node (node (lf 10805829787) (lf 9150593961442522431532) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 855785093665898508) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9445746397715736690848) (lf 7969849220534656024624) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244369)) (node (node (lf 162734700544036) (lf 9150503897146556252218) (lf 162734700544036) (lf 162734700544036)) (node (lf 100344827939107644646129676) (lf 999907975236206612) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121032777) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 6862963500321660567580) (lf 112710479126669) (lf 112710479126669)) (node (lf 12349489316) (lf 136353133035596) (lf 12349489316) (lf 12349489316)) (node (lf 52232641470535) (lf 8191147086930162090010) (lf 52232641470535) (lf 52232641470535)) (lf 136904835801273)) (node (node (lf 2214780949) (lf 9150593952646429409308) (lf 2214780949) (lf 2214780949)) (node (lf 1441187619047604256) (lf 1044912086343385100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853149) (lf 8560145024297365651492) (lf 14832853149) (lf 14832853149)) (lf 3408169)) (node (node (lf 123705863954589) (lf 900819985864589366) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457663250626) (lf 7969930265536739541004) (lf 126457663250626) (lf 126457663250626)) (node (lf 59930162520133) (lf 999903583229689918) (lf 59930162520133) (lf 59930162520133)) (lf 3490139)) (node (node (lf 26941055131661) (lf 126456320278586) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 6493974572352735019030) (lf 1695823) (lf 1695823)) (lf 15235375275) (lf 918828891312324652)))) (node (node (node (node (lf 1335435) (lf 102260353220619) (lf 1335435) (lf 1335435)) (node (lf 3288719399) (lf 704576) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 7231916392896497319958) (lf 16040845519) (lf 16040845519)) (lf 16040911055)) (node (node (lf 1695883) (lf 7527109337371195686940) (lf 1695883) (lf 1695883)) (node (lf 135802505322663) (lf 1035947767908483158) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 7305703374689027883040) (lf 66526963769417) (lf 66526963769417)) (lf 17249018081)) (node (node (lf 8043618172539877081226) (lf 94563771875372) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505183301) (lf 7969687071156861091852) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708908190) (lf 7305766428382346068006) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309887)) (node (node (lf 12013887651) (lf 1008906378532274230) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906181) (lf 891800691847462932) (lf 128107668906181) (lf 128107668906181)) (node (lf 108203214755541699262988326) (lf 8191291221909447508030) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3228009))) (node (node (node (lf 11074117765) (lf 1026932874555457612) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 8265096218100487585864) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 8191210135125922136086) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1728691)) (node (node (lf 1319057) (lf 10469507100) (lf 1319057) (lf 1319057)) (node (lf 104466155454618) (lf 136354072559706) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765570287955625000986) (lf 7453367399271520305184) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162383)) (node (node (lf 120957017759884) (lf 8043735273822407524396) (lf 120957017759884) (lf 120957017759884)) (node (lf 112713432342661) (lf 7453232280287582666764) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025179297) (lf 7453376411968333201450) (lf 123710025179297) (lf 123710025179297)) (lf 3260743)) (node (node (lf 88859811120685952352403462) (lf 981886979388473402) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698520779) (lf 104465953177620) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394278) (lf 8781650087062056714310) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506553))) (node (node (node (lf 614411) (lf 14630871130) (lf 614411) (lf 614411)) (node (lf 3959840803) (lf 1117004865827684428) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632900) (lf 8560262110191096102934) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743)) (node (node (lf 5704425491) (lf 8486457122796149047324) (lf 5704425491) (lf 5704425491)) (node (lf 105015911309487) (lf 738667307118788620) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869909) (lf 828753601907441700) (lf 6241869909) (lf 6241869909)) (lf 3326235)) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 7969849200743446724620) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778806339) (lf 7674737344151785357360) (lf 6778806339) (lf 6778806339)) (lf 3375445)) (node (node (lf 10994466657705893576714) (lf 8412670162993851039802) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323595) (lf 972891874627551252) (lf 130306155323595) (lf 130306155323595)) (lf 136904835915977) (lf 3506559))) (node (node (node (lf 112711552835717) (lf 8043555121041219354652) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 1035944469373567060) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 8560262112390119358490) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121531562716496056)) (node (node (lf 153937533730836) (lf 136349911810076) (lf 153937533730836) (lf 153937533730836)) (node (lf 5033730115) (lf 6272568601973985820684) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 8560226089090658467876) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 123156108132508) (lf 981884780365217846) (lf 123156108132508) (lf 123156108132508)) (node (lf 57729259987013) (lf 693636807732150292) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678058756990325784612) (lf 972891881070067792) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342687)) (node (node (lf 90673421238059478307651620) (lf 13422362688) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449747535) (lf 7453205264187376533526) (lf 7449747535) (lf 7449747535)) (lf 129757540335786) (lf 1008900880973791243))))))
set_option maxRecDepth 524288 in
private def p29792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1840444deb80c637aa08cc0630231045e0318116823b018c08e4e33861a38ca70ec03b1c39388e0618e229c4b00f47124f378ae200a2383c7a90e0d03b60ac80ec9e6b18541f545478a8e15343494f3382ba14fc0be4f318a7e05fa797c15d0a4525fe3078214887b031c21e471f8efa1c7a4b5c96b05ae25fa3a5c50d12891b56390874a8d671acc3e186d49e5b00941aa4f2b9e3609ea794c3950b793c9e0c881b69e4b025404c85229d470e0c7514f238076013a790c9c705b6261a78fc37908551b1616b897281231b140484f1d8072389a758c0391d613c6e01d8e269e3300ec7214f178072390a78ac0c91e2710440534f118032012a787cea900e13c2e44582d9113903b678580ec9e1b03bc785c0171c4d3c260628f0680ab00f402a4f07846e095277ac05d0d4d1afe04886bf0f863bd2782c6d70e753c0e18083b69e03190c17347478f8a1d1a77fc0650462029a77ec09903053bee11980a69df3053402d80d105021a9a77bc09904a93bd63a984268d931b240484ef38a5a3852778c3370b1d3bbe35f80908f5b1f2c3d6863292d30b644b44eed8a5a10aa775c0950142095274ec01301223a7435147018efa1c02774c16701dd1cd63d987348e871c843a14ea99d520242360c6c101213856048842b1c2a1afa773ced105f13a7e0c88e9e83bb0ab40ee4ee589ba112428484be8de305843784ee380ba0772770cec503aa3b7e37d87bc9dbb03147694ec58c863b1276dc2cd04920be276cc2c705ae0bca76bc7d90e331f2c38c4ed58eba1c8435e46bb8e021df435d4ed384660952768c7b90e4d1aa6354875c9d9f069413d4ecd8cd23b2e34587b70f961f2237dc7a90df519ae3218447093a137c33546ad8d5a1d92764c2331d213b1e72585329d8b19243344e778fb21dc63e587708f731eec3dc46c78d8e02423b6c76d0f121f7a3b0c7cb0ec11c5e1798e770e2d3b0e329850d0d353b060b082ec9d7f172c6ff4ebd84b60b6c1584ebb836e09ea75cc413014d3ade0b082e89d4f02dc7534e9782ca3a5a37fc1df01223a7437f4e418076390275ac18b0b3606fa377c7b30ddd3ace0b2829301e53ac605b804a8d4f011404886a701d53abe3eb87168d6b1f1435a4e038d361f563458e030fa93a6e2be86331d361e32756c7c50dfd3aae0a18125012201bc754c6bf0f861aca753c0610072020a752c7430d53024435486c88d871b0c0484ea381220d8c361873d8f661cf2379c6f30efa1d02750c30108f20d9a711c03b1c451c2e03386cb881a029a353c6cb0f661b0a126c0910d8e0934353870a9d3f08fc14881c28db71e8c36d46d78f8a1b5a747c0951d1d1ce63e187389d3b1f1436046f1846a0ba208dc06302351b3636687a30de13a6e3eb87aa9d331a9c3794e97852603b274ac3a100a1047e03180d3023d3a4e11f8e918322070a747c09705d13a3632486991be2199a1cec03d073937d6031811e8e2b106c29142e78c9237d2172c2e701420b92357c6af0e2906760cd819d0c813a2e07481bd18293a262558e878bbe19e2335c4610eca19ac356c6ad0f7d3a16274816f0a653a0e03b83f4825b040c09646b18f6a1ac43ea8e818c921a6a355c7b90d561c9c1794e7f84c609e273ec1691cda0ba273dc65f054e19f273cc7870d5a1cac17a4e778d621c8a73ac7230d621f547384e73832600fc0db4e718caa1a6a737c7230e1b1f5c3864e6d814a1482735c7610f961e0a734c6430cd5399e27a86929ccb03a414347af8f5e18ca372c6e50ec71eec3b1476f8ede1f5c37046d381b2190207fc0ff0d5a1b4a38dc7770f121c6a731c75f1cc31f5c3b74e5f8d561c441434e5d88fa396e3af87678fae1d9a72cc50300ee05e409d4e578cb6123472ac0e908fd394e11d81f09ca312a434f86789c9f183427a83bf07d539362988e4b8f721eec3c24e498b121a442334e478caa0b641424e458c8e1214222845e832b06540c982c29c8703040254e41875601422a7c30d0a9d38fe04a80990a3d013605f804c8e7f1cfc71ec7a30d9938ee04f80289c7319142c18e378d161e443dd87cc9c6b06540cb86409c6710541b74e318cf219741bb4e2f883e029a716c4fb07e138ae0ae851a8cff197433f4e29817e05640be4e27817e012a712c0bf074201320c2c4fb07e905fe0c2809502fd388e1d4804e9c4312b43404e1f8c2a1a4a70ec0c1009d386e1d1804e9c33031412a4e17884a1ce470ac7c30ea5383e11b86228a9f019c20a83c48a93153c2a486928a6f150429b86928a3b019c1838e0e8a33147405185189c2705742a184110a3d3846207839106e10e76061839d0099383e1ed840d0789383634582f30f921f2c3924e0b836a06b40144e098a061a4a703c4bd1c0b1a2c3b78e038fae1f1a700c19903e137fe32186690afa1edc3c7c7cb0f1d37f60ff8dfb8d161c1c3d487ce9bf318546fbc4fb0d2510ce219843b014d37d63348df38d3237c63da8def8fae1f526f6c6430c9a12443354deb81b604626f4c63b0c6e170c2de82410385379e6f38a8f090e2a9a6f3c48b092a2a026f2c6430c9e19aa6f1cde3058e0b3c4564de3917e0b2c4e34de1942e0b344a14ddf859e0b444944ddd917e0b344434ddb889a113c0144dd984b60b546ebc2c7055d37560cc82390395374e26e85091ba3112425e4dcf837a0752333c6430ccd) (ReplayFast.packedGroup 6 0x20fa5c6c63d04f52ca65948b8c850f193c1434b29a0ca2e6c0938b28a0d71c643874e5f9cbe1f6a5c6cb8d18c90a1e1438e6920d31abc3e050678a1612fa58ec12902462c723d1c7a30fb53f567ea87aaa013402422f4ecb8c863b2a5c6cb8d02522c52832c123024a2ba2831c1271665418611c81990389417e119905a833f067c0d08640a0bb1dc43c18532a0b706440e25059818a093a82bc59b06c941561e483d316b9414e3288698a0a30314827c15b014d4136062815d014d412e20e8374a09308c41049047832607c2822c2cd05e9313e1e683c915d5304673b84be8c57180430683c485133134627859718210a0e141862b05113b8e25d83b08d7707dc03686bb1dc5410e0a580d10209410611a82eaa07f1e1c3e6503d80ca08ec053503b8a9e40e630685faa06f03646fa5035808600a2819c56d20631984320502f843a06240fa81dea05b10242ca8362a057029404c81c50032013a1abc15f01a603d212bc41506ad083e10780bb010d094612b809704a140a62818081027d409e6f786969143228416789baa04b15742be5023888a120c230501b888a406a74dc55d1d3540862868ec3203f14cc80ec7870fbd406e2418ec308c240663b187daa02f13e423350158c9219aa809c33b08dd3fe63028ff8a023119c31d8588a01f08ec175500d8896119a805c4a920013fd61638ff486af0c341b8434f869e006c1ab50098eca1f32803c69f0d254016285900389ba14ca800c4f3089611a27ffc1111e793ff63b0878f0af618b422f4ffb89d63fe619183d6898b143c2624ff7889611b27fac2d705653fce0d8827a9fe3099413d4fef822204f27f4c4f50c9215941df84d31fd217e27f6c50d091614ca7f5c34108dd3fa630b85070d2d3f9e1328fe583d20b0a7f1c5650bf13f8616982be9fbf13d41df84d29fbb13dc08884d49c930d047244fdb8ad200a2260c50b09813f663b287bf1cd13f5e3b98fd58ec611827e9c6491cd13f4611d82e89f9f1ccc3aa4fcd82e614d27e5c5690ace00a27dcc4e91f713ece26f8fb29f933b4417a4fc782f205dc0534fc585a60bd27e1c1e90bf53b2e76586669f8307a415e4fbf83d23ef613282bc9f77069c1024fb980b601641678171025d3ede77287731f6b1ee47344fb3888e130a760c23b05723b027d8c0610172029a7d7c4f509b10e2e182838b06dd3eb635a873a9f5705740638f129f53011423c87a70e7e03aa7d3c56b0bf10b7611082f10d8e1c7c16e4fa589fa04fa65fcb2f07a632fa7d1c03901093e860af80d3022d3e7e30a83f28aaf165430e45538aae1a3c2a94f9d8182386e01e8e1a9f3706dc13382789f3302bc01883d300e13d463058f509f2f045c08d80db09a53e560ad81829f270e9c0294f378ae63cda7c8c4110a413e3e25b85229f1b3ac409b431186220c3c3204f8b846a3e127c4c44709793e1e13182769f0b032412a4f8388360dda7c0c3fd0e893dfe05d82549efb059c07a4f7b8c1a17fa7bcce6f05e53dde74b8f75802e012a7b9c01500953dc62b285889edf13743d54f6d814205ea7b5c2351c313da627f86929ecf0ab40a681049ecb0ba41758f6384d60b0a7b0c1a5042d3d7e11a82549ebb08d40b48f149eb7188c7acc56b0bfd3d5e29784249eab0bf41b04f41883e3d027a9c41b06e93d462b285fe9e9f15ac2e14f4d88360dba7a5c3d300dd3d261d180509e8f009c1a84f459c6a06da7a1c47901d53d0612186229e7f0c141bb4f3d84ca0b0a79dc2ab05c53c3e01d804a9e07166477cc2fd06c53bbe30782129ddb1cb43454eb5810e140c09c4eab84860ba2750c60d0d25377e71b85809bbb059407947d787f61f123e9c6af0c650fa605e83e9010d0c2e345872d05e90c2618583090c811f460a787448f9f090c17547cb8f9a1e1c29847c98cee17a2379c6f306c51f1602c8f0e8f8702ac75541dd80ba07723ddc3fd1dd91ece02f8f028f5f08ac77c47a980923ad23d3c4031d4115fe322857e8b0319142c0410580b60412038c05900e1077e02e81de820f016c083410980b604221b1c04906c501b602c806c8767017c1d9436180920d821b3c04906cd0d960248364837f011c0df40eb808a03aa1d8c05f07610ed602f83b480df0164037407380b201ca231c64708c511863238460876f017c1db46698c8619a2336c6430cd9117e323845e8f4b377c6ee45838c8a160a2bdc6450af515f6322857c8f471eec3d747998f761e623b5c7bb0ed51c463dd87108df31eec37c47918f761e423cfc7cb0f911d363e5874c8e0b1f2c38246e38f961b8a009c7b300251e263d9879e8e8b1f0c777472f8f861d12396c72f0e591c76397871c8e131cbc38446fd8e5e1bf2374c72f0dd11e1e3c487868eef1e243bb47658f121d923a8c7890ea11b9e3c486e68f371ea43cd474f8f521d3a3c9c7a90f251a963eb86a48e431c843d3477f8e421dfa3aec7210eb91cde39087368efb1df43d247a18efa1e823bdc7a30ef51bae3d186ea8d471f1435147338f8a1cca345c7d30d151f363e8868a8f931f2434547c78f8e1a2a3d8c7cf0d151eae3e6868a8c671ec431946a58f5618ca009c6a500251a8e35180129e730ab40a6822705b93a2632e8e889ca7019472943c580ce0f12045c0610115021e030808683e301940f84e0180ca3802042c0610109020e03080828113)) (q (ReplayFast.packedGroup 6 0x464e3cf91918f6e3b128c7c23104a946363db86669dc306f4770518b82e228da8c4c2db1d7a3b5c34c5141974a2f7c2968be68003088400050c78946431a7f4c60d1fd144e6203913880db02c40365081817e014a83ed08120f93ea60a98fa88aaf10242ab412d859604b2841c157210544463079140805f00bc88851878466439a868c14f21a142e627a90b8a0af102482b4f4b815e3d2a828c23520a1131622484c48983137426041dd844e07723ddc0b30f75461620087b28f5308a43d447a780921e9a847c4f9211d45fe27b917ea2ab13cc8aa51678336459a8a8c3f922a145160b19144a23f058c88f5113805a444a880c5032201424627d9090a307056407746b381a61aca8c0c2d91ce1408e27290229eef03047bb4e218d3e38827f1c60b1fc513360b184cc900718244014e01847238028bfc11109ad45f6088917b89aa18fc1615179883e08f4053517788360e2a8bac6ad1bd945560889154a2e712a433e51718ca61a5a80bc4a70896405a8b7c705040545b62e681a70c0e40928b5c233039145a62e681a70c0e1bde0eb90250f1e1bda8b3c28d038d45960c881c6a2c71594305858a8c5718ac2fd516184ca0afa8afc0bd0111432e0c590ca9143228416382cb1165418e26f84ed09d6233258fcb1f20c631b28aec4f908d1456e33085630b7945660608254899b036c2664fa3816e3e8a8abc193036d455622584d4825b138c09651538ade00a20c7c649031d454617f83c90761453e16182eca1b716a486d514d81b613446fa514b84a208c410b5149817e43a28a3c037071215e41945145882e440a74bc0d31d2d450e3068571077a17e2841c13321060462150c5c10b7a0a8407a514183d2084a89fc233038944f61108e15816a385289dc04101053f3e1c383d3006202bc1fd82fd1f9e437439d873d0e661d5c193849708493f3e1c383d3006202bc244848d064e3f3c2124a91891212342488a90a273016c0248471029e3a9486e40e785fa0fec1e980311f321f1435b80e70e7a0d8289bc0c121d144d60298051013244ce00d836ea26318142bd512f8aba1e0c3c0878f1bde15ec2ca8696a25b18146ff512b8a0604fa036c12900d944a6131827aa24f13fc236512589be111c22f4df18d2e37c473446ab8d5619b2891c53b224312dc28d511f899e046288ec4550c812c7e0948123163d446e3088e08a23318dc31f82a480db07ec036511789ea0fc2889c129222544561058082a22702ac03740cd806a0332888c1fb00e1443e2b18588a21b1d1c1d946a98d5210a2885c6ad0cd9437e3268e68a0e71ac476250278222437a352c4df20e5063e33390270f6906360c7818d0d4931a63568666965b158c2c547c380b61f0a2e2c7470dd917062e286350b812c6658c8c69024e2cb258cc12902462c62884c617220f192434b5105877e17e2881c4cf0a3d440630a808107e943fe16b8e80a1fb140423650a589e61a4a7d6c7610f06373627285329b7f181c8524dbd9f5a01ba69cc44508bd34d669a8475182d34de0df86cd01d534b66de8d371a5a165469c4dbd9b9a36f42cb8dbe9b9b16642cd8dcca1f7409c3c050f985b239c487bc2f321eb1cb43f050f389ee044409c50eba1d6395a878c209049d43be27b8692a1db158c2e150eb8ece1e02874c3ab00a5439e02590e58032070a871c5f50bee16f2870c63b0c7e068a86fc26b057d1ace0af80ee819b02bc0a7812709763d2c35980cca1bb0bf41be8360a19300e48644e95807a3a523a4c7350e91436e20e83709dfb028c77e50d98c3e435e2b585bca1ab0f8c35dc307078903360668127020d13362668df4800706740e14001855a07dc00181050002003c35d40038dba1b6c38086b903ba000c03650d38106382404350d18976042235dc21d0d75433e0a580d101d5433602281530d8d0c5618a8640a19708940df50c9816e013a381c1df0e061c8430e5087a10e1872863c173218b3f2433650c38ec61c9a3b7c76f025d42fe30290bea18311341a850bf863e17442bd50bd82b640f285dc62d08b2160280dc4e5203542e61df83f2a153158c85450b784d209ea85ac4dd0a1612f2859c61501020852858c333068a00a2796c0171e5942be30382cd034e092410350ad85b241127acc06700ca3d625bfc0e116fd42ae27680e120e942a62ee8588a14f162c31e8276a14b069c2c14f5b80ce01942fe809f013a019c0328f5aa147019c03184f709ad2c268518b0907922c12851c3cd07a2311a81fd03f0a65428621a8558a13f18fc13c509180ce01947a88061004200543069090a13b1d9422f509b89d6421284cc50307e120fe304883ea12f185c34c50958f3e424e3db866ca1230fcc1f8843506a5200e03380650c0a3d44401506d80c20194309906ca11f129c233508d8d220852845c06100c6140409e5089890e4212843c77d0d8d3dce0498f7285cf190c16d82e6a10b3ed43d5508389e205f2840c1f903ea2d4283fc09f0136019c031852109ad41f659a81f719d141ee3d590798f723f4a83bc06100c604f241fc06700ca181c41f5073888e1182732c06700c613cc8394b7f96fe2b640928b808cb7196c7325075888a12242305073889613622d1c5a30c8141c63d887930af5202e16d82d7101541be10a809d01260952836c1b1042d41967ad85fc8fab1f5434c483f9ea2) (ReplayFast.packedGroup 6 0x124c51849fb93f6126424a89fc9baf0b5c6eb4a8594f6143c54244a1892e128296fc9bb05b625ea4bac2d905ae25d296ec7110fb54b6e27e9006a5b305742904f9f8a063e7a96bcdf5026d4b560c18136a5a7096c968c1bd1c8d45ee30781b122f54b3e03a813aa59b3f1c05380751f494b2e22984d4a2f7085c10980751e0d426e321848721353d962b2860f03d217ec965811109ee45ec160824302d23d92965d2cb0aca183c0f485ff00ce17ec0408503233242cc1de8217046e06ac12a80c50052043409d52cb8aca183c0f485fb0bfe10641e283070362163a8cbd197220d4b169628a18a59312742488a0ea58f2a6c2448ab0a58b122451052c38cca4ada252c435094a127452052c1893a124449e43df87be1a4a95fc11109b12abe3288aaea57b025c04a82eaa5770c141b952b989c2304295bc265251939562878e54a553111c95452b589be13ac4c74c3181d230c2959ca8909c2295a50dc447088a286a72ac4491ca910a676a8428a563194c3b68696a55f0aa413b52ada1ea1a62955c65d2555398e73184bea5571a7c2568e86a1431a7c25690a0a553111455052a7864217546df51f9888e47e2218c4390862029a952c50108d14a8e2488aa4a5430b6460851538ada454a90dd21b00514a7e08882bea53b143c7f0529b866a11b294cc04306a2009c0db52978ca603a48c0876d8eda11fa94ac631097d3f863db87b50ee237bc7f084bea52702cc35f51ab8c9246aa83ccec320f21f6a928c2cd24a13ede2458fb6a52306947f85275a4ea0bca947ced508494a361548278a08b0b347769044a5170c8c1908a38a5130b64179477b81221dec28952878f621c1c0d3824924d647ea608c6530892143c608869aa4ff099493f5285956e137c54751fb859a47ea941c1010271407e80f869a85df3b0c1778532a5030b3477690aca4ff0a9c13c527d8632160287dd0fb0a6549ee285850d15411d2e285874aa4f3139426e8a88950f139426e8a86a4ef02fc09f50138956404a2cec1bd0b3949d6392870503fd49ce1668e0c97bb009c22a4a4386220dda51ecbdd18a603dc66740038482000a250c4a1091a28f224dc49b0912290a6f9cdf31cd13ede3268fb6a4e309243458e0d0e1249ae169926b03fd49be06b80f0a4db43ac298526b83b63ef2934c7251db5499e07b8532a3cf0b340b991e70d152a8e2868aa29f6b142c2728649092a3ed43b987db20ce3a0408082d322c149963dc91fea4c70a9c73f526182e640fa92fc1b504f5497650d82cd1289496e9259259808204f272bc4490a12395a92bd0b10b11403e161900f057d49561a2858ca4a713ac5365251849243e2722c1910b8531a63268c691c89493e2b1858ca1131934844524d82e60be2726ce4d1cd1492e09c813d0172021a818c5632061419e2239066a32b140c308807d232927ee4fd8a12a493092417949fb893e27ea923c4e509be288a922c4170a41490e91a82bca4830dbc2e050858c86421291fd22d057e48f60ad8138a4770afc16080652469252e246894aa473018c03282c09b3f48e46cf852f197148e62958529196948de65b8d9d0a5a368a91ac27104e600a2919cc8505e233aa918ce690c9e19344be522f830604ea916c139027a02e40c1522b8c6e119433c50f7a1ee1a628b8c50f22e148a62879106a44f170c2df841d06dd46d630891b4a44b46f416c90f6831f1434245818ea38f11248e352238f3e1c9417c4fad89063eb2910c50d1d092a762858a9ca43f139c26e8a62a43b0b64761521b8cc215bc32052198a1e142c554521789fe01f41fac34907e948562118530a42729a42708ab2a42322dc26e88b8a41f143c552520d8c7a0af2763cec71cd1482e18c846ca0f7190c83d520983ca085a903c26b05be0af273ace7505e9481690284e709d22342902ca6909de23c2901c4f308964806021846ca3ff142c3b987db09823f8674081011fc147f616c8e0ca3f7092470651f9889224f2162c26b05894276303879e8f2b42743ca4e838a063a0a8fbc135042d47268e48666a01318141919008a3eb124c190845ea3e71e4439351f1888e40228f7c3231ff9461e0609186a3db073457051eb8a1a1a5a8f4c4eb0f613f160b58fc49d7f15743258ebe9fb716442c5834b1fb5479e3968edaa03b143480e51e589a21902804c6472011478e24c8de4a2fb13dc8be431586260c528f0cdfb04091d4603587cd0ea20f5a8efd1df23c2232427388daa3c313a42778a50a3bf13ac27284ed119d477601f8084a3b705c418551d985b20bd28ebcffd21254756229811509a93eb62868fad2045474e286903ea3a336746ca837b1b1d473e13582e10579473615e81610231472e71b857ca3931edc3b88dd2a38f143c25e51c58ca6143c70151c382de22ea8e0c0a305d52a762868a9ca37f13fc1a4846c9dcf3b9c73451bd8caa0b6434c51bb8c4e199a8dcc463236f1d943ca4e059c0a3eca0d0c1a10326162a8cbd1970fb546d619e90a88883031c220510f8bb6443a53cc50b0a1a29e28d9c50b20e546c605a86bea35f038433551ad8142060a725ce4b0cd946ae3588e68a3530b5c4f351a78a1a14ca80ecec3203a37328d2c5c70b7e177c1b751a3886a12b42a851a18bbe16fa8cfc33d0b1d467602183f4a3370cfc1fa5199869606cc2c751978f723b128cac34b07e9))) (q (q (ReplayFast.packedGroup 6 0x4f3c4f584e911494f3e27184dd114d484690884e909c6288a91dc029022a48ea139c565004a07a41398fc31ea20b0c20c811507894f3603280671ea14f2e0f49111042e02ec04252ad85ae4ab498253c985a213a43cf53c78a0e3f7a3cec59f05061abc3ce53c58e721cc26dec0af26c20f346de53c38c9e3f22546c4a3151931de01a8c76a783183c2b585faa77f07a40f781b68b3b19642ce53bd858e38328c6c3af1f4d066e0e1819b04ed3ff67fe918c9e8f00647a353bb859a0bca9dcc61303622cb29dbc6130b154ed605f817ca09b107c826517f877e45fa9d9c2db0c9e41a62e7934f20d23b129d8c6050ba2475a0fcc16303f14d3e0de934e829f052c0a1814f18094ebe28591068edb194c3b6869aa66311143298ec30a1a120c3b651e585fe0ecc3a48328807300e49984d6d8bc64e9c6b64e5d9a72111472e42af85b6096c15749c5a3ca0b0a2c8c6110b2126164e282db130933c60a380b30d911c5e6ec82d50e2d339e6738cf11a9a073468c4ce799ce074c0e78d0499cf339c0e88cdea75b13fc23750ada37a43d485651a98aa2031c2aa4c678c8e13b43cf4b2ba352287a58bcb17024e048c5954b17962e04a463353aba7562bb25d2cf4f0c452e7600d804e972b2bcc5ca812517492e3e5c7812517394eae5cf812517214e9e9d393a98b9e174c56453a79596173456653a58baa2b2a9d1c02106a107ae31081eb0bf5067e0cf81f09f2f058415c8f96a743105c35d539f833216ac0e2539d896e04629cdc30506dd2fc60a38bf0a7330c042008362a72f035c07a539584b60ac29c9c16701e54e4602e805b16212da61ff840916d1451e07b8ae68e6f0f4c88991470e6e1af29c7cbaf1752073c5e64f9381863e4a9c6c60f25b5452e33c868d22960952479c8f302e622f291bc69f0ab1367e6cf9236912b22540de88f2a717158c2ed858aa713066411c81c2a70f3a4401d9385812e012a769c0c11da54e0e916815902714e0605f8182a6ff10541868376a6fb14349bdc17302de22d2707c2371dee383a7abc3811ead4d76305935c9f5f0efc7d7537984820722801c50920051ab635690dea6ef0fe42135079891641e23d1c7a30d354dd620b83c4a3b30b3c8ec47dd8f361f729b9c3c309a54dc60d88854a6df0b2c3cf536d8c860b2c2779192a6d71a7c2568678a63b121c98e8fd28d97055c03180c70d954da605a8426833b06740e34a43a2ce0ddc52180270532071a9b3c40721b94d961fd847521b93c4e06181691e254d8e0328239014d4d86200830106c1447e069911e9e87054c7a14c7785fa0df422e832698eb31d45f7847918ed4d7e6538c9f08f22fda9aec5650bf54d6e33b8c06a6b315ac7e14e5f8ca6397c76153579d3206fa9aad0f526094d4e273879ea6a30ebc2fc534f84b60a129a6c44508f94d2e30b8df09c6f38dc8984ec789ca1254763534984b60b54142534784d63f029a2c0e918314c763db92cb8ec234e2906cfc303d248327e1c60f1f854afe2dc92eaa34713ec8d1406d805a01b28ccc4f726393e7e0408f9ea14313ec850512f89ee4afa056c615233100be056802ea173183485c500d89ee4b2a1f7c4f32019039e02280e687db09c415e43858ca244ba16ec14705b90cae1f7869107d900ce019838505fa15e422e832aa13b191484e53438c8a1e7a9a0c4e10f5504b60b6812ca67f09a413c533d834a160a7e4cfc90cd104b6271844701c21184372812ca09b08dc826533b82e213a429946b18d6219b299cc50b1ce14cde020813696ab018c0308b54a66b018403383f2a5ab018c030809301364b52999c6370c720372998c0b7010d4cbe0568000a3e3137c8f84aaf8c922aba996c5b70c814cae33085c2a5fb48d497e52ef869a4bba994cfd102b6058409d52fd8a024bf40145327812e46b255cc1571be92a8e90c8aa315714c960ad8136a64700a4086923aa643142c7f0530d836a4bea983d16102b6403a917c263206529462518a50a0fb0a6c320494b9296255a69ec1db02020aca69dc339089a11b2675c1db260d339603180650585338e83e8d3b168a07ec6714b558126026c9174b3980ce4c320fcc169057d07de086813c83eb07d469e8b5503f233aa0fac1f703ea07ec5a541f7967207dc672490185b20b5c480453589ca14d2127c093013a093a98fc0c503054c76087813ca63738cc2e052cb821e4b2a98cc231046e17ea98bc03d00a14c560218588a5af09a496b53138d6a3d2e0188f4aa623099413c530f82c237d2986c30700514c2e18983c4a2f715948bd52f7859a4bda984c6171e0149261669248a60f185c2fd44b98e321eb425c82b0955f194c55750958c864252982c2c705ae0bd2981c2c71d794c0666c8da305e235a297fcd751b061a546c352fd821a48fa97dd2f104f14ba633092ed0c8125d64ba92e892c70b5c4b149f393e614344f452f982e63b6a97bc24903f94bd606b8640a5e72e342c552f184ce09a401452ef86724b22976c26d25d90fa602083e8a2f745ec2fd52ed84de00a2975c241038937ce3248df29be319246f84a8589ce2a12974c9c905b62622542c4230a6929e653c8a84a5cf0b5c163869b1dae0aca964d0b704f6099c01452c5a5924b12972c50125c7376c23451978a0e465a970c27d04f6098c1544a01810242624b4c2d712d127ee4fd8a011432) (ReplayFast.packedGroup 6 0x386e70d8aeb00a60e5c1d48aed15e202cc89c542788f20d92a12c27f0385508e2dc9365883a0dda8a5c1992712503c81650e5843a08a45728af90192104c77d50dd882e2bd2816c0c104660714025866115b205f456e829d15ee00ac01d803d27a62b9c1488ae921ba2bac57b8af1071205f456e80b3008a03040299419072a2bb41fd82fd205a1cec39e873322420ca457190e317b543760be8add1f2634da7d5c3f905fe0eca01bc03705fa02cc1fd80490eae1d7439e936521ba0d8c56c84710b262bd4830816715c601740c4822900261b24065829d01e91e86180836282fb452c57684c721ca2ba40be8af71ee602fc78d8adf03a61e845728af104663c1c7d5940715f1452e263817d15ee02fc5738f1b00a62b7c1ca81d315ca461c14c914b25c1508634a8af89c230e445ce8e10898f2b840be8af7098e3dde7bb8ae49e13073c56f44b183a22b920bed42115da12c4570817d1e122be2872cae7047e0a448728e26a8430e5c8404f09a84207347848ae4a8433c6c56f541f8b26003c578824115f2507605280a10d2a2bd429085430a76506656e8d3781f62bca007c23915c601741198ae504822be4022821b016a0ffc843400b82a2011414080090d861a9c377800f037d0026004800b1a6d504e10d8233046a2b84574818b0502433e0df86cd219d0a760a2814715b20a7457452f581aa4bd2a08caef26fe2bb2779c3fd1de521860b485f510c2148a9cfd3eb15c94d8e2c98622a3db0304053511f9f4a447a890c05d044e1b0a81ac309206940b61b1902d0b26166457c8ae11e224baa817c0b506f61d5c9bb4f139dba40bc7898ae4a05f40bc57a8f9d189e2bac06080b307f244dc0258af3002e3d5c3ab873d26ca3ba456c502f9f3a313c05983f90a5a10943ab873d26c211c489b8af29e270fe4059804900be3c347898af502923bca7b5c62315f13c4e789814502862b643598ada9e273c34024805f07f202cc36087470e8a1d4c78980b327fa2bca7a9c0970132188a789c3ab1c822b7c7998aed1e26149474a805315d6025404c912122a13cce7a985af23d93c4e1fc87531d2a2bac627837b08493c3610d821d043e088c5718ae1273e2be276ec37b15d600f41bc80509c572b7c294c1d315c90dc604c80c115ca0dc41cb852886e3009c1b885af0a53074c57b451f880e3c4c57a44c79e36073456f44b182fa2be412085ab038a0064713417d8c2e05f456c84b1098e2b92258cf9d15d61024258914915e643743a08e991e322b7c76e8ae1045a166c0c381bf05023dac57444c7817e012c05f8e1b15d612c4204803b15be0734570914900a62bcc1bc83a921ba2bc439d873d016a3ab43ab842708562f6c2948af502ba105c9b1902f15c505f605f817d15e20ea4029417d95f202fc0ac817d15ca389c00a84c7014a3862263cefb1dfe2b843798ae282fb2be420484b1017e386c57582fd28220d8439e875708420564a0980b526d22bcc2158bdb0a4a14a40be8af5082e147c8a284c7027912c6715847508f212c45798af5226e1044572941315e138ae56c8e2582b23c32258c0bf08ea11e45798af51c4a0eac29f8f331c5612c42808ff68f43074c5728f0928322bcc7128aeb05fa504457c85570b2a40b457287411e321e849e985d92837199497054198b9202fc1ac84210902505c1d68052a82f00f47135415816a10aaa09c55722922bdaa08c38106f62bcc7128aeaa81f0a5c573470384521c0aa06c29115cd388e0e881cd15ee2b7ca068e2315e15036116859b081202d42ab8af71c823c6c5798add27fa1d6e3ad877d0c393c4e20083fb15de2bc40338f12a817074457b4557844602d41fd8049070607440e98ae715c22b7c78d8e9f15ba2ba40a3940b205a003436487210aad502e11187410efa155aa04c14101e51bce3798af71eef073c5b4cf1915bd1bce9f583791f3a2bac1cb83a915da2da42cd82fd0de63e7457580c100ba08b4023859b0f52102417e827f01da2b745738f7715d2014c1bc83a906c633c457854078d2a2bd22d1c5a70b4504b64688a6314a6282409689d2930b12742518a8a930728ac24a8a1492e3285416b89de92df25bc4c182db138525be16c82d712dd240e4c282d905ae25c2480c90112060b6c4875405980214a4602540393020b6c4e054018a060faa5edd40117b60f44578540187a60f2457753ff85fa40b29fec3fb0a5e0e0421553fb80360dc29fcc04306a94fde1e49377221b44343aa537787924dda9faced5084d4fce161816105794fc60b184c902353f5e2238fd7097925b616b82d912d94fbe06c811692c70b644b142058c120812095c12b215d4fb680c9124a7d7030402953e98bea0fc252ac4ed09de295284dc64d21354f9e222848708c14f9622380e108c12e5658f8b949fd713e42538feaa7c7129c8ae53e18d164f7e3969304a7bb0184032897e96ab1a3c5aa484f89d6138442753db89e21a4a9ecc60f1eb14f5e30a8e08a7ab18e431e85bca7a3027404d93d09ec701940318f62a75710041808ea296332c649d553d395be15e457548618a4213c426c484f90c2213a9e8cf0505d13a8e02480af1d453cf639e836299e31d0c6784001824a0002782c06500c63cf23d3c7a71e0a4342430ce6510c13f6e3088fdaa4fb110c316927d21f94d6e308858897f3300c9ad8bf8a79f)) (q (ReplayFast.packedGroup 6 0x3ce45768409001e008c9998ae3020a0aac0f881f31e722bb420483b515b2052c02d8045011e0b5c12641059e722bb41da8ad900b6052c065808f0d4e11d4579847915ea011436086d705ba041456e81211e614cce79c8aed076a2b6402d814b0196023c353847515e611e457a80450d821b5c7b382ad02420b747988adc801f052c007941d15e11c7e79c8aed15f210241da8ad90296016c022808f01960094011827f0e3e2b94a1681c327121b040528ae30dae0ab408490e5896e18aa380c1011e722bb41da801d0282172499982410e0238f61fb83fb21ca029a380c3b51e7204042e493330482501c2d88ad90296016c5768045011e032c0128017003a008c0a080911c7a1c047a18af5083e148c22992e903854cce99993d50b7a18ec06e4f8b81b2036c8864f399f163ce27aec3b515b200740a08f5d01922ba477d828115c13ce61da80251e720dca7c5cf8b0132005c1b6804e9f1700947c5836e82cf05f40b34f8b876a3ce656c817d072a5062366c6cd21951c7e11987018046509236ec27f038d077636e871f0e02062c14081dd04923ce21dac3b5080b025c7ba43b5803a05041da80a7080a2ba4573829325790ed61da840515d2503c5708f6b280e2bc457c840f15da388c7c58ae4876b101457483b515ce0a4ca0443b587ee0264a078ae1008e034c56d805b011e1b2436a87b315f20ed420a8aed1c46095457243b581a62b6c02d808f07ee503c57080470d921b543d98aef15f20fdc02d808f008e1b2436a86c70efa3f8c1da84bb15ea106c576859b0c390ed61fb8025002e0edc1da830105fe0f1c5768aeb071a0d423d9c3f7083a107c20c8aed15ea1ecc5774405a81e2b8402380d315b6016c047814d080a501ca0883f7083a107c20c86c915da2bd457786d50f6712ec3d95411880a503c57080d701aa0074a0885a315ee3dde0a081d11eed50463118404a80f00740a080a91ed6029c2098af0880b00740a08af9080a02a47b580a715e21044a03440595f250a4a038405004a3e0c5768ae72726503c570859b008e034c56d805b011e05343638e9901ae035400b827f0536432c0df864115c6061c7118adf15ca15949df9048880b10242029410a8530504a14866101e550a606b80d5284715ac320540fa81e5122886c5b30b761902047c21b0046443404781c2a1cb030c578408fa8522be4a118aed221a023c065801d028209fc137944d0b2616ac30f932d15ee035c2298ad90a462bd47a18fa90da22bbc3a185f5284e2b8c1c190e515e15136886821b2897008c0e25429a21a086c01181c3045e51345745423a21a512ca14910d004a08bca118af8a89b5034886544ba21a086ca24c023038543468688aee8e7f03ac39f9360a88f0714996c5b1265951162918af490c32184a1bc4530a454436570821f15ca050400e821b23da2b841158ae904360504174822d15f21064577841d15da0c0420f8af5044a2b8c1158ae9011e032c15582b915b612ec86886df0daa0eda872d0e5044a2b825edc3ff08422bbc5ed943705fe4432779c1491de5433e11684790b36433aa21c3ff045e1b0aa20c14101dd50fe204859b06c500de5768379287e164c2ca859b15ee2b841d5905f15e62b7c01b87baa87f2bb417e83fb06f20d8c39e87570f7550f65758aed05fa0fec024806706f23dac0a08417287a2be40be8add018247b477d8eff046a2b845718ae90b36051c79e9120a87b105c0a09439846e47b283ec26f01ae41f2a1bcf6b08422bbc5ed83f9084950d620e8141046e3dcc8f647c98b26166457b83ab0f9150c6121942f82820baa75cc2371d7144e67118ae483bf08a40ef51338186014a799cf3321cf390456f50578282086c1118f77a3da2b9270dc1cf03a22b7c70e8ae4898f3a64865416781f62b720a0c4c715ba050457481651eee2b620a0c4c715ba050457680a3012a3ddc56c913302ce386c57a4f7782822bb489c8d369ed702cca154141828250ba7aac37b1ea905067bb8af107f650c456c815f15b6016c0a090e715c2011c0ac8add01660594574822b0d861cf40b38af5014602841bc8f0315e611c41b290570b263daaa18cf7715e20fec8738ae1008e0504a188af3098e2b74059943508f22bd40b4816315d22b6c115805b0d861cf4a178f0386f20eac1d08af71e062baaa1acf7715e2131c56e80b307f6439c570804702820254a1b8ae902c22b6c02d943528721b0c39e836528770de40295439a86a3ddc57884c715ba50dc574816915ea14b41fd80b328622bcc8738ae1045a089410f8af915c62b949f5837907420d94575873d0eae10942fa8bdaa86b50c457990e715c20254a1a54379eee2bc42638add07f602cca188af321ce2b8404a822b001650d62cc90e915ed131e87384c6a863439c07d84c715b93dde8738ae128622bdc7bb943115ee439ca19c1d115c150c61d4942f812a014a38bc2c70e2d50b6058942b82fa2b72a14d40d15d144e6051809522670e54899804ea1cf439c56c80950142012c00c940f0385439e89c80950142439a89cd13902fa2b7404a942901f6014c1d58af2a85307040728af7205a2b940e98f0f15bd44e604a80a11e22071270dcaf3012a02840be8add009603ec00c8ad915ce386c57082970385386e579817d15ba03ec56c815f15b60254025803b15be08ac70d81cf15ed) (ReplayFast.packedGroup 6 0x166c0058ae9046a44e2046c0a501b20044570800915ea3ce457683b515b2032c0468f6b285a2bc45728f5d046e08c40758af915c61b3c2cd84c6820b03640088ae1076a2b6404780cb048608f45748ae302a20a0477a40d980222b840048af51e722bb41da8ad9028211d457981051ed650b40068af115ca029429d8f5d046e08c428d8af915c6166c86585c501b104161da8ad9020a0514a15410580222b8479c8aed031a2ba4082823504862b947118af8820b041413f818d285e2ba2082cf3915da0ed456c847515e6002457a8405020a2be4084841f26c6072a0c6cf3915da0ed456c847515e600445708045011e0a040828af902121b0c39e801115c23ce457680170319072e1da8ad9011e011436186ef00222b8400e81bf1eee061c8738af6820b10140088ae11e722bb41da8ad9008a023c2cd81050d861bbc71181bf15ca061c5b4410580122bd40078adb003a050402f8aef082e133c79280a68023002457a801104722b8c02e808f04662b94a1683b515b2011411f8ae902a21b2436a80d9014a050429140d9801e2b6c79c8aed096e133c8c28aee8023004406c810515f103660078adb01b603640119446820b003c56d80db1e722bb41da8025002e007401181c3038a4ba42d28af7205a155c572401180122bd400e814115e2104406180a6801b00740a080a91ed6029c2088af08013008c0048ae1002208fca12800915c2004411f83b515b2054c79c8aed08f2003c56d80db01b2023c06580231e861b443a181050d4e017402f800d15c62bbc1b38593039617dc14f8640820b008c082401180122b840118ae900220934a168ae5046604160828593038909365748f3915da032c1da8ad90022054c23c808f0d4e0424a10401180122b8413f83b515b2054c01181c7283e070a004c3b515b2002414082dd15d100260088ae51e722bb41268af90b360ab41da8ad902a611e404780cb020a002435342dd80222b9479c8aed049a2be42cd82ad028209fc17542ad9e722bb41da8ad9019608c411a8ae315d20a043668f42849b04240088ae5046e501c1da8ad902a63ce45768479011e032c353827f050250c45744011876a2b640a98f3915da01140478017285a05f456e801115f204240eec6c901f61d0c579818d9e060142084c05d00be2b8c2fa8aee80233ce47118aec801f3ce457683b515b20114047805b0296004457282ad285a164c0078af508f2101c3648743284e0d9c1bc82fd262e2baa007c1dd15d20044572818d1e722bb428f81dd15d200740088ae5031a0504a1682dd014e0ed456c814b00b6011404780cb0d821b5c007827f05da0aac1268108801f016c0078ae1076a2b640a5801115ca50b40e68adf1e722bb404780cb0d4e11d40e88af31c822bda0eec01115ca003c57083b515b20a040ee401180222be400e8141046e501c8f682dd80222be41da8ad90296016c79c8aed008a023c1fb8419083e104c3648aef15ea2bc43a182dc855b004457c83b515b2052c02d8f3915da01140478ae5285a0edc3648743055a106420f841315de2bd457882dd860211e476e8360855b2b941da8ad9001e2b84156828115d209fc0c68101004a005c00e814105ba0ed456c81410202004457c8ae5031a0ab413f800f15c20a04574840d15ea50b40a5808f00b601141db86c10dae032c0a082ed0bea0aac868440d803a009400b82ed246a218416143b7876a2b640078ae1055a0a04574827f15ca06340088af902023ce45768025002e00740a0840115de17d416ec2ed246a453a156cae5031a3ce457681dd15d2147c57281dd15d250b40088af9076a2b640a5805b1e722bb404780cb0d4e11e47a08af483bb0634a16801115f2003c57083b515b2052c02d8f3915da0114047801d0282077436087af26661d1c23c8ae315ea1ecc05385f515de0c041db824d896e3c920eecf3915da00740a08e3c831b50b40088af9001e2b841da8ad902963ce457680cb02820294121823d15d22b8c14082ad03ba4ccc0848407096e5112008c00f15c23ce45769139031a029479c8aed001e2b842cd83b515b2052c0658141046208d45718ae90316504c1568281219e11d43d4801115ea2bcc3768f6b0dae2bc48918108831b3ce4576800f15c2166c1da8ad9019600740a0818d049a02a47b58105014e2bc41408411081a2ba457a8aef1e761e9a126c3b515b2003c570801105022ba40c6942e80233ce45768409076a2b640a5808f00b6011436487430d8e3a640078ae10b3606fc7118011030e2b941b18adf06f238720c6cf3915da10240078ae10b360ed40808ad90296016c022808f019600740a08acf04fe09bc06e8443020a1b1c36486a71d321d0c23c847b1c4606fc57a8ae50022061c0c68f1506c61bd4578838303b1041679c8aed076a2b64065801d028202a47b580a715e210442068af51f522bba007c023001e0414a16913f15c90416080800f020a008c1268239047e08cc5718ae915ca1b74999424d801e512a082cf3915da0ed400e802302820fdc204840715f22bd412081cb014e09bc06e84531e49003e011800f047e50340e1400f801e3daca168af115ca08cc7c2400f95d21c0457b85a50b561c7c79c8aed15f210241da8ad90296016c04780cb0d4e11d4579800f226e2b92007c3b515b2164c574870115ee16ac57c85a50e3e)))) (q (q (q (ReplayFast.packedGroup 6 0xa7619d84b48503005c92542538c1e07a42ff4239852a0baa119c3bf1ef508a60d49208841306bc13d41df8052376c19a90fc817b02f404141dd8c2a28020e5c243209d059e0588166800b0ff405783cd0976041c36f86db0daa1ae41d8800500dd06fe347813e83130584992417d81663e020a0c623083217fa06cc06100fa4c8a064c3b9011f18347d3408d832240d2027c20904a100de2458495141d00260478593001200dc0be8ae4806f002401b8af901b22bdc7b98141011a2bc4209804e811b00240478593011a2bb401b8af901b22bdc7b9814107f60e0c0df8241014e10640648aef0eae0c0479e4009811e164c0468aed006e2be406c8af71ee6002404b80c101862b9457883fb0706062457085b703a62b7c573803b1d2206441468029265a40d417d831315d60d8c577873d205d062606c8af70132025c7b98f76811f036457b8f73011e2b840c4809701323dda0dfcae101b2502a0c4c08d15da036457b808f15c21664258817d811a2bb401b8af901b22bdc7b9817d15ba0504006823704722bc40538aef1ed60fec1c1841f06022bd41b1852d0e7a1d5c2128c4f01d700f4025408f806e2be412092eb20b6006456f804b01b22bdc0608528811b036457b803715f250d4572808d01d6036457b803715f250d4572808f012e416ca1940eb81b22bdc01b8af9286a2b942dc9432811f00dc57c943515ca107406c8af71ee60504027c0a7048250ca01bc0d915ee3dcc00480370b26165c2ca8ae115da023c5788f6b07fe03ac56f803b0322416c014809705f60c14186804f15d62bbc1bc93f681d7036457b80370b2a2bb42cb8ae10b2603ac04b8371038903ae06c8af7006e164c2ca8aed011e2bc42cb8ae11ee605f456e8141009e0de41c6839515d62bcc2978bdb082a3bec294404f809e40ac9fd408f8186384201bc0d915ee03ac5708f09006e2bc40478aed0812036457b839d15d60dfc17e83630e823a640758ae1037e030c7118ae503122b8c3798ad905022ba411a9158837f030c06c8af7219607440e78ae315ca2b7c0c4c23121e103ae0c48871011e2bb420480d915ee00dc578839d15d60dfc17e83630e8601240be8add20c22b8c11481bf053a1b24a168ae520be03aa0dfc0d915ee45ac8b28e2a8313023c576840901b22bdc01b8af1073a2bac1bf82fd06c61cf402486171ee605f456e8009028217040c4803b032200a42b685bd0542198456c8ec927123a4c0a28ae515c62ba4a1691208313185c06c808f0b822bdc56f80eb229614a20b3c2230d8503ae06c8af7006e2bc41ce8adf011e2bb42048aeb06fe0bf41b1873b1d5a030c5718e2b031208cc12981f303bd00de0478aed01b22bdc2ab8ae527d603ac579808f15da036457b855715ca0e0c7b5817d15ba0e845758109006e1cf457a8757287a059a075c0eb10e2023c57680d915ee0e0c7b5840900923dcc0be8add27fa1d5c3ae873d06c60d94180847108ea2bbc57a8ad90396105c82b86c881d7023c57680d915ee155c57280c107063dac20486171ee605f456e81410b823bec07581bf15d60e8457993fd0eae1cf41b18365060211c486e8aee837f023c576861701b217040758af71ee605042ab8ae501823bec1c18f6b02fa2b7408480370e7a2bd43ab841702cf4ddc57740eb81b22bdc2ab939e811f036457b80eb0132103c20a8af115de023c572816706da387402a8aeb0656313c92793d3071228ea0b3c0eb01b22bdc2078af102fa2b7420d8af50a5a2b142a983951c3640ac570408f81d6091404c80a501b22bdc0e881d315c22b7c047836d1e4503ae06c8af71ee600240758ae503a2074c5708adf15ce00ec0c88029061e09d48868a4281d7036457b8f7320ae05f456e814101823bfc8f68efb15c608d4570805d03161bcc57480471c362b640a3839105022bc40df8f6b0dde510a06cc0d915f203ac5768397020b436c00d805081d7036457c829f15ca3c341268af11ed605f456e81dd15b2051402283fb01f62bcc1d59147262e39045758adf020a1b0c39e80eb02121f24570410580ba2b8c0e68ae10b56418206cc29f15ca05f456e81dd15b2059c69b8aed049a2bc408280d882cf0e5c0b3805f05d9059e1cb829f15ca077456c82dd15ea059c7998af285bb09345788f6b07fe077456c8045053e2b94786817d15ba05141cb852d0d520b74176ce3315dd0b761268af1262e313a156c3970b5e40ac1ba429f9ee60ab414f8af8855b0934578817d15ba0504a1a823915da3c4c577429fa7d63e74575824d15e205f456e839715da00dc7898af5287a2bba126c3a9226508e620c943883bb0024a2041cb95ba05040a4814315ea2b6c20b911f2205063601e8f4882130fec1bd8ef8820b0eac1fd913700a601440758ae5012e00643a08223038a1df42c9861c81d70fec0298e9500a2025c575801906f60bf40e2859306c503260be8add07f6107c57a8edd0a5a5052047cae5038a0644046c1d315bd00462b2858e801f183c10c400d81923ae2004c0251e722bb40078adb00120fdc203840107f62bd45778af1099e0f148a2843522650026a15808d01d62be4084800915ea00340088ae11e722bb41da8ad9008a023c00b814503b903ae00b80eb1c862b92075cf3915da004406cce2315c1023606c801115c23ce457683b515b2023c046810515f2) (ReplayFast.packedGroup 6 0xde41c691b1189a459410d838d27aa09e210dd1650b2606440e1821b1d260fec0248f1b2352301c62a8c4100be33c43d051bb807616dc8dd938922ca4d749e08f26a377064401d9185a376476a2dbc3070076064459c8067071a4bac12085b71d224bb48c2833d21c60d561aa8f26989b31348d48d7a88570ffc21551dba70a07128d8d1b107423c6c5d380f919b546c61d091b086ab416c330803b0322098c0258eb101260854184932d0c2a376c1aa51bb871a198486b51b181ee03ec5f451a9852e4e1a899c5e1226546962ac815d0aa1468e2b28f0b0941464e12984191f853c264fa90ff14653196561850d15552fc604c8f08829b183c2b981e70bf5052e0a6814b028a0544632414d97e2050c0a68bfa97e32fc45f6518b83d225fa867d0cf11aa13a45364ecd8c863b328c2c41925d61aec229932ca2f34e24830866121c545d622980dca2a701948bc47d180b61f428a7c3d3229545161e09144a2970ffc8d8514785ca48d4807514589e2145426b4b4780ba01645a3513b82da4ab2539c47108e630da4adc3f122760faa49dc93b14e618244ad493b8c0e181449d513f8c0e181449c5139877e023a69bcd3705e90ace0ed82b2a18b0b547bc92d2a0d7431483592d28e371c6c2605137a6323e12899c33d1ee1448e24a86a485630b5c15847918ba218143c8511f802a4e8a885c64b0b9e19a2882c2d721e140b62e8910b2059440e28582b0a1f710641e250f185ea3b467688ec4913b227427189bea1cf23042718a28a1bb15540ac90da9e1718847d342b18206138c1584e7585b239d23bdd0dd1e15100e02d84bb08061dea86fc1272025437616b82db1119436e8d4817b0aa9435627491daa1a303748a950cf89ce13bc47a50cb82e24762862c2d5272942fe0b8930484df18f4137925694a312745284e999d323f4a844cbbf195603dc61750678bee190282fcac7231623fa145c28b05c9417616b91aa823b047426c50578892143c23e504f85b63b0a76ec6051db940f626f93e49e7305cc79c502f81664ff2816c4e523e940ae32991ea9faf137c7eb501d87fe4da2809c14d265d3eae1e48faa9eab0fec7aa4e678c2a399a739c20b1ce53ff601d8f269fab13fc94d4f8789fe404a0f5c56f03d53e0623893669eef1a7c8d14f718c163dc20afc0592721047e0af811e9edb191c84440e786f6039a7b5c65d234939563298e549ebb137c8334f4989f6156434683ea9e87058481e4f3d89f6184421a833d07d53cee76785829d97139c19184951ff9392e2518e4b1d091e4632187ab1d961e4431390be95d3127c57487830f0a1e3c3dc91bb217d0f3e3e691f10eee0f3c25e4f39a60a3b445784f338a6212f421083af28013cc616a8ef89e471c441424f158a1a38f2789c5750bc5196632c934e9e1b143416d8e0288ff1114326849509ca39a476387b70f6a1d843b393e701ee11fa784c0950a4132b666a8677195938f60b88e3c9e0745b48f98eda9b9b05cc24b8dcc9df718bc1424ef984b6196a77ac6471fa93b8e9cb8468897f111c94184be9dbf05b49824edd89d647ba36bc6470dad3ae632191928b3b15742ce4c31892230c275ad0c326093ab627680e122ea4f9a752c16d1bda3a6676893049c7b460487a91d89c57112c9018f449c4705240a386b09bf70b4403584ef1bf6081a53dc4f70222492a51fc1b125c112862ff85f9093708f4311448f8942126c51f848f14f51bfe02e86fe847f4e247de82c3047e05841754e1d85ca352270dc2a71f0d09de13b86390cf9384633986929a6f39bc1424c4f8c1a3822622c60b00212f6e12d87ac96d31e642ce4af987f6109a57bc48320392bd62ad8627212e17ea579c2330c763eba293c2d720f63f4c8d587c10a4e4f7a578c4a31fa52bbe24590de95db120c1504aeb85ae3b0a574c4e7242918ce2ae86570c652b9e2d593788b230cf42c842b19d021f6438c8771252a0ac243bcae710f20b1c43b4ae7859a0b2444e4ae585a20b3c491411d822e04740b184d28f972c24622431186220dba3e1c0971ed902e61fd87c2811302e404443cf87920f3c3e54ae388063b8a0c0c03f0279026e049809b03012b86131922f24352b7e7e581b108f52b7666683d116612b6e13480f095b30c441b94acf83621a449778010956b114c2288e0a953f4bc4320497d92d225f2548c50b21f52a3626e850b20ba12fa521c5ff042e106486a4a3b8c1a4412500c02703e208f48a148618ae608ca204d3ff08123a923e4c023002e06da3d9c03b00a11ebe30781e9042d1ea60da8ff08f4f3b7c0eb4751971a163238fc32322611c062b185dd24a91bd60b682f50e5a13bc34546f382da4312377c43522011bb60d78ff08dbb0b3c16388a48daf13b40708fd48d9f2a44367849d094629ea36ac49d15191b3e54886cf15511b4621a81848d9f2a4424b8a828d9b299c3028aba8d732a7c2868ab48d5349ec55b45c58a162b122d7c1572769155e35982a28a7709a47f9452985a218243a8451f85a2182403584ef23c1131e135829e89630cec9d6447b8c26163a20bc10d0501103e30b935c881b112494e44058bd64c6a1dbc60b03de42c47b8428785b6096c0748491050d0ed616c924886e3121c15043678c7218dc87e836584f60bb618c933c85bb3ad409b42a1888a0c8c275845e853f3f7489781f92489)) (q (ReplayFast.packedGroup 6 0x39e29185530d9e100c1ee82230a3603dc6648cc301ce2cca28dcbc90d2a2f9a201cca507bf03dc5dd43dd99ba03dc5f543cba4f623d21b1cda318fa372c6b48daf16f2016c117914e86ab11d42398d6282eb05d46fa42fb85f611e42398d9485f7365c23a8da2858b0f741ef428d8892284210dc641019b114c2288028812300245e383d3178501ce8c2938724c601cc9c3814f051a00ec025809720b6030c0498eb1000206440668101025a0eb4162832b0122086c2538ddb08da13cc5368a7714ba3edc533421b8076012c9c38093012e416c0a7828d019a086c162c1910cc20b14189922e858b00a406d942284370334039803b0096025c82d80c301263ac478d8001032204b41d68091065612cc7d28a5714162354070816d170104b61b58f8b005103369c3814f00e60a3474f803b0096025c82d80c301263ac478d80010322458409b821b0b724cb41d68ddb09020b14014845106263c9419580911ee204b406685d314ed0b1600080730076012c061809720b6086c2dc83ad0902024c0c88f19270e053c146932d1bb6185c7588f1b026e3a7c8b0917509663c947b88f27000a25fc1629179012204b42e980cd9892316c5868bf51716318c0668c54858b0eb425981371ee23c9c002897f22f2024452f8a0d13ae235c329913a843700ec0258093012e416c9c3814f051a089c78d80731d3e19840618099012a00040c88f290435089e31d90d084370eb42d9836b00522a7c8ba8ddb044e1c542a94073a70e053c1468e9f0076012c04b905b0cc2030c0548099012a024c7588f1b00020de40c88e41055a17742d285ab1e4e07cc03986411bb60b1434686910ab2148410d42c58cc219046ed8fa7062600a48ba930b030a089e28d821b8d9e318462e8695187901ce330807302eb009406d8a9e80e7164c01482fb245e11442268313023204847d280910d9e01cc585409196121f2c0488b06829f39fc9c3409187a63142039c0730d9e315c60386b70d7a1cf43ae8363084a312c2978bfc800b18543684001a70e098c13c83a304363dcc01d804b012e416c8c28bc100024e1c3308263071a3c6404680a9013202547588f1b07420e741bc8091029e00140ba9437265905d68ad8e151e4e3cb41068e2d222e146a0a7c3a31ee600ec025809720b64e1c330838d1e323ac41d085b721c63852002ce9f000a30fc5c28bfb186e30f461c8b0314e600b40948dbc800b154c74f80cb029e4cb406d84530296089c1628175172a2fcc5858c53000a3172162cb011852308c5f791a9170505d6297817501fa2e220bac2f10f761d64375817516fe29e2113cbf717fa300c5ff8c0517da0884024940508e2100a0a7c55322b60a9c0a786cf1805024601d838d07420e8c10d8f730096025c82d9387230a026474f8bc1000206441318f19012a3ac478d839d06f20d042588ddb2002457499686bb0a360a9c048814f18121a54602414f829e30b434a8c28829f0bc43d04091980e30fc6218bfb183a30dc61c8d9f0292088c46540018076012c04b905b0ad60e8c01d804b012e416c1c68f73270e098c78c866100020234065827f1e3616f432085b7089e036c22980911e4a089c0728145029e054c6374227874200ec0258f251d620e341bc82c5172a089c58c42c587420e8c33f8eb1026e185c1ce8553058a23dc46d849d1be50b161ce83a10aa60e8c33f8eb1026e239447686cf0a12360a048c3a1270e00ec02580971ee6098c82d8661011a000432080db08a60e7401d804b1d3e3c6c7588b29026e0242113c0f9044d024679285531b3e23d2000c03b07460e347b9804b012e416c9c3866104c60c2400090e3011a032c1d081510b2609fc7588f191e360e741bc8bc101220b1406d84531e4a0d5458c83cb01ee03e466443cb80122e445e9800517ad0d560a883cb001201641aa43cb81f22c7c1e58b6f1f522de21e5c0f718da333c0028cd886ab05440228227228244f45dd422788ea03ec11342c59ee60a8e2b592e8844f1cfc5d0409187462f0478c8f1b07420e341ff83fb012216dc66580f717b102461fc83fb17a636c407e8cc480034e1c01d804b012e416c33083a31ee6098c046815101523ac478c8f1b07420e3470a932d01b62f042db809107f60fe463d8b671aba34fc0008cc481234e1c01d804b05a6025c82d86610746086c7b98263011a0e341d08f191d62039470a82a306aa06c4153932d01b60b1422985b70aea057c5e0844f019605440228593015209fc78d839d06f202445d8913d0442149436186cf0e7a28f49cc8d40812304dc0a880e5008a02a411391210d4e02443c486db18ea44f435f85d909162bbc2738643147a2e543db83cb10ee1e7a63acf250aa631d43678b951ecd2ec664a80f717610d5601d83549c2b19849ea915b0b7a0234793863b211a11a410a86151e59232e024805f1c2a0c0402f8c2d1602165475148c99192235c46590631ed946a609180049b670b64167830a980f0fec1ff83f91b652f061d0839d1e362f048c291a901ee301a8d4cc5701fa30028c2d387235239fa5e0cf1b073a2e8c8c28b8723522f028c2c0fb17bd33c607d8ba2989b00ec8ed4c0781f233423d0ca330ba628da10dc39d2362086c62d839d2352360210dd1b10742086c1208e911e3639fc8d48b8b18be03f4603421b807606448c28f192376) (ReplayFast.packedGroup 6 0x4448bf81811fca492a586cf370c812c263768b0896171c7c8db82a0881f076c2074b09a2fa3f740f280cc95732ae409f411b8572046a006c60f231607a412985fd0c7a4fcc0064add818a463a54fd2f501dd0c9e17e8326952f06c430990a694f318149a048d791ae09ea524c27b0c7e43f251ec27b0c7e11a2514c60f0bf5286650c827a9443122469c4a198c7e4572477c4f31fed239e72884a90c6e457246dc4b70789235e31f846c919703a460147cb8b2e1f2a3ebcda91a521f2e2cc8d9a8f8b183c34942fb85f630fa3ddc0810c2a08623d3c2d915ed1e8623c8c268d87181476546ad890e1ab427686c28f1318142ae8e36897f137c25f475984ca4a7a39fd09f21f91c569df8fbc8dd713e42a846db947618ec7ef46c3890e34e2354c2fb18791a9e0f782c2858307a47f282c10c7a09ac0b485d98f9e3f0a001c63d0c7218fc2e1800327a916ee0218f9a833f17e42ff823d033d16de19e935a8b6717841a084ab0cf21a3434790108b6317346e745698a0211ba28dc6350c6e12ac72444cd89da03849f343f98ad206442c5436385aa41a2113c227024e04945d142278012048c598417582ea174c2eb8a4882eb4e94526400180021eca0a8cf71277d053e1e9803106f60bf408493c50651052e02c805f163504b615e8df481cf23bc28788e68123040c60840719e4a154a016c50f0d5100060c88c4d029e064400080e702a2108413a8e9f1e3600ec01692391f7a0afc9c4812d054e0eb40258eb1012a01c48ad93be80e319842d8932d0436376c6f58fa5096500b69c38661029e064400080e71d6200ec02580931e32089c1b1815108420eb40548099012a0a9c0388275096615ac0ba821b0c8202447b88f27005a0396510850f1451024601d80e70cc2053c0c880011e32089c13a856b0c82110c025809304363c6c75882a702a210841d6836309663e942408071012228644e48a291182439c81e81031cc5024601d80e70cc2053c0c88001044e09d42b586410096024c10d8095013205d475882a702a210841d68363096602a401685b680e709244af402d829e3a7c03980e51e36052c292800101ce3c640a884210b260de40f98091261600b21eec6450c8e2a5a1b1c14f032209d401d8ddb2845089e01d807301ca053c74f81910002012c04c809501263ac415386611e3201c40a882751e3601141bc92bf072a16cc1b586c3099a086c01492e90296148c22786cf15460d8a038c07101ce0544210803b0bb23c9c0488395099a0004880851b0cca089c758832a844f06441ca84b10076053c74f86c30b6616ec13a8f1b00ce086c75886cf172a14641e59300812318540008f19270e3ac410a866121c60caa038c03b0bb23c9c0f9851b0cca05440a781910002039c13a8e9f1e36164c03980e506f20f741ca8f19270e012c75886610126026405486a7044e052c10d86412616376c2598525005b00b4004809107f22ed45db803100e10fe602c82f104422e7c5d393ab1741024609b84211652024446a402d826e03940a5802d07f22ca45ac905511a90fe602286db00be0fe407b913d164d1b6e59782f116a500b6022802d01ee01c436d8cb280e30fe41e684251daa01c236dcca1198a32fc11087d68d4f00ec0c8814f04ea4e1c0258093012a19842b58175843605d21eec6a70002039c0a88421075a00ec0c8814f1e3609d474f910d0db6153c36192bf0b2601cc7c680e502963e8c1ee8cb701ee2f221eec7150e7e1bac1ee473f81ca28f238ac0af01662cca375c05f045e0ffc02290868db73dcc06646a79e3600ec0c8800101ce05442108481075a1b0c7c686a68d87018c09646a7829e064400080e704ea05442108481075a00ec88685d91e4e3e8c353846f1bb61a44032906e8d4f12042668de68bb300040738f708a370004073851b0b6f3dc47fe451b8a3613340d281b90362120433287a10f4e19b2266c1510842053c0c8800101ce09d478d803b075a154c95f85bb0b660dac1b6910d099a176434884fd09f642a47d18f271da616da2ecc00101ce054421083ad06da0dac2d985bb03224afc0a782751e3600ec2ac81391da61a348548f270b6e01841058fa3043640ec7a445b7842a1b44032821b078a3e9a2d6c4a70b4b13e4237451b829e064400080e704ea00ec7b8856b1e4e4f64758851b1bb6190414c93868a3700ec00080e71ee23c9c28d93891d9225fa28dc03b0002039c7b88f2727b215ac332814f032209d478d86610436012c25992c5012a05d409b8b95117d11d66ed846c88130b6c4e344019aae11d46a841518076012c06180a901320254049814f032200040739387054e19847588f1904ea3a7c78d80730a360e5420084b31bb64cb40a844018cc2039402281911f4a05442d8932d043637ac8b0814b081233045d18b31196a331c6518c6b006a049c8098221193217d47008add199a07cc20087c4881303dc5dc8bc7172600241788125117d0546022837902a2051407b8bb917c62f445e38bd517ca00241108059081105460228cd519822cc466b8cb5198e328c02c822302a2102228dc3ad0b660dac10d8a9f0a46376c28d40e7829e3a7c78d8073000200ec0c883a9055a0eac2d685df0bba16942d58f2703e609d478c804b1d62024c04a80990152086c3208ddb0a46039c28dc5530d9e2f7c201c0f719a1))) (q (q (ReplayFast.packedGroup 6 0x42c0f680a68227044c4ef84d70c7e07e24efc11309b1274e1548a969227277c27589d291bb244c66146b99d9223722e2c5c50d71237669488dc924f295446f49159ac6368c45d48ab91562214165891491570b4416488aa917b249c44282cd1179249e16782d1124d3b9e39f82791da70d0c19892f09d9711fc4de4ec989da13ac4684e4588fe22d2133c26704f537a67228de89d5718b42c04ea382e23b6a6cbcd9704253a7e30b93ae9cd306b46ed4e638a0234ec51e8469089e382a724c6151ed137ee6fd88d509c223b26fdc4ef09c6299a6d8c4ef09c6263a475c8eb09c223426d1c2d11249298e2718a629983330416382cd122d330649482c9138d2cb648682c912e529fe48682d11131265e27684eb11a926364cb84e113190476278811c92270b1c16689128b0f161c6d14a41866e4d6a4fbc03f027d16265058609125113363468cc088db11b454784e714ad11b6272925281ff03fc23684cd1b623fac52544cd81fe162426686030c22184c2e78a99155a257453a909b059a28d2266c5891496098c07f8f730b9219242e78a99155a29fc73487b70f821d8439684cd11fa497c97981b1035a25746de8025146a09249248ed905a64c8c4fb458981fe182c07f8a410b922cb40da81ad0ac6162433091b504c63dcc10d8319277219246fd8a571502250c54486090922143c6f6844909c242141648fe113c537ee32492a9093a3f64523d12508be29162758a669483198407f85c9165a06b41318f730ac606d410d85890632175c5208a47148a137c98e4ccd85a64922236c0ff0b9236c45258dfb1b6203fc2368ccd1b62392473183190b9e2a6498e8aac9cc703fc2e487509cbf02941bb4ccd8362173c562895d0c9228d412482cd199939361318ff29c93173c54c84e5158910fe04b80a5087d292e2eb85cf149537ee1a08f709b6338dc33080ff0b9237ec6d891629c6f199470ac7b325c137ee07f8df18b923dc26e5c4e309de29926decf730b9242c47e585889b630e3400090ec806f00dc50e8487142536be8ca8e83009536a60b688f29b4711943204d9b82c23aaa6cbd1dd0429360e248849d14f9358e16682cf110529fe24e849114fd357627588d29987249416489c299433284813490f8c0a4d4a43bc87719860b2c168890e9a83009c00d81b69a7f418482d82129a5313bc52946d5a41e2aca236c5cf0da90e66234839908d9236627088d899af4f8c23684f30a312f961048be499ab112c3204ccf868611aa666c1731dcd332e1a1846e99934b2c3ec422f845e088c6ab4cc785be0b840534cc58d664582149c263052609e2451c8a30a1e22922abc26b0aae0afa661c2cf10ed27ae26f84e513d533063488558997f192426e850b1c9903fe2e980fe8563143c1584cb38a1e43fa650cfc521e511fe286847e99330cbc1f54af18c1237ea07fcaf1155603fc332817511f628cc75289f504d63ab454a8ded192a2aec271840c992b129c8004c7d84923b6236bc4450dad0246271809085630b3c1584af18cca4e9c555864d0cc217242488ded0f6a1d9c5788abb0a1e415c6f883590c2e435a578ca331bda1f0439687b51bde12447b98af1204e0b4c8d592490a0e2c244ac4af194663dcc4fa8f0905ae141c924900d12b2098c578827a98f709ac63d82be81ff03fc5614c7b8d660a92577c1c1265503fe07f8aab18f62bbc4fa87b51bde2bac5194c7b84d631ec15f82d320f131ee08081111f6e2aea578c1af035231d207fcac311f613a451982cf02e203fc54a84a30cca1a8483d8af10c061efc8528787200a2aea07fc17101c2128c57880ff0f7d31d60668ae098cf27d479c8a3298730b3c633492d8a16455449649ff85a62bd2365c5030d95262e4ff8175131630e476287c10e5a231c637c16d23b130e661c826518de2c6e0888b1a98df05d44ff898b148e3b143da8def2302143c5224c6d84ca1bb47f2810d0f29318e3508c4e96371d6480781691635315608882650eb22c240b4900e98a70b2c8814c518a0e43fa626c4fb0ab1312e1e185f897832f048ae4c498102140c09d4c3993962932616c0e91cbd308e3508e0897bb2f740408bec9397262c4e58287148930262b59038980f0b940ba85eb136f0aa46bc49778c3e1884053496392c625dc4b182db136d301630f90d9082a3e9a601c64520e12ffe30391e697fb010c6ed476f8ede130a5fac2d3218d235e23688d7089e11345f9c1af035200a25f7c099014605ea5f6c501200211a42278ab9957204f25eec501200211a4237844f089a0d445ee8041157112d625a856897cf40d413d41df8a02020409e810d20ee1bb47f881a903bd2f960d48dda97c7140451e856922ba010c8604bdda4b20d425eccbd124592f5e1098f7f042d2f56359938297a709446a64bd182c248f25e0c63f25192ede08c87c91fe116c60d3916d04921e5c37e85b0976b0b3c5d8c16d05f11bd616786f48f2b3cdc7e146cb810240a48808f9f0d9604f2361c4eb06461b0c31386290f2a44c25c4c49d17112e8e0ed85fa974318540408216973f020409e4b9182e60c2a5c5c02317b92e2676e9092970309c45bfc1ef0579022e0458b79807e3fc25acc41f0a412cce30683bf046617f42b58f4096633f7c8bf863b16612c6e27b8b1a966313d41df82331f2e135a58fc0cd26e600a258dcff104ca) (ReplayFast.packedGroup 6 0x24a43038a32a32b1814345496d92da500a8c7c6050c0e24d2579c1db02022bca8c2c6050c0e246a8bdc4eb1b1945e616b82d912e529c62758a70a2eb141c30b86da8e3f0c8c8dc871ea2bb0b34515416586ae403c0b282bea01313ac804515b81020cbc0024a8380f6003a52fca5f09d62a0a356c77b100625a4356897498832954963496b979a310407b8cba913b1dec271896b05b20b6c44e515580fe00a27a3cf4712bd453e27f8ea092573c8c495514b8c0e2552771c1591dc505ee8d2817b0ab117b62b985eca28f15ac78590470bfd36366c68d9385b60b644dc4d8d92ca0b5c4bc4d8b8c0e221a1bed1d106fa36341c08d8a86fb0df41c38d928bdb3cdc2f6806520d944fe89f8ab8a28303e4617513f810e02546fa5069865e18341de843528013c8e16482cd139138ee08884f708a20f0c26c4a53814a4702495c919058e24aa1c1c5970b2a347a1bfc38306fe362c1c48d92870736641c18da0940328dc16389f89283250456549bd96c636841e98d908be7280486f45ed9e6e17cc2f6809d1c75249e834892692fb195434c8f230fb525a64be82db12d226f241fc55d0afd0da641f86050c0e24ba18bc3c3062d0c361868369094125063028a76907f25043048a52823b009408e4803a5be0b5c16c89668fef20fc40187f6a27b13c48ea51319b4a355c0e88d22a24310d43068184a23f025c041438386f636421bfc38306fe363288bc69f0cf929862748a60a20709949788a012205443632291caa20718f486f92f0a1db257c16888fea1cf07c4860411d87860472871c4150c0138ee2b8906d1c76188a86fc3bd1ef5436632286471529170e1b580010b853fce89f89590c1229c27a3c6071595351e13e81af25f531fe7f981b10c7a4eda5bdcd6b18fe351c6d28be921be2dea381c18b0e052ff635d84a093bb1ef4762473fa116277439f434fa1b20d3c88f8f47147a2ff423450d98a02140c1a7428793ea26c41438aaaa09738cc8258fe295cf4e24573935ca1af13fc1f94d7da1ae165c2cc8d7ca1af343c2ca8d1aa1a3455c83650c1828217ea759ce330b523f8a662ceb3198941be11e81f0a0db17ec2fe80671e6d41ae10582c28a4713c429141f583ea221a7edcf0504ca086a208c4110aa937a631d86371bd1277619a89dc9f3b09ec31f846a805b49ec0168aa69b972a2427188e0948b291495948d39b96234a6d8c4e709c213bc47449d190fa13bc4974933926613bc270887e926721ec2718932914b274427784e1114927464e884e3113d2a2e5458a0509c622c24c6c4e309c2233a14ed001053a23ba449ca070646284a447cdb1111e13844494961a56a2632445c88b12c13bc6032806120dd2ace08a82c2815b06c430a827b015a18f477840ad836241b413d92c90c7a02b2008d1250632004250dc4ed14352a2e27784e1116d232634288c8950f2a2c54384df156534ee991906b00512b7e8648f9d0431286e26f88b6851b286c1464acf83524b221a6cacf20da06c456f8ff31a760d3497845678ace382c7ed4a198b5a3dfc0d48a1888f742c423d49dd93ba09e285bc1b106822b7a2ddd03b0b75429e0b78922a14b05b483150a3834a4b8284fc2491291424e0748948947f199451f508da0521eee3dd8add174140ee39f908b067240ea843c7b304f9421602990c924ed41c62f18d84a0d704345e891468de70b3c3794e939d264e247de4b39a2022ce40ee45bb84fa16ec39f5069858e0b34488492792360b244dc488b859e0b1c44548cd924e2332831c8bf02e623d256fd0b715be11ec31e820891e323c40b691c314550c3e1b9830f08cd277631f89dc931719944c54c6d9e0a31b282bc2c720d52c268518b088d871254361442b816a10aa1b1c64b06c54046329905695d317445744f5781663d5a7edc5671fb53fbe8088e69a11639a2773d08b1dcd398e8458e628237058408d4a4189ee3fba51ec5011479146e2f0851a8acf159c520414b80b6052a1eec64307b93cce26e8f329487290c2fd452989de14a2548c4dd152118ce111914a876f01941db422b8c8a18ca0bec14902f9002e115800aa0c348e491d505b8c1e4f2a7abc3fb1ead4156307917a959f41b45674adfa0da2b7a81ed239248540ee986827c91e322ec0b988f0923f4cfc07848b5923e0b4445a496192c20b2c446501391720b2c4e05011a1164bba7fecffd11620b4448d4ffd859a0b3c43d4feb9fd626e416588b09fef278c1638a169fd70b3c163889e9fbb0cbc3684fd5a43e484a7e2cfc702713ea616c8d789f2f26b4272899c9493422c5248ed304f53e360d2920b0b053e2e31f8fd513bb46fc97849db93b613744ee4a8b950e2a2a146c28d141d3dfe1a18f6d9bb64f8a7b4c9430592278a7b3c40d05a61d645084f498ba627d2796c8e105a2250a454cf2d11520b3c4e14f2d858e0b2c45d4f2989464a8a522c4df14893c2655384e714b939a652490fd036a39a25e0c4a71781368e52a899720f5357627189a694c703c4227915c8e0306d438044b1894e12c2475c8eb09de298a52ac491093a2a02464d063119213bc2718a4e924f137446748d9924e29546ae48c98d12418c46c88c8932f265c6d14ec99d9223842748a8e9d93139427688f49b47295c27788e09a5305843e74a9d9f7a4fcc17546d5953a1b52661c66505512a5e8b08fbd13bf)) (q (ReplayFast.packedGroup 6 0x1994172888b0bb20f1c2ba89870d8a43c41798f0120e6052430b808f27824e242028379086a0aa46b98811102618ca44ec6ad111615ac2ec857510ee229c48591c11d72227483988a309c627ba453c6ad1aba229a356cec50f6a37bc445856b0cca176451d89dd0c2e112c78088030d5a25a419083192056272c727843512d9222e33292b7136e199417285750bc6222c51a93b3138d26de33282e50aea178c4c386c5136d229e53f8c6e91170aa47d446dd91160b3c16386dd05b24ce445352799b32166c69351f58ef622dc99c888c86a701fc1a951c3a37a45d48c0519783d22a72891c1ef207942d620689489fd742ac4a44f5d80fe0cfc85c4ec7a75e49e485a4e578c9227bc45689e30a16448c7ae81231d8d2cce72b89f0966307a47df8b331661395e48593b30ad62b1243fc87f09ba138c440487f929a13a443f4e4b934e226472589ac98df3b143db909d121927fe8918f5d024640124eeca3b1fbe251e30b919692173b143db871905ce0abc30b81db20711c5622593c68bb3174c2ba87150bb23b143df878711aa29b48ee8a5c91d30c6441f47158ba61c52469c1e926b2188454e47158e2a1764469941b034a181476287b70f1e160c18c87b51bde1924896888f11de47d2469c6052836069476287b70f1e160c19187b51bde19248968715111e23849b689e2911f183c1328fc103d227fa38ac6050bb23b143da87670e2a36c475c888f04ca234c47482d1252923a672b889891a71ed43b3866511a60b444a5890b128e39544a648d391d21034471488f8c0a47d238ad41b034a181476287b70f1e160c2ec832313ba3b143db86431e5a470a2ecc5d30bb2506c0d2929f0c1e19247628715256a1edc3da87c11e021c646f7872d0c2e31bc7f58ebf1bfe234c57a935903b6223a637c5d923c223546378a0aa56b506c94f81a9035e176430786650e2a3c0430b8c4b04d24a327f5d41b034a192475c8dff1fd6156c08c4715835e0b4c38a8d8ca53f506c0d28ff30bb23ff43138ec50f6e1e3c4cb8dfb13bb069495485828bb3174c94f941b035e024c0d48605034a17647b6898b063e160c3c989dc8bb3506c0d78605034a1924762912d0f6e156c3c785830646265c31388a104ca07a438a93f30bb14a7ea0d929f0c0a069476287b70f1e160c18c831f25694a7e302941b034a3b143db878f0b060c8c796929e823309940f48fe524864fcc0128118a56b16b44c552b3875e076c2ff44638646118a776c6431dd94aa618c88eea54701ac857529f932e468a94ec0ff1d714a0e27786269baf076c6eb51a38c0a3ae23c8c49f0f21437e534860912a531a61908c6893a3274427584ed10f51c560d887148b3b17342ce48cd9b622332816c60b2059263626e898c8b6715c486f451b8a3616ca786c6531e193bce27e8fc498ab3c1462a46d789121b5a3b7c4e30edd149e16385269bbb02cc7794293852637725f1ce6317c52c7e9418b1ea05b02948d1426f892a40b2136c26d04dd490e1299193078914860fc8520a427009496451f59d8a1ed46f787b70c86433c75c91f524264dbc44c924311d9484e4f7850b24254a6e32489ef13c646bc45646278c4e3b3294acec50f7e1e1c8ee8948a50b0c8c2c1528380c6019c26b4c69893231a293dce6508964ba2208c4110ab149e630b9350a4ef1824533527583820a928f7c4a723dd495e28080171571495627e8138868b0d141999322a4a707bc97e439f87360e7c2a8524593de44944f1524385b64ce282dc0c10431290e0f48a428083416c02087ae87af13bc1eb48a599de342c0e68d48911f2294447495b877e28ec2508f530826256a910c94318fa278a90dcc7d1271392e2858e4aa3bb123491041f1a6ba3f8c0f880a50d7544fe90d89168b0f09ec2c38e2a84ab1f249178ab9007e44fa04ec95509ca250a049c093013a09549ee4021803a008422a494ba3ba252a8afceb11e320852044c08922be156286ac2cf21a948f60398a36a4770b3493a5239a6fe4d942fe4bb784ca0b0c9f98bb6a45f0604925428189ee043c140522da116235c1a18331159f2b3c014401381be004a90fca570c12250a90dc60913a9161e7f7903b1cc639a413a85868e7f0aa439f5215a7f209ea909c9f11c9622b2907ca750c0a2b22905c90d0c122652904c1cd0509395e4768e5711c947d64f882cb11e947c60f8904704cd3ace2ee8eb2a21b069c88651ef886615628f5c60514ad479e31d85f88f130c8c3c451e18c0a26528efc60513a92b9e0de934487f3182c0e38ae707f147762518491128d43463e490d0a37f47444af48c1957246fc92d48af915e230416589c8a297452c5614f2581d22aaa6efc4311c59067e13d860d0a0618fc31c863d04d2440c0cf807d077e2ae250ac64714291bae27c8f250dd52e3e3228dde862f0c5c0144b17962e2e3c00451db81ee336a457c2cf058e22ba8eac5fb0bfa15c41e251d18c1229da8e5cac30c0a29b2452c8a51bb22a2a184c30922390c5e06683168be73cdc2f98028989741b40328f37189600a28ddc60710f53c96792817aa36305cc8d846278c4e44326e5cdcb09da137c476493fa37613b4271893e9abb357444c51c39fe6477c3cf51c193ea181c48b51bf808244fa8ddc87d09be21fa8dcc9f109ca278a4e0c9c109ca26ea8dbd279250946c60b68880a353) (q (ReplayFast.packedGroup 6 0x3ac40b580d50cee19c47c98e95095a014c0288373012e025400c801706fe0714077896b05c60a9431e826b27de163459488c30b9a231206ace5b0d3e035433c865f01e62e1206ace5b170a05ac34f824d0aa639ec06a423199ea03f45d442178d22085c10c823122b103567be80d504f50c9e5d480f71815004e39a8d8f06fa365419382fd002523ce4798da902de28b2735c05300a2025400b80f5170b2e1407b80fb17912e165c280fd187936966d280fd1799396e831816f214a28ba646cc9b03a2323272bc68d04a23bac77f82169c97177c33b80531aae02fc07e8c9a9c93254c0b889249183140480092a50ad2113c4604e1780860d048ab4df981fe189a6fbd18f21bd375e0c0915695eb122c8e4407780ee1ac236ecfe50c7a094a089c62f1bae2bd203bc4f70c1a0efc36e917f022618ec29b8076885f3d44816904686570cf46228565236a18442508f511fc60264217889d065600fc88a4ddf89061434272844520564ac43ec87df0ec21e1c93390749b63191c8f44d89868239a21eac6450c121e3c382879f1b7e0f541034b8d971a18448cf4d878b9a15742cf4d7f87a6385c0844d698f6e1ed43b88def1d8d30a69c4924095f30dec57c42b7856e40da079c0f101e6005c04a804a984335a41aac355185211c461046239dfa3d4c8d68622983f250c1248a16960335fc6108c2516023f3c60f4d85891a12245474d7f81f635fa200c401183929ce244896885f729cc17d4d7f99462c9c64e8fcf193d2c5e3398677147a4a942b4844d0086313c1a842e38f662c5c0fac7b30552045c33b81f505c5045e3d98116972b427c50f448f849248ea08bc2e3022e07d613d91350005045e7f8827b04d235fc0bf8eb100a64c5c04b809501823e740078117091e47c45ca81f49aff35fc1544d81814a3bda6bfc053049a025404c80bf0aa6148c91b4c33827e30cc09e42e385c635763d98b1691af140446b4d4ba63e028470c4b179d62014c8428ff104f6025405f84f725ad0b8e98b82e292c71a7c6fc42e38f660b8a463c315078908d615e823515390b8e6ae8d4b0bca3fc47c98eb100a644d40288097012a02fc00b82e3022e2c5c4b18b29118d2c5e1bf8b170ef535766a587b31ab935ee235846f0c6e1a3c33c4d5d8bca0aa46ae827b0c7219e43468eb120b6014a6aecff10bca0aa46ae86790d1a09ec133863d00a6025c8734d5d8c7209ea6a5d3171a95110677e84409a971ecc6224b9da61612821bac6111bed0dce1ba837301322e72664c65f222d32be34781bf18df04f40ab938098d7104c31144079a1e101c68b4b9381fe3c0258ec5db0cf50c5e1248958861b0c3418b453584922bc2112c1710a69062e0c582250dfd2c6610b8add04312c5e58b8b1906f6089e1138c6b044e2c745c94c3382ae4c7a5acc4f923dd298632f8a6092b718442b2895a9667396c3524b0d8ca2407a546c565147529fe0b688e2921f19144874a618d3e45ca509d01b143d25de8118e6b23b9171e2b58977014e438c2e349dd955e1a6a4dfc50124b243f24dbc34321f9263619f807d2171251e56384e714ed247e1df8dde8f131914275878892174b941a4846e919b332481540bd807e02f2453c4491519198e6d886628eb7191474d473f82463b92331c8cd131a29822dad247114d169e85c8e730465058e30683bf1c9e10bc250863b1f5e3f7c0b18f908a9b4f14193454b83ce228a1f6c1e507d9152603d92568a8f01fc19f8004894b4f042ff861f26150cd627f85b3066a0ef410583f284fb183490b86ad0c1a0cd41de940083d73c1491a92531539002e30684050cca242c00581eb0a9240a20f5c09303ba0ef41548d468017002c20286650e7d002e005890b094a07aa117c50300fa46720f5c665055209f478d85750cca1014154890b04fa002c240860d0a06154c4fb90d10ba6251a047c50300fa466a005c90b080a19940058093011e0aa42a590691a8d023e202800b121618342a3902880171014332873f0cca0aa4128890b080a15d4848800b0a960de421a81eb02ee05e404793a720e1023e6bf8d4b078e164c2b58977011e40e46c383b9217a08bc1ff875b203907ae48586650552002c2a58435080a15d42a981eb04f9152e33285750bd6174c6c241eb8a0e183428189f726964342005c90b0c1a10140f5800b0a9a38220f5c90b0c1a152c202400b8cca0aa4843890b2122199415482510c1a1014281857520d2382413e853d0f9227dc0db90d1123e3cdc88191571e4e08cc22a8b0d0cc6169c2da859303d62a7417285d31a9a32bc6c08c331b1234646bd8d7901620ff423c800a8a97152c70440778c1a38b42fc8f7b00ee454a485c60d080a199461148a79422137450946b18dba18ec35848a389ee403458f4437886e3a0a44ec60d0772104ca00430d86d60c32445cddb16191b761df912e8d63140c1df8a3b22fe044c5ac46ada2464c8a1d2c39b074a119a319c6072219176674691750d6110162e98665256e222c2b586650bb2183476287b70f6a1dc46f786ad080a1a8444e8e491c9618cc36e88a1202647d416589bf088e3b1a319cec50f6e1dc43b0890b1cae2cca202cde3113a1ab476287b51bde222c2b585d90cca15d4319890b138e46f416c91812786185c283816b011e4f049c48405086a154c253929a8c67227476287c10e5a) (ReplayFast.packedGroup 6 0x3fc83943bb87760272220c10f08a63eba1ddd1b708823b2423684db20fe0eec62a91b90102466430a908d07ce06bc0d4861718951106764846d09b641fc7cb83bb8102466432f8e1b04c60a9c0d490351a8e0eec7cf443d8c1e0864777807b0a9510c64f589da87cf195434482db0d321f6438c82af15e63af21bfc0cd25d10b06160917c86fb1bb4132810d03ee41ac909435195aa4ef2193c1150acd0c5e9f6933885f7465c7e0824318d90b7624688a6855b25d4005896e854b099454e423584ca08d214dc2fb0d510a5e2679374851f4cdc16e4241896e1462118c4c90a3106660cc8e371499087e9c4935c83f7498c171931083d719f432e85e4838b12a45f141a38cba2c72020c6130aca3d940f48c45148608cc020419981aa421a0c3c655050a4b74738418385ea43d48294117a6aa2baa084d0ab02da3ad206ac2a705c502e616d865881574af47af409b862e28ca021c09b089618dc05c85df008605fc3e18bef09f21a7c254867d0b4a02ac21e8e1308620d2486e815b1bb6045c069c63f0c6e49d2055c4a90d3e112c375404381721404021914908dd010e05c85df0156026c31f8465008636041288add20a20af45ee404388ca02e42ef80ab013611340218ddb06a2042406983db07ce11040bb8f0b0861034e28080b90156113431f863b01a63bf406a41098bbe064c8598b171f35035606a85ab033240e206acf6b034618349f440d38bbe18dc34f8b170cf9010e23280431479031e12489508173026c226844f089618fc31d86371ca23bf40bf8501017219e46bd868d17da04f40858183012e031c06983c50bfe07bc5f340d38c6e19e434685011ca2113431d8f87242e242c91381c103d502e631b8e5102fe140477e844d0c7e18ec2559227062216f405c817f195e1a4a05cc2410c6e394431f817f0a02113c225868d0cf62ae42f782bd05222a72055c09b0bb602ac2328f708157113431b863b0a36176c913844f0c7e19e46bd868d011a4e2a04dc09f00ce0194225863b1e5e026c27c92ab0d3e12a42a88f7b0879026e845809a80db4e8428e855080570d546b040139d6202ac06a8013030e07ec07b802b166a2c0c14b81cd167900ae05c80ab01aa004c0c3821f0756014400b90e9012a03bc05580130172061c06a821f21d202541d58051002e07ec07b8231005609340e280d311860c9c61b8c3b00da0f4c0844231855a03bc15281cd064d07ee05c8eb1015603540098187043e0eac028802b002e43a404a824d038a0914069800917522f0c5e381fb07a63e640848bc5055a0dfc07782a482130dec084421f970a08c414b81cd06f9061e05c80d5015600ec720804b170a025414d81870c762a7a0c3c0b91c8203540558b8505360a3c320856b015602e47208b8501aa0a6c14786410b0a034c2f141098d6e1cd439e82fd02120ca42c98f12817307142c68d911d622d8c018801301aa02ac0b58da512d63e4c14b8da1137a349c023821f030e1ecc1ca86b31b3202e463c458d838a004c05880d501563ac40e981d10e6e000468e837d175e2cf409487b3072a347c7c9858d07a63d2c76a8af88e6f338414b83268b1b33cc0008d20838b004c06a80ab1d2a4c5c1d18b851b4a0a5c0e8837c830f07340e240138b1a004c01e804b01821cda009c58d01aa02ac3e580c11e322e14029804b052e0df41188013030e0ea40e78da4830f367407e8bc680272ca405580d5170a0a5c1be8231030e011c0158eb1039e36941cb801300122f147e78bc88027108407e8b5f00b20f4c00986b722252ca66c780fd17851f2e2c687379aae03f45d9458d9d623e4c74a873706f20eac1ca858d1e3200046aa8b511a9e356c6a88d0701660fec2cc8d7f021205bc989873a8e6f4fac02980511766025400b80f701de30722c6c0d325c107160e88cf681ab02ac06982a881573ac40b58b57015607147c98e951ae635bc1e99089177e444c35e875d01aa014c0288095002e03ba06ac39515f235c2069c0d501a607166ba80fd177d034e06a81c51d6205ac04a908901de005c0698051026e12b472d41c581aa3ac45ab81c519de014c025803d1ade2efc07e8d751f2643a41ca8d731af235c417e8736838b03547588f19007600043d9804b06f2030c0e285c91c422fc46b98d4916ae342c6bb80590f95071601d804b01861ecc06a8eb1038a36941cb818d1aea2d5c6b98d6f1f9e35c20e2ce411af1035606a81c50f664aac2ef865d1d6205ac594858d0cf12ca63d985df00021974462c3951e9d1f2e023821f1bb9071615381c486e7074c6aa41c581aa071407983270f964aac0298051012e00640e183728f971f2c0798327038a3a54461857901aa172492788f11aba09ec1ca8002918730d407b8bc28f9707142e480d50cba3ac40b586790d3e16360df8e5a838b03540e285df0cee39ac0298b8501820a5c1be837f01fa392c0e68cf486ff2ecc0e68ba886fb348c07e8bae838b05ac4b582a701e503560e28677054e03cc06a816b04f625ac193916706e7073c15240d5838a03546ae839502d619dc1b982a701e63ac401d800100960a9409f896b09ee38fc7a9837d0f9617121becbcb01ee30fa1b9ceb11f490a965d780f7181d071615380d51d6205ac5c28357026d03560b58e5b0d3e035401d87b3009612b406185531cf64e4c5c240d59cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ae13f800a8853137c7c442b78ade2bba0b0c161056d032630f80c8884b15b42e1419f9fe2067a209c3a315bd103e3088dae880f13ac38f43ff8ad617b2026cf05152d00c6018804c87cf30b4318929687a74c147378f30879b19ec15392ab05c50ec63d187d90aee4b2a1d5c0d52075044e16b8112872303fc7624389854e155a1c3c24523150e0674c89f0831702c40c5436f834a44b2094c1290a3e4acc294435f866642a2099c0a5078901060998040864f0efc306914709ea44e40da9103156a168c19384d886b34924166916f0e4906ce16881b2868f176c9dc432d875e471a183c2d7146d0c162758ef4860312ac16ac2a91dcd0a7619d84ff094e12ac5248f270f920a748938bd522324c3c5ec429786820872139d06f03e108762ee8f70842b4c542c541b389de18243d541ab868e0cec2f341598ad62e8a0a9c4a71431053e2688dea828b195c1af934c8267159412981ab036609cc1e1802882530c646f8412785ae1762092c4471ad1048e21c8e82823750fc2cd93570e81041e03d8214820b13ec80340ef85ae2e4a068c2cd04920b6487b40cb86ae4e4c93784d4818b0fec6bf40c394fa125c55240bb883a104c1d640b79a62371c2cd8db6815334cc2cc8db880df125c4014053991a32ea026c3fb07a60dec03740339eaa00c41e9854c800f014c6898f9300a6344c0268c8b000e150c68b8d15073a343405b83a9072234646878f810e761ccc78d8bad0066337a003cbad1a2a014c689839d1a1a0134645800701f2117460681591c5215a4054850309ee04cc63880bb1a2210fc38540bb9d622cec1e88a4f0976146468b40a9809a322c68a80f9181a38a475886b30279014e758800700a603ac686406f815e4fd40374053800e50ec59d80bb002a005c01d8cdf175a014c68c8579016e339c1e98031009a322c05480c3018a343c39a8395065a117468a40c587a602bc0268c8b0d6e1d5c7a584250242049c29285af18e1030e1e98031009a322c1ac82fd029e0ca46be8731209a1ce468b8f5508f2460c6064053800e014c1d583971a2a3f3c68740a987fe0ff468d904d1a2d013602680a88177001c025404d8d66001c5d680fd1a2a3dd474a8d0d18e22eb40918ee91a2e02dc1bc83a7072a344c20380b30a5a01347588b3a816f001c02940a9981a03dc5d6404d87a64a3c7a5402f81d22232003c0b7017e2cec645800702522eb2003c0b71676030c68980071a1a0f4c0268d15017e322c297802f01523d2c35e875d0859001e00381451a1d001e05b8b3b017e322c0268d15000e030c68980c51a1a02ec1e383cd1a220c1c9d08297096e31c4092814301de041c06580d11dd23032077c6df0eba40ba05dc0c31a2602fc64580b71676013468a80bb1ead031605f8c8b016e2cec0618d1307a63d5c3ab873518ee2eb2026c007009a343c05b8b3b1d2a34340618d1307a602fc64580c31a260fec01780a917e2149421280bb8eaa1ad416a404d805e0e540cc40078186344c68b80070a5a0132003cd17000e343c05b8b3b009a016402480c31a2600bc6ee80bb0186344c1fe802f01823414110821d1a16340407787570eaa1cf43a385f51a220c041e6936115c60ec423c8c71096e303415c811e8177346c05d80590092030c68983fd005e02a4111842b0ea61d143e8815307cd02ee0608d04800f345c00380bb1a2203046828223043a103c68d40bb8186344c1fe81050eaa1d1c35a811b1a0a02ec0628b3b19160f3416a411b8186344c110821d1a16340405b8b3b02360514686411ba2a23d2c25b84bb0242046c638414581320c141c6836e820b00bc0618d13015210941e68b3b017650546824007800e02dc59d40ef805e030ca0a8d12800f030c6898d1707fa00bc054809900b2001c606804502a61d1436487530efe10941e383d3079a3434688854f096e144c239838b1a29001e003804d817e322a003c0590186344c68b83fd02d60134397817d000e03bc68883cd076503be0618e3326fe0e541cb855301e6346433f80ff10d5013601780c31a2602a43a9842507a60f346868d11071a38ca017c0c31a2602641bc802f1a2a0e1c1c08d0d2736343a017c0c31a260264218802f1a320e24026402f88620de408284310132346c017804d87163432017c04d1a2e030c68983ff0152030405b80bf1a0a2cec64583d3005e14b4214404d8186344c1ff843106f202a404c809522ee38cc6868d1106de017c1e480250036013406080b701de322c6828b3b181a00bc1118045028a3aa2218c3790186344c687837b262e3432017c02f1c82337a207c5f51a010f9e63886b318190b568898bac813b3b24236809d0d6246da04ec46d0a3a0f9c2a5851d013a1a242da8431150e0b5432a82490e2e103c87b454b8a3a09fc172854b0b6a10c416a85672606040428e846d0b6a19542ba860d013a07cc76484db0d1209240d3825121ee33a430b818121a1159e2da851d013a1c6439283b48a97147423683e78a960efc306868905b60f9c30b86db0bfa141c0ed8e711dae0aba2a5c51d08da02744e083b521ea470a28ecf9708da3b2430692631845133e3968c7c899331f48f9916c877717cc0c98860813b027423642c1822207a4160409d8776027430a8c231d910ace762910505ae1edc3e0816b0e321cb462482f3048a040415990b288cb) (ReplayFast.packedGroup 6 0x1d343c383d9150a01a40b5813e859301f400582c912710bbe31d844f0896113431992430a9200a2164c40502561994137c5010cf504ae01b800b013a0dc40958a8f25160b244c88a3923c6174424c826f0f6e1ed43e086870f1e1d84386872d08be18b4318928908fe15fa164c00b02562a3c01b928b013a15d4302898b04df1744289412b85de0bec01b857513160bbc190826f0c5a174424a866d0f6e1e3c2bf83710f821cb404e91d70d0e1ed438684470c6204ac005840500fa24c4164928908ff073472342c98592263a177c2ef0016295a177c47f0ba20bba23fc0370aea262a177c371013a0bbc3c84371806e0dc450b800b141615d436185d113150dc601b866513f602740058a0711262a3c9d889fc806f11fc28f80370c4e002c03e92310f6e1ed46f7862b096a246c1b8891c896b1dc400584050c9a25e425a904f137112d616084b5140919363b8840506e225ec82789bb058212d4508462b8a3e189c23f800b140e0dc454744b59f6e12d46e9462788fe002c202866514060b5450e82fb141d147e28f840488ff101423f851f8cca0b5223fc5d308fd0dc63268371090e3f6223fc6490cd2027417787b51bde01f48d1800b08fe101414e851f14a21f043968d8d20ba3a6476c8f010a0e05ac1228617029a0a84016451f801636344f88ec3139d11fe49a8907243a24c2177c00b080a01f416386490cd21edc3da87bf1bde1e1c177847f151e147c14e88031d86276228fc909243a24f2177c2c705de24d414e89f085df0b1c28f829d139a0bbc4e7451f925e0bbc49844b582020ebc36e447f8c0a0c8c361851d13e10bee2e986c285933f4c3e0872d058236344b28f0123564c1476c86170a0e05ac122814d054313dc21e89f7114508fe132823e853b099417d412b8ba231a203ec2a10c0e07cc332812b059211fc07f83910f6e1e3c28f85010aea098c1b392e10b0e06943e48ab90b0601f418c8569053a12d228fc47f07221edc3c780ff05420b24280812b0c0e07cc2ba866504c60d9c970858704a911fe16482a103e6199415485ba86030c0446042c9880a0e443db878f0c0e192407f812b03e621dc76682a1059248449548dbe859310141c887c10e5a1edc3c780ff054231f46df92a9279d04ae150812b0aea0b2420283910f821cb40f9866507aa11fc45892f9119d11fe350914e85a3090c31542c983e63c141508575053e3fc46a085d3005a3fc483982d300761ab214fc44b1c76044414f89bf24690a8609581f305a20b34164847f054227c47658f6888ff22e472288b28543099416882cd006e3f4c3db8761013a11fc5478a1d0542103450386b1144511fe16882cd006e3f4c04e81f308fe283c7da85d324ba1b0c3588a0288ff099423f8f6720f10b4616880ff013a181c75c42d1813a181c0f985d3034e002c31382cd1bc228bc3618a0a8257069c09081f30aea506c1688607080a03fc3138ebf1a823b14274809d0c0e1edc3e0878f0e5a15f42ad812b2422147c516412b82563b6a28fd20324f50f56a0d81a50a3e101430280ff0d520f54168928287ab1aa4a0d81a50a3e101407f86b511720b34124839107aa1eda35ad41b034a181475f840501fe098c27386c31bf23cb443b82cd117a19241c88661225a38ac3169321116d1aa6a0d81a50a3e101407f86650c0a3afc3548881110a19241c884e70d86198476687bf1e5a1e1c71585770e96252c29946a9880a1814a0d81a509de37e457282cf07221efc3c391dd1169147e1e38915240a147c44189251c92026c1e3864305f21c947f9879e8a3f18241e39205122a506c0d286430d161e7c39687b70d522bc428f86b50492260c83d46b5a83623bc80083a125311aa645d83b50722225a28fc64315e2147c0ed8bb70492289451589c318a60e444b7467f886a313233dc6a10f8918ce013860f0ae618ca333c0650bdd18ce0f385ee8be74af46cb45ef8bf643ec2ff45ed8aba173431945e782ba38ba2edc3972269106e20d8f4c84274e248b582128837106c7c185df1c6117662e686f68b8718144d840bb8176126a10cceb11e1e0862203c407132916d66da8dc50b5f166c697449189222aaa0c2ceb1017e03ac0c245ab89f213ec90a45a5854e4dac171422d9466287c4c38a350b9a2b9a017d37b02de00ba08dc22d0235168e25580d48b2309244aa458d92aa092451743df960232941ef8c268b17123446545858b0a162c64481d31925162e0e781cd195116166418c8103a2321a2bbd1b1214e21e22b6c6451429159e246926c8aaf1a448fb424fa116235a095c2cd0c0e1c14095934280c704342d98f370c1a40f469485fa80c3018c032806127a2093c5bd454d8cba3a1a2a5c5e118fd150e39f90028a5b13e47bf846e8a5318143c783231e7504b60d88e1a80db146c254869f09f228f48458ee7200215a413a8ccb02a64a94473806d249623048ab87c90c760e7c085812d1e8218021b2ca491dce15a413a836485df1a24286848305dd14763c792910b05144e24c91d689a317848508f1b0b2111b692f8fca8757146c1d5418f8c9a199c3df8787234e063c2868e230c361864949853088c71a3458c81be86fb05cc08b4041a79a0102068c65501a100ce1bd8032803b00741be443f8c9a2bd221cc4eb08c50cd630a833488630074909442d8a0248b208ec4510239)) (q (ReplayFast.packedGroup 6 0x3efc169926301462022006c4e90082016c02f8059001a20bc26087790dd205bc097400d808221cc02d805f1f7205c437086e71cc20f6439584c124fe003417a4041808220d20c4c05f00b218141918db10e9e0f5a020c18900b6017415c82cf09d23ee437086e91d5e3fd4168884306ae2094020886e86af19148ca431584ca0ba60f4860f1fca3f0426582d3212e17f2168c05b00ba062415c8fb90dc23abc7fa8b3110490ae600487ee8313183c439818927b6219a145c05b00ba20947fa883484df002402d805d0fca3fd43f3423790e6209c4b1883083131a7c4334161894e4b920afc05b00ba3fd201ccfff0dda079406684c6801321cc01c8008826b0b64051c05b00be130473b9338801b0b644074009a4c6028c132815f001a015c0b0810d04f23fc405280090cde0b8c09a83b70076455a09ac265057a4af478740a584ca14040fd85a30ad2332c70b83311e6e0af41528a5305a1002605181610216057c006800927023fc41328279021a059402b80a5031204d45bc8f37046e0af47bd92bd010d08de13281ef1ce640d43058e111ee1062602f8059160e03dc59740a59fe209940868057062a062489588c7014a0a942fb911c8313043413283151c162de473986ad00c6294c463400980b23ac40044161814609940069161201e4af45e881890d221a3c5bc90d282bf028c931814b84ca2c6a08fc65d2341028e02d805d014620d441292e70ca6215a051c8670a1a215a006c15f04de028c0a5805900be01745a4800d023e2d747478f42823f017c051805904de047c11b8b74823f09bc02c805f014600340a58d9b16ba057c1ac811f160e05845b8837108f211cc5b38b6f07162d9415c828b0daa184c88742b980b2017c02e849b16910a2e02c805f00ba2d242dc85a9167e2dcc2bc8b37209207445a9423782c212620afc359001a09bc051816100b2017c052814b023e2c1c5b88eb716ba057c20e846316cd057e02f8059093d028e0b0800d06b209bc02c815f014a028c20c841505d20fa415c811f206e45342fb86410cbe19741ed88711baa0fb41ab415f82c200341ac826f05160fa40af823700b201746cd8b4508fe42cc77583c488ff017402c815f023e2bfc5a6854f168e118e23c8370878b37d40128e1920520f1211bc23712fd0fa6137815f001a0fa4378897e87d309bc0b0851285170584006835904de01642fa828b0cbe1974172887126fe375415c8357023e0fa2145c00d06b217d41458fd1057240dc8a6906685730584137805b00b22c8415c8b22851717d4137828b0a0604f4137815722550fa61f683da85170584006835904de153c1e288c7004a0a2c08f930f07b60fa423f883087db0dc402c869516da11e458743db80b22d845ad8b0308f2214c285885085170584006826f00b601645908b230d2a2c541458b1282c30d6428c400d84de0584006805b00b2017404a80a302162c4462490bd22c1003613781610a06003409e42b98d2a2c52006c161189e09bc02c805d001a0ae48598b43263e3a5c33a8b2515fe03ec5a5400d87da003404b80a500990036086826f02c2313c306800d167208bc231400d801a0f6c365400d8c1a015c006909882c312d41ac826f1f7e06240f4815f02c2147c463918b0cbe410228fd26314a5144e02c805d169e2d3434a8b44896b09bc02c805f00ba07a45a4449f96ea126634a8b7086b309bc52084f704de016c02c805d106a0d645889329162a0b5c412447f85ae27c21b8c82d05ae207a137c37104de016c02f8867106a21741f484c10a161ddc3ef91811026108e1358fe484df219c41a805b00ba0b04137437186e20d661ac886687d3016c02f805d106a209442e871b1fe90f6602d805d1d5e0f644178ff510410f66730805b00be13021c3c3ff04a50dc643380811086498c273883500b6217440992a110ad0d6602d805d022220d4137c8251fea0b5c1374039a71a00e21abcb4116fa166c5b54039a5b60d5c306803909fa420409f435789fa1a7c256837106ae496c1ac83e9026215621acc4fd027e05e40754357a5560dc403684ad24c64b6c27e805900ba00e409e800906ae0e1c1ac85f116950d66301805906b203e4582435980b2017422e87f91056203412482d906b10e1e02f805916de03e458343718c1a4b6a1b7c39f11cd09be38e87e11d86215a053c0a724c62b32053c0a712ba28d41c887c10e5a333451a82cd2836069413783910f6e1c1413182bd0eb2076c5568abd081a092434281fe84df09bc1c843218c122572137c8fd014e28d4137824912b909be3e0872d014e22f45d88a34814f192407f80a72836069419086690f6a37bc51f826f14b6223c8964321947e2b22053ca3f15920e443e0872d0f6a37bc3248615146a03fc7b1826303d2223c7df91cf240e0b4c5c9827b0c2e06942fe8dff07721a1c05382f300f20e1a17dc649111e0dbc7f842c982e64012137c26f16620e443da8def0cca3efc16989dd0a1e2af2137cac907221ed46f7864901fe19940f4888f1f7e183c169907913ba2e4c283850f0c2e506c0d281af225a41b4532913d14d504ae3088c22806f199401b812b04de101201bc07d12aa0b2403e812b006e0c844828ae90c920bea190c5750c9e0bec574898a85f7141c20282fb125a272a17dc4e70c0a14042e8831f093e108c33487b70f7e) (ReplayFast.packedGroup 6 0x167a165c5930bc901d603a807b268e09ac6638fe52326043479b40b5844202d416540098916002202bc1bd00ad0d267298e012231019e03280671ef50d0613886a6867710a46e88a80851b285c50d828d08bd0cd627e87c4861315742e68b0a816f069421e40a9815202da14bc4e30f3d0a462e485b7149509b614d8aad043e1f5a054c0a90b2e1654695421f870649e20d1c69f01aa068a10ec563043e16fa0a8c2a91a9902360888a7b09ee0602010c021052e039a030c7b3262e163a010c0210ac6198407f86652836039c51f81ad0e02177413684b30d9e2fa40308425005241f462f8f1b23b5008601082d30ac6198407f80e70bba09b414893090b7d008651f941b0612039c2ee91b50e0206b413185630cc240c410e8021279a086a010c2630cca0084464929d10ee3ef415f8c7b02a2036c046430981ce17748da8701035a098c2b186610c061fdc854835f180a086c01492e90d76036c8b0842e843b098c81880e7236a1c040d685630cc213f4917907701b6086c184821c864f098c051812e831f200403e8864801300240c741678012059a0bec00902f90bee0048e9c85a3002486642cb80121afa15cc0090d450a9e00486c885170024360426f80121b1a136c5dd0c164f34136827881cf39fc1538e1481cb03940b680e684af15dc03e88f084730d246ed423789fa1542109d1650425066e748819a841b1c74157420585b6096c3228655088a1434761848307623c32101c3bd065507063228647133106ae4908173129906260b7816d1445057e0638a26826b025c04c92cc825f08246ed40a3835207040f390e080bf095c7f1405d841a455a02dc655231101661a090b71b1216b44778aa30a32417c0bf923d04a2329a006c2cd0bd90026004800d0f6e062202bc2a9000d003638c828b001a015c09a400d80120034132805711a6080a006c70500b2003202bc12f04ca015c382827b00b3069441a805900ba4bdc4034057825e3fc409780a303524c4402b82650412376c0d28fe51f7e0b4c00481e90f6a37bc3b88205022a08dc320856b10e2057c02d85cb0012015c10481a91bb619042b588710c96156c0d2912d1d0220f4287883a80b7002451f805b00be4dc4262885a82bf015c1048ddb0c8215ac438855b001228fc3c7866500ba449c0af8319067606ac07f857f03322b646a1835b10a908de14a815e840b4c440f4826527e608247df80570f2a222c1218238825f028c38c800900ae081451f8237025e174c00681a9035e376c0d28719046e1e3c004805704de0cd4005912705460c6441f887084df1c6411b87710f1e016c02f881b0c0a207c2c184c5063223bc4104237906a016c02e8236840b1c1441a800900b20174a0d81a5025e4bdc3f9412f8e3204ba0eec60d077222742fc415f99860022097c15f1069028e42680a3025e1dc438c805b00be3ecc102800d1086077442d88350012015c02d805d035206bc2e98ff5001620849a3826b03d20b4c7f285b3005204343f6849d0de5077630780090cca015c59881a9035e399c0668faf1fbe07747d086a11fbe0efc02f805d0a7a15042a28e2d1ce6351460d80fb192d07761df860f001219940ee8537184508160978a3f001104be3b8805700b6017c0978565001a06941028fb304de1fd43fe84f5151a08cc11e904700ee0c9c4ad426f834a1c1441a805900ba4bda102c705106a016402e92f70ff104be4378705106a0164857880681470024051820528361c140d2812f100d08de7fa8822840b002451f886e825f20d402c805d059a0812051c3c70f6a37bc3a687190e0a20d4004805900ba18140978237080a20346ec91bd103a185c05187f9059a3eea051c60f03d2483416080a2846f002407f874d025e18143e0872d0e3220d402d805d1fea207411b826f1d7213bc65087e884df20d416682cf0ff20b043f44237801203fc30287b51bde1ee441a864310924d0416682fb0ff1080e8858870831337b442b413587220022097c05f00b218147fd40419c76382a006d41b001320d4006800905720b3c439805b00b205b402087f123b21c943718fb9025e1ffc27184ed0ffa402c3fc404185720024006816d059e21cc02d8059054e01043ff8a6119921fe424087fb09da038422284610dca04ba020c009001a0ae47dc86e90f1647743fd400d85720b3c02d805900ba0924020800d04061a1409786e70e563b6a020c16d0571003638387291db50026006804100b6017c0048859026a1b8473084c510a504d6006800900820ae442c84e310620b3c02d805904dd002641a813505720624168800910e61a7c3e284f9108d002643981890aca1a7c020800900b6017c7d987790e3a0dd408c828a8313010442e41358572010409a885b008220bc167860f10e61a7c3e2810509f220f40c48848826b21cc34f82b9001a016c02f8059026a0d6441682cf05961f1427c884b088e08da165c2cf09c6016c02c82cb06ad0d6627188730d3e016c02f8059098a1dd43a787c509f20b444198ff910550b4602d805f08920164167823782da1dba09ac23709c6016c02c82cf026a1de4165c6e904df05b4097413580b6017c7d9860f10e61a7c3e2810509f220e2051ca5323a90036020800900b6017c00687e70fda130409a87790fc61c74137927f10e500360208873001a0b2c1678817105e))) (q (q (ReplayFast.packedGroup 6 0x195404e8347034606ac4a641a3805a49420afd2ab0345029605289a7157a0b640f881df014a01c40de81f712a2057c12880d10c2e0fe42b2860b0bf6341c96d92bd14a642f455b8173191107de0f881df00e2152c6ae41df80a22aea0e2c0a5134d014602880a5a4c607c2028c9a703be014415782d904fe19142ba807104a2057c0e280a505ca069c8fd8ce909b60952052c1c5059a01440af81df055e07c416c827f0c8a01c48fe82cd05e61c9438284db04ca3c14857806903ee29142dd80a504f5077e02889510c8a07c4028807103be0abc16c9251076a47ec54485070e4a02747bb878f254e06620efc0d50b7507164a8805180e207c416c81c514ce0acc55b805103be2a240b98af71541014603881f1038a299c1598ab713de0b1c02882e7013a2a241028aa080a301c4040850300a209a455c405184120142159c5030d3e387a0e2c3c70566139c0f88071148a2adc17381c4856701c40f882b3049e0b9c98b42b3856601c416c865504fe2a2419182e3058e0a744f742b380e207c416c85c90baa0e240cc82b305cf12ac216844f25490ace0f8865d26d62adc5448aa11d86406457640d59f0e03520d5c525128a1d2c0d5848d203d0abe3038950852301d43d741ff858e0aca0f8c2910aca4f340ff8abf00e2289c4d382af12a20b341da80d10e4e185c3dc941b07b64d74762910b035a06642e48df1157a0dd42db81f0852307fc55f8071144e2aec4d385d30c9e19a43db87b50f821c646f7870d0e5a46f48c083b50816254414e89ef06c63764381934883ff2afc17381ff147e2aea0ffcabf2836057c4a88abf07221f0439687b70e0a06941488a271db24eec16682d3084a07fc0ed8fbd13dd0a46173815f12a2039c0388abf07221f04396860d18463d6c8348435045e0d5c16986ad05220cf42074357a776289a173c2e706ae069c4a84357957e03fc1c887b705ce01c40d2908d06ad05864db816086af06940388a6704c6039c524852915110b9e2ba8abf07221edc3c780ff00e2039c1ab855d1d7e15fc17386030d9a0c643778c2286af098c0388abf07221edc07f885f157a19842b5864105ce183c1938a890a52299c2818c230102032409f838b1f8d0b9e51387c10e5a1edc382815f12a23b6430393bb059a49ac4f741338aca182c2f79047026610ba157ca3f157d031e76287b70e320b9c06382ae831309ac66382bd13be0afa09ec2a301b604f20acc5e10cbe4daa063c61702b1022e1918eab087101c603880c7025a23b404592ab031205fc128815f0a3200b4653408b81162aec55e835700e225444d385b1144d0e262e68abc80e3289c1ab8071018e0f5c47689a702da39d44b1802c86af498c063407181162aec063926300e2198c1eb8ab711da299c4d383570e5a432c5134071818e1a7c03884f90f8901c603885c907120f5c5338abd0f122a22038c0c7025a4dac31c8209025a031c2568e27009610ec0384389818e04b4955866314ce04b406392ab07ae0d5c3968ab7144e181432280c70cba23b486590d5217e269c169838913dd0fb6154908685c7191430283571c1a300c71c86af0c5e4822096d0870253039c171408b81160d3404580c7025a23b45448aa1134e0d6451340c782522afa045c129157e022c899808b0a360f5c476842515121b5c550408b87da37ec1f680e704a2254453388ed134e289c063842500d60b648fd8ad515a2022c17243ed944e254409480e7157e18444d39251020a00b2148c9ed129e31f45124129883a04a420a829113de112420289a715764ecc1f6444993de25441c887c10e5a31f4513443da1ce447c36841299bf610f4a0d81a5082a190c1eb929d1d72101455d895114ce23b43058565025110f620a8425a4ee254220ec41507ae066407383da882b10541c887c10e5a0a444f78a271dbe23b220aca3f080a2aea148c2910c1e07a48af8ff085230a4420283910f6e1c14073857507ae2edc0ed9291082a1a1420e815f03fd107643f8933096224fa20ac291080a0e443db83d7213a25421f6d1b515790a4614880e707da011c4d243ed81ce06641eb8a3f07b50fa62d0859f0d2a3bea1edca27018e269c2eb8ed125110a4655d941b034a159451f864312a223b451380c70a6a299c8da82911d8a1f043968bb487af23b41678a2685a346ec468426f87aa3ff2023c27f080a011c51942338ae6008c0f78271068208cc8e6404787da09fc20283d7008e0fa416c82d107b6476405882cf0c9e19949d3809b26b221b47a481d1048e096c13743ed84fe101416c804705a20f6c86583e90c2e37cc04d8ac30cca05d42408f7304fe1014a0d81a90a5a360a1f4c27f05a20b3c94483db8e4e1ee46f2827f080a12421ecc19328350b4620288fa808f0f5c16c827f080a193c3348f0120e61ed43e086170e1a1cb402382f31ac622a4167935911f1011e47d822308160b648ec814901621874390877d054e0b44023828287af09fc20282d90b26193c33293a711f60b3c0b68fc884df25f469b8187081618740a4877d04dd0f1602c80e6876f15ac0649143185240e21d8c38d25750e2e0f1931912fd0e0e16393e086eb182c2ee90a9076e0a3e1a2810d257a294c85e828e86e303844bb435982da42ac86191d885b73bf496c40b98aba0b6c12d8651037a173405c81870e1e1c4c5ed879b08ee) (ReplayFast.packedGroup 6 0x9f450b42c989460b2216ac0d9006e03fc06386b1204e463c5fa918483db036401b80ff018e3ae20efc00b12c2193c176414b932a30c452e40d98ba6077c0638f0502960e4413587b707b2014406c909d216903660ef82d51e0a052c1ec805107221ed46f787b70ee209ac26f84e114ae2a0471b90690c1a13f42878e8105a6458415e8101021607bc0f684c508660ebc06c83f0885746a41378a1687b30444813914505be3bca0a5c1df05aa19240a582ed8cd21ee42ba800b1fe6031c321805126823b3426f8a5685ab077c33282ed05aa06aa176c3690aea3fcc0ef8e37094e0e4413587b70f1e09ec176856886cf3fcc94e41df86ca077c1b3436986ea38da0efc44b09f210142ba941b034a077c33083910f6e1e3c07f8e37014e23a4847436786ca15d400a83d9176d0c7e18c831f2682066480b805086cb0d941b38607080a0e443db80c70c86265c3cf4367880a03fc1c887b7018e15d496089d106ce3b7443d8ead12610d9e1b4909486cb0d9420283910f821cb41b3842b09da221a215ca17087221f21b3c40507221f0439680c708560d9c50b8439983e2ed2215c40501fe362c75c436787221edc3b08fea86cb10141c887b7018e38dc21a909d080a0e443db878f01fe372c6df83191c9d0a167b79341126909be26f929c818f330414280c704de22f2063c687018e098c7678ebe84df1a1c06380ff07221edc1378f2d0a3a0c6413185291ffa1e3c330827b0d0e15d40d287c91a8215f42ad85a722390a1606383910f6e1e3c13180ff04de1a1c2ba866525c206943e48d411d7e15f4053855b0cc2190422a80770119031e33282a92622031c596426f8d0e15d471b8375050a00dc07f83910f6e1e3c1378a4906ce14040d28f8d17aa38ac93e8365007606da1b2c05107221edc3b880ff0d1200648ab8f27032e492c88c810105a6130c1d793090c010a163248e370aea129c00a85d320020a1200ace37094e14b400a81b728350a1671b86870aea006433487b70f1e0d94a0d9157176e21da0fbc3190ba615d449381f71fe60a142158ed108c110ae71b8a171052423c75c828f08962a2a142c92700fa24d448d89110a4e43c4295907283ef249c2e985751fe6282c0fb84610d56116c77640c78ba615d413f864f085606ac20284390cd21edc3e0878f0e5a031c1808ff30b060a142248323124e282c230c1f705e511267b48c1f05e6285a142c27f10060c8c6c940c78c9e174c13f8405006e15d433487b70f1e06ac21c842b01260a3c22485d30c9e10ac13f81ab0cd21edc3c787b50e1a10e4307847f050a06f406384610b05031e34391df0c0a031c53a447f8c5e096c8ef857c88c30c642ba86650ba6193c215827f035600dc20284fd0cd21edc3c784390c1e024c1478461035206bc1548d47004a15c41868eb11571118e2ba855b0ad6483c2be446184fe0b9423082a919dd118613f84499006364c21dc605250910e632785d304fe199420286690f6a1c3421581a5034e292421c843b10062e246c9443b8126183c332827f034a4abc31e82590c9e19a43da870d05ca0a140e68cc31a923604775931923d910e613f81a5255e0964172825112020a140dc82a911490a3e253834e84e70ccc2b293cd0c1606b470582810bde0a3c13943578a020dd466592e5004e15cc1ab4381870228aa212c485033110761ba83ec882b0b347a39270881f3de432d43ed81ce4ada0fac0e703e900e627b81111ffe1d6462a8b0903c200e428a8fc7259e331a1edc209159d0e1e8798050820f04340f4838704a617f4083856b1c1d0d3e2b48a3d254a23041a78ed317c90f3e22384e5079d0ede30b83b686370c6c17d40099082002453643d7a40e2f5a1e6c37901cd0f2e0d4826687570dd404e43899b1238da0a7c2e1029d0ab69558aac821319145ff40e581ca032c1ba83ab055a0e2408442ad8aea4e4c15643ab819639f40bf9263272625b400983ab1735039606589f101ca13ec21a8375079619fc8d287c317de3cbc7d8860d2122247a1e5c69f13f1039600583910f6e1d841ba83cc81970dd406580e5079627e41c887b70ec20f364f188ad2156279a1e5c0e506ea0f2c08484350aa605ac51b93050e4a2a6c47f876121562ac2084ca8f11ee2aa40848a308797032c1c887c10e5a03941ba8389086a154c0b583cb260a287a1e5c55302d60e443e0872d0f6e1d849828a17215622fa1c4c3910f821cb43da8def0f6e1d8407f86cf151e0e2485588b91966049e09380508713238c76f8a1c81cb498c065c575080a039402884f501960b941568f7702fe25b41c48e5b07572fec07c8cb6871315d420280e500a213d406582ad1eee25b40bf82e51cb62e6a156c2e505520ab46178d7501f22efa072c0e505ca0e247bb817f12da396c65c40e5896e0dd417280e51eee2a3c0bf83cb12da03840098b9a81cb0b9415482ad01ca32ac6ba8bbf01da45021c5c17f11e2026c653426d85ca09b44b4896d12061424696438985ca0aa41568d7686eb3e1c27f84b10d423a821abc1930bdd0d1e759904a85c713d402842b3834a0762157c5d7033107de124893883e3506c55a8fe883bf48047a241c58c7e04ba0d5c66507d9068e16c80d119d6123a0afcb7f20c101c60098caa80a3289c02880711575029632e869f079901c60f880a502be01c41d581c505b2)) (q (ReplayFast.packedGroup 6 0xa742024093800a00e433280ff035600dc25382a914c6052a01cc5d3012600e4202807d000a07cc32489951082282c33482d90f6e1ed43e08f0120e61c64386872d08160a744ea930326924c146ec8ed90286062a049c039080a01f414e8665016e174c32486690f6e1e3c04940b781be00e440185d30072285c16386431d8a1edc3da87c10f721c646f7872d14f20bcc0288245080a01f43078649022643fc8968507016d037e4f185d3171100e607f80391712037c01c80ef023b00144ea40ef8c9201f430783910f6a37bc3db877104d64d1c0f48fe505a604045c984650c2e141c0a685fd075e3ecc02882e9022a506c0d78b1e81bf199401c83910f6e1e3c07f809300720e443e0872d000a282c42080df1dbe235206fc00507221edc07787c10e5a3b643da8def21fe01f49828617029a09140b585070e32183c08982d7058e19243b0864305420144223866b0972127452380e301be0c740a74093a14610ea01cc00514ae00141c8807d023a024c135803900a229142068a8080733d8c01c40939fee0e443db8263000a47ac3c780ff01263b3c81240938722190c3dc8a7900a2001454c826300fa08240498155086231d40518ae082ab098c1c887b70f1e03fc03e81a50352118c10d86611531047600291eb07221edc3c787b901fe01f4321941b034a15f4812855b02aa06bc0d4816314f2243c3cf8051151e13bc46c811d0fd60dfa0b1c8a102ab03fc00291eb07221edc3c7941b034a15f42ad902500fa06bc0d480a70cc23f6c08c40b5859e1f0439687bf0f0e12540b8933b044a0bd417c83fd02aa02d20a7c3910f821cb43da8def1db203bc87f825f0496091c205851105f504d616088a318a227c2072c0950269032e0b88fec817713fc99a8474801718541f8835307d5001671b837500fa002c1c887b70f1e03fc30a86651eb6032c0a780bb03c607a4002831901ca0ebc1dc83bf07c20f8c70f86a11882058c0c7cfc7027d058e0288e3706ea002c1c887b51bde1edc3b887610e321e3c07f807d0c2a0a3489281630aba044c4f041638af61a1419d850f1501039603e86150016098c1c887b70f1e03fc2fc855b1d9e15fa002c5750bc600147cf80e509f610d479a40e586ea05fc36784b302c6336c072851926fa3722002c37526fe001205dc6150aea178c05d8375247228a42fe855b031e001600286a109660b141d640059d6200120c7c61506320f8c7b0857e829f18547078f53043102ee1ba91430b660cbc09384b30175032e03e86151eb638dc1ba800b04c619842b58641014603c4065801700361152065c07d1c6e002c13186151eb619842b586410146032c27d81270052036c7f28b9f00fa15ac71b84350c2a3d6c332837504c6198432080a301e24b840a783af034a0e443da8def0f6e1d8438c878f01fe063c18c9121041628a430b805107221edc3b88dcb0676143c5958b92831f15fc52a828d022649120a7c6151ef6082c7164127886a13ec1de8c988197002c13186610ad6190403e86150cca308c0658fbf04a6053c7f240cb80fa18543328c231c6e002c1318f5b0cc215ac32080a301e214641ba805108860e442598d69019503c67ae821a81b3079c43040c789fe0fd2047c4d300a101f6093808f00fa149407882630c0e065c71b8375031e036406381ed13c609bc12b8050831f023c03e81f700a2063c093819701b238dc131825786ea11044c69091077609ea0fbc18f024e031c2ba83690855063e047807d0a4a03c2093c08f00fa149400580f0811f036406386650c8638dc13e808f0a4a00dc1c887b70f82243c396812704ae0dd404e879f217e180c6118d8a824f023c29285d31c6e031c2ba91a903ee0eac75c408f9252063c4aa80f1018e09f42e98e3706ea250c005849d011e09bc093427d81b2245a12ac5010b0e095413d41f7818e00dc03e89230722246c48787b681e3063c07881f707221f0439687b70ba6098c13e8a170a52282a13ec5d301b209f4294922084fb486c4ea425792220b5c23041f781b215d40efce37033f422c14740f18ba619940d58bc12322023c06386430f3e036417281df0502067c1288665055206ac6a48d7920e63c04283861701e22e54617847308f24bfc1c98d70833f45ec401408f8aea3fcc30180d90aea002c8e091a91eb638dc0778435011e185c868819e831f063c0cbc405018e15d471b8365002a0dd425380192836455c0d2819703ee09f4302825684fb0e443db878f01fe190c2c1831907de0a5c028425781b2180c30391850bf6244430b80ee83ef38dc1b283750aea07dc30282d083ef190c063840501fe0e443dc87b70f1e0d9471b837504ae506c0d280d90b060c7c0fb82d7113d095e43c918511620c7c6df41ed8722133c3e0418f880a03fc06c80c70aea01f449189f104ae441206cc0d900fa07b404e827d031e220427783691269063e2ba80d9006e01f40f6827d031e027434283910f72031c321829f00a20da4142427d813a139c26e84e900a2399414f836910f507b606c803707221f0439687bf0f0e03fc2ba807d018e07b4302827d0592362c8d48805249a128c7428fcd218e0ff40aa83cd01690b2606c807d12a909f606c807d12aa07b416a805101b200dc7b183910f7e1e1c3db877101fe128c16491850a0632fc802850b236610840b584bf05a6) (ReplayFast.packedGroup 6 0xde432186850b1201f40418609001229d2041c8870196255203ec94914ba06cc472405780fa00b402380ff07221f043968005240a1ed46f7805704c608243078ef10cca1a8434980a31d72472c3248083062a319a041c005240a03fc02891b305a64d1c04140a3a83606a400288a90c920c5408c85050c6a034a03ec005008e0e443db8643014601f405389150f3d029e053941b0c1e02d60f4915e80fb029c782802d008e098c00a86031fe608240a7934703d20b7c86083ff156601f2053c00513ea23ec5558ea51465028e0168e37000a028a041c00507221efc3c388f11e521b54299838080af001406683d51bee24dc4688ea3141100b671b8375078e011c1c88379000a00b451f8057158621b447d8a95016a28ca02bc6491c6e0dd40168a3f000a015c0a1805080af10d430683bf1d6238b2016c60d1eb6011c1c887b51bde0054002802d00ae07c45644057802a00b402380a71156190c1c887b71c6e0dd402b809d0f3e014404180051526452c06f88f88107014471b8375013a0e443db8771002a0cac1d78aad0b8a374202bc015008e00b40538e3706ea183402b807d0aca506c01b81ad067a10f2016c60d1c6e0dd4023839104c60054016805700fa1594a0d8037035a0cf40d286d100d2020c04b90e72182076c02887b70e0a372c3d2840d172a07f44a4407d80a21924002814280af183471b8435077e3a9c716402d8c1a3d6c71b8375078e011c1c887b51bde1edc1bc80050c8600b40f88959158621b447d8a95279202d48d4402d80a238dc1ba8005005a1594561807d11f500b6028860d1c6e0dd4023800500ae00b41d7832b158601f606f8a94805b01441c887b70ee201f4547802d085101f607f80df087e2a0202bd10b11c2049447a4047808e28fc00a805712ba011c51f801500ae506c0d280f1146a1594305801503460ed4190872714ea1ee403e8ec481e300544d940d792ba092451a4057808e00541fc866500ae035c0238a3f121a0366124898681af506c0d280d722161f043968899176a261a06bc5cf1dc1034e00281e904ca3efc161888b05a6045436a907281471ae464a88ea80431d6402840158042001400a8287002a4b0a046c56b2712070c3108a28808f001402389b0802b098c00a40678c1a151c09392ec802b1984010856b000a019c00a808d013a33547ea408d814600840338ff3002a001433080ff019a15ac320844306ce058c46e818b00a202347f840cd800a24540aa40158042001405180671fe615ac330864107221ef437d87b701fe190c04d80cd1fe2035c0d287c91a821a340ea81b901a63c1471b866107b2115463d801505be0b840f78b5902f2171a066c0051c6e3fcc1c887b701fe190c46e879f019a067c489812f143e063c50b40cd800a033466a86b881af3d6400280a30042019c71b8ff30ad6198432083910f6e190c7f887c91a82031c069c915019a335435c879e819b001448a88eb06cd031e1ec8455094e0d5a033ce3706ea1834051856b0cc219041c887b51bde00840638127019a185c0339106819b15ac81c9139171611543e480d71fe20d22033c5071c6e031c21a84fb004200142b580670cc219045c982d31556143c02883bf1c9e135c19f80cd0d66034a063c021000a0e443da8def0ad6031c51d861718ca441a063c60d0146008400286650a321b541288c230715028e2b586610c820e443de86fb01fe0084332860f27b2028c06480d9089e0dd422685eb0622489c15b85bd0372222c11c807f018e435c89b85f5042206940eb40d9832e028c0108e37000a13ec9ec860f0ad6198432081270a8e0364028845501b603c47f288fb155628cc15889f481e34f64040813c81b30364078418fa1362822051c27b0c1e06d47d3861f0ad6198432080a3094a078c0cb93d9004239cc0f684fd031d07b62b586610c1e00840da8fa70c2e06ac00289f511f628cc324913a836b15ac3308641014608249858099009506ae320919304a606d498541978c1e15ac330864108860e440108197013a028c0d541b584a607a44e240a38ad61984320845327b2028c1048c7483571ed46f787b70ee2001402886d5097a0ebc8848fa6832f4f642b58661064e19020c5c391000a142c7f088dc82c70084002915d12a5008601b93cd0c1638dc1af92f1004219949464155a40a3ae20a7c1531c6d052e0028a32828723ec8d78a94825f00141638eb914e22a5208ec0051585046e00289f481bf12547e987bf0f0e1edc3b8876113fd010614093cd008101f66f8833d055d00e6105827a806f06d4a0d400580fa001401c80370c7618fc226844b2836183c0d480df0bdd024e225844d0c76183c33382ee806f00e4332809303562f0401b40939cfe00e4049860501fe0e443db878f1c6e0474a0d81a50b060c64847817f0afa157c2b0855b204a0de413187b50ece37bc13f88ef08d6335c02884810c82198414c88f3155a171464892290236404208ec5011f1a292206fc065025d02de81982a28127024c0028a0a8127024c002803900fa3b143da87c11bde1cb405b82d71e02185c0a680df1db20914982816b21fe141c76f8f39119e296415080ef9966014206fced9048a38dc25393dd0a5902de08e8093000a00e403e80b7268e0b4c78086171f8618ec06f8a5d20f229b206fc4f908d2129c71b40b780fa)))) (q (q (q (ReplayFast.packedGroup 6 0x37bc2b580cb024e0acc1d785f90c2e40aa0c8c4a709f2332c0c880288583021c03580a2856f008c21642b38196374c09342b1844a023a157c3431d750a86246850d05b20f9a14fc009044a11a214cc5c9274e4dac32f89b3052f17344d840f189ba1384078429185c6098c13e428f86f20ca2146c379084d0a1e1bc836083330dec0cc428586b60662140c4b708a9014626a805084fb135c028426f89b20142131c3bf00a109861e0805084bf0f0c02842578a2a0142129c51700a1045608a805082230444028424788a2014211cc45300a108be27b8050844b13cc028422389e2014210dce63069d067e02c819e811718140454211858e43120b7c4a70a5902be1bd80ae818b120c0b740598a360162057c0af018905be27288cc81df039c09e40d398721c945da40a781a6029c1ba8e1481a703fc27780e4814f011c27680e480eb066403a80a7023603bc167814b1ce901d6249807502de034c167933b02e239e20b7c49308ae027432a816f203d01d62498457013a01d432a814b203d082669a847908e230520ffcd5318e612ec6ac40bb99524d7c6448599155901fe119807f07c602ea0fec2350be507de2409260821f043c0284005800a10520f8c005159507b600283c480b3001402c41e3800a27ca0efc005060d07560028946836b00145664073800a01ca0d9c005115d06a600290ec834700148e84197800a46fa0c7c0051401062e002894082c7001452f415f800a3d1a0aac005125505460028f22829f001491e414b800a417a0a1c005127504f60028974826b00144274133800a4862097c005108904ae0028874824f00145584125800a27a2091c0051551047600289c8823700145184119800a28da089c005141903fe0028a7681e3001453740ef800a23da072c00511fd037e002888881a700144c440cd800a255a065c005158d029e00289ae814700144eb4087800a2462041c00513f101f600289e480eb001444d4047800a2a6a020c005136900de002895e802b4034028400988960142002c037147e001429280470cca1a82002c009000a052a004c01527523b12002ce37006e010400480050f6a37bc03a83751492077c0d781a9154a27c409a80ee80eb01d403e8015000a2b2203ec00501060d8c03e89b08107010408d407d806e002413180778412183c7ad80e5009501d63e0872d0f6a37bc3db87610e32192401b860f0082002400a80050c862b0443189f1151e173c0ff8363058e0b5c87f8113260a3b6453489a91726141c20581490446092c1318617041226140a688a300a212e480a912504c2097c071831a808f00dc00480750c1e43bc023805080eb002401b83350239011e0208015000a19949d389f514660b5c8d94037806e011c00289b1006e00540028ac9006e010400293b313e9011e03e8037a83600dc004860b1c6e0cf421b8f0e806f010400a941b0c1615940048037008e04cc013802521ce02846fa8097010e492c09b84fd264d011e020941b085e4f3400483c30502382a020c0091c6e011c9e6860b0aca506c02084fd006e06b403a8203067a077409181891a7501d60238e37283600247b293cd008206b427e8075082e42c203ac009008e3d941c485650c1600543218df11d8a1edc3dc877100ea026425083af00ee040408880511f66487c50b8a5709c24d0426182cd23f101de02380091eca0104a0d84fd245d01d6787941a8083002402393cd0082014403a860b1c6e506c24083571bcd0106023941b00123d9403b804080eb00240238fd30f6e1d8403a86a504ca0e2454787b51bde1ee405191fe80eb00240238fd30f6a37bc1c4808300ea2a3c051c3af1d3e3f8a041c0470f5200540048f651fa61edc3b0860b1c6e506c2b28379000a020c89283af063200d41958fe3205a12847b88f5318d60fdc04391e507a20f247208b7680eb12dc3328009008e159430580150146029c0958074814f029c00440a38012028c053c10d0012011c71b941b0c1609943d481ad071236f454792651d89028e25b8047283600247b285650c16005409c81370a06140401f8087151e02648b08bfd05a637c48d94083896e199400480471eca506c2b2860b002a449418c8df11d8a1edc3b88fb302021a846278083026e00fc04380950132099498891610942403c14a88c68107313c305856500eb09949889161260e0a5477e8b9d0c81011e03a8251000a005433293a70bc601d4023809b02a101d6023829d0011011e004801504d63d8c03a804700fb0e443de86fb01fe001404d82b3225101d61c887bd0df603fc002860f01360acc7f840579bae09ea023c2c103d20a4403a8fe5240e462c08690c11c1e36047c283ff045e4752016c71500a100260048057147e1e9404140098146011c02b860b0aca28fc016941b035a4f3400480371c6e3db41c887c10e5a1edc3b087b904c6190c3428589243e029c924807d05a610342438d3922c2014418c815f022a0c32053c047283606941c887bd0df603fc0ec802d00ae28fc9e68037283606b471b80091eda487c4438ead1729028e0238057147e00b41c887c10e5a028c2c4913f18fa4c140b688868147015c51f88770107015c9e68037005a506c0d68e3700123db46d14009801200b402b8a3f008e03fc86787a51d71002600a8057008e00b451f83910f7e1e1c3dc80ff1c6e) (ReplayFast.packedGroup 6 0x4043d6827d0ab6094c8a985fe806b00d4093402984fe00a201ac0cb040a00740414029803a04f41148083004b024407240118d0a180c2b280ad008e049c222802509f600a401a858f0a1e004430b91710fb21dc425e83af07e60fac02e842e802302b40238127004a00a428786530aca1a1430185f9075e0cec3b987770ec61f7c34d81df0106004485580e4806b02b40238127004a00a43428319067a109469c875f1cc20cb434281270632011c19e84251a721d7c6f780ad004a00a47f1861722e100a627d8565279a1a143018263007e02147f185ff084a0c6419b834b0ca6185c69c875f1bde1a5c34c8507011e08e401481ef03be020a012c127008e02b430180cb006a098c7f18617004a02161318fe30aca17fc11e82e30b1e044c1f9904700bb004405e403f84c60caa01ac6cf0196011c09384450aea0f1c34286030a1200fc8da833d036a195c02e814508fa0d7401a8d390ebe398425e83af065500d62848445010a1e0c3b08771204612f401a83b30e920a3a042c5330a6202cc14687570eaa1cd43a3828f1f5600d47eb405d8a1211143b4876b0ec21dc43c290231e66150c072403f8196049c28486cf008e15943428603095e017418c935b068e17a415987810a62066401f405d8196049c2848d390ebe0acc02e403f826609046dd40258632031200ec01d231607a495b920722b1007695b8e7f256e09ac7f281e9240e183c7ad801d007e005c01281150236021404c81808237183c7ad92b7007e00941358fe501b6005c9a381e9003a01e466383b90bfa185c3078f5b05460b4c08d81b4807f07a400e803f046616cc8aa403f84d607a49a382950c1e06ac79b803f07ad01fe0f4860f232e3f049f980972082090c6cb918b00fe17f208dc0e502320b3c0b6818282270b8c13183ea81c700dc94381188193008c138819503264fcc9ce40c79b3a16d448140b7826a04ba03ec17305ae411202ec1b50cae0a1472e405180a21a44008850109fa140c117805d0c0a07c49e68565032e011c08c8083019606c482a853b05ae31140f3847b0632039c24b83170081017628180fe80a308bc28184fd0a02017405b807d00a2285c08980c7023501f605b805d09fa08bc34880110a02140c05189f100fa031e3238497079d014616b80b700ba08bc28080510c8e011a028c4db1c062abc26d87c71bde380c3148050816f13f4099822e80bb1a44008818e80a3136c3488e070d3a185c8c640158022182c0024011a56e09ac02e82c303b60afc1698051008e007400a80050272048415580b70d0e0b34073814f088e137c2ba8a1f258a143c3298c110eda1a6c82187d90db21c143b087710e6a41d45108011238e038c17f828f034a0f4410040b780ba0054028804709be3c140028139016e068c2b2911b0d42396409381890a1e194c1dc80c903ba3cf40da8319050a109472e40b780a2011c323801509be09ac02e82bf05a6007408c814f1c19017600a8051008e137c3238005027202dc02e80e70666163c0d28119059a49c410181a2816f04341358f0508da001202ec10d04d63c140028e0b04f501462808f05000a099492f8e691fde07b419c81ad1a7500160028265007609ea002c05d003a09947828005002a02dc75d400584ca09ec00e80050d22015c0a7826500ba014409c81f10c0e19148ab8fbd05860b4c08092731822287a05bc023004e15cc0a0405d800a318a028c09d003a03c40bb400580a21834063805d02c6001202ec20b0a1e04e40f881a70416099411d801d029e094495b80c7021a01746768d6d1a8215ac33082810c8101760c880510c1a099411d84fd0202082c29f80b704f627dc02e40b7816e3ef20c8c4fd00a2099411d810b04161a340bc81f90aa905e678d8ff0818f01443068265047604340808f050416007413d931107da1acc6a0819127c60aa488c80b785a605e2028c0c704f6014400e8257021a042c06384fd002a3c6c05b4051883a046400e80150272011c26f8050818f18f40638257057617fa063c0c704af099411d40c7875e082c09c81f10c0e191408080c7008e095c1668118818f3c14086801d04ca09ec1f68d411782031c9f1425789be38120a0c02903de41b42ff841911b502de67289f722ae0ffc83682bd0bfe090c0a087cf083202dc18988da84770b0c27e801d1bae3fc2105c4fd003a015e088826500ae0b0a002c1f10c8a04e400e8005143d07e62088f8e839709940fc8f8e8303236c8324177822200244df85010222492a09cc01d006d01460f883dd000b069c002401582223c141178693002a05dc028863f057e0b0c11d8fc480a308bc0288545027105de12b826105890056117801504c20b14137841f23cd00561178107068205dc91a80290a4200520bbc1811fe1041e123825f04dd00767df82d302ee044408081071e0a00740bcc127257203fa0bbd1610846041c105817902ee3c148078a530c7a0ad40e58a28841749540834177820e05dc170810709fa04ec13282c304164aba083c107045e19ea083cfe701960a74285810d020e1dc43c182c9023237340234107820213041d7860f020d0b2621680e6858b0444117827c8453020c0ef818f058a3abc1148f1b205108a63dd8ba11a7a312200ec0810a06185400e86ed045200a47ee83ec858b1c8c08c8083260a05ac81442b39cc2)) (q (ReplayFast.packedGroup 6 0x12ac71e850b053d019e50b8a81005a019c5478f151339019e016899d000a001c5408129095a4aac50b82d90d3e0b3c0b680e91cea47641e985070a1e1c9c111871121b61554141815b02ae06f48b089e080c31f0c70c405ba13a49a2025cba50b8202a40338aad01d2316c61281d11825011e08882be800f001493180610096011c00381c900b64564452404b80b6012a003c005025a011c02d85df033601a4003404780c2011a038c04105c901a66bc81cf03a233bc78c8d48808f011c993805b00e1019e556850d1355016e016931112d2016c16c840880b74c44023896d130e0df44b94051800a010478290b10bc23dc2023d311000a04b402d8047255645940288903000e06f4031c6c5130d014602d805100c34c44172405180a2016e002869f1cf612b40734051808e012e13c8adb1e364222023c0050d3e04b42568276808307ec00240378d1e1a340df923f13ee39cc0318140802b3c3c2c24011801649bc234400b800a1a3c00a86790c6e1a04280800b09f205fc11282410cbe197427f84db01e60944094851b199e3fcc01a804b012e072472d8ca9194e00446324015800a1a3c00a8e7b01e500567b980370c7e113c22683db0a0200541cb83a909fe3e8c0c684f902fe089412883df048200d201bc18d08d500d65ca817f1cb6163400ec48d0a12336200ac129000a0054348868f0cfa18d40304015800a1a3c09481ea8017002c235801d002900b69318004803b001493180f2802b001434793170a9a13e4112824109fe1a447d1804b076206347218217012e3d4c69f827524c601fc13640118c8a173472d822d11fa36cc4d9400b807a11aa002c00b000a0d34005800500b207b40a7825107da0aa40778e1c800b0074008800502aa00dc01a811900d200b400a81f10c8a002c0cf80f1026623043e3848103ee1d9c8088122803b00b402d800b21160074034802d049e0e8410d4037805a062a01ac02d031600d401b81a903e21914053868b0e5a010406f8051023100de01a804700ce046401681f10c8a0754065807d006d019e0058069000a00b40cf4047800a020a01ac01d031e00d4053800b001201a401680b700ce011c0b04067805a0752023c035014e002c15b8068806b011c065800b006a01a2023c01d0106046416b811903e219145c84041835200b40c5804703e100b60168067003a0104005837501de05d42f581f51af100b6033801d00160dd4016407382d23e3a033c00b06ea04a40a781750bd62f4a020c00b06ea422c7c5812904f100b607382e4802b00b4008800b0082005401680410016004484583cb049e07140338069802200140778011000a039c60340679dce0d0c19882a3055101060058011211600140f881b500ce049408e8087050a093c0a98375063227c40f1848d0082028c0b98605070a14ca033c1b5001600440028501024e0a141ba819f02320b5c5ea837d019a002c7738a4904ea0dd4216809301ba040408780f1182100b6008800503e2019c0da802d143e13240924067801600440f980158b760054094405d825216ea00ac00500160dd452483010f92198400a402d801600440f88607000a05440f9855d050a0dd4524819f034a1f2400a863721fa0c642c08b8f0f2e01043968c7d02310046008802d00b7046400e80e5010606cc0c581f10c8a029c345872d1dbd004601680370232050c0d480a703e20394322801080a3053c5da40478c8a029c3d8870701fe046495180e4805b029c02381a900a2057c0f886450016049c32991c5005a380a028c0470352029c0f8864502be077c0718082808f011c005837502e9011e023800b06ea17aa023c01d00160dd4073813d05ca04a46bc404193e2139c051403f80120ac201cc0c9001238d200ac00b00b20dd400a8a49085a3b9c13a8254806b129c14f4029814239b2012c48916663952005c00b0052029c023811901ca191c01a801d004a020a01ac00b0052011c072811900e6034a014c0470c8e046401480510016039c00a818f0106077c01a80ff045200dc0a791fb2492027426f8725086a1c1401c81a5034e2e340f84039840e01a4306826307e100d600a808303be063c08c864709d636c43e693bd07061e4c3b2807321464b840d881f10646022c85d80fd08bd00a60148015010500a608c8041005200d407f84eb008d00d616382ab05ca04f400582a915ae004c185402985560b9409e800b005200d40a7825106a100d6155822880530aac172813d013a00a430a80ad1de20aa46a3915b0bd605d46bc4029829e00dc06882110e2e185c0da81db181100960b6838280231a2c384879f0e4a069c63e90af24e20b02005c00b032e002c301818b002206c44e98413188900460058e4d0315002e008815f008e00943018119003a020c11481df01ca039c2f580410052040408182910a0e01d4131829109f6041c29b800a80531a1c82b805b076e06d2012c01103e2011c093815f0052010400e8083007200d411481df004900e6093801102be0aac04180cb023208a40a58116806b004413181270ca6057c0958603086a019c00e8e2d023208a404180e5006a185c89d40358c0600e42fe4029824e194c22286850c061a1c01482e304c600d421a801d1c5a0464041807904b600fc7d385fd036a076c106822a807f096c34186030d0e185c8de805b0fb2) (ReplayFast.packedGroup 6 0x1c2021c043014e04b2015c02b18420d543d040b39fe6044c059879f01fe111c392896d024a281c8048a2a8227191432386250ada070404d8971081e29f207fcff30a1640fa021c02d0085036e7588c6e8167285c60f922280870294993804303863a441334043825a010c05988c480b700b414e404d805a016c0014043816603340648d4b02fe010c0268e2680b70dac096404d835e2a0a021c0b3019a0324026817f0d1e11a4089804306ea4322026c05b142e02cc0669081019205fc5aa80db02624c9c82c802d024e3bf449489871466125c0d3804d081244c47488cf480b702cc0669081019205fc5aa80db013a05ac07f8943059a016c54a40ff8166033484080c902fe04c4016809d02d603fc9939059024e3bf40bf8497059a0b1c02681411202355a026c0bf009903fe05980cd01922d5406d80ff026724343d3894881ff092417c8725213a319409940db8d1e1a3405980ff0ac604f41af8e0b01b648ba098c0b3019a0324016809d02d62a3c3238131135a255405980cd019242b49408617043a452a098c0b3019a03245174113822611a492d81310085052e005846e828b2e9c5cc800103a22e5a040c0811132045403c89ad133a0dc44d14081a7ae02040788cae8287294c1758ec1048643920a0c249122d04f605185b68273287c9bd8a7e82030afc023810105b904d622290eb1b9901ee6c082511dfe155c03d4133813626c487c8a32825f0ff40be87531e3d009e0e381c9004e397a095c5070a1e088c064855480e7294c039412980163b8a093d2bd1f29036e06d86d28033009c00f80190d59008e011801f00323cdc0f785fa8197032c00341258b220bda033c06711bd03561cb839501a9048e00583771e7e11342334121800e33fc0498cfc800b056400240a5814a001208fc2e70009047608f80048237153400241198b4a001208bc4d1000901b60368004820b041400240438086001208ac9630009044e6bd8004821f239c0024107a2660012081cbf9000903fe9c5800481e34e3400240efa46e0012076d36b0009039e850800481cb4b6c00240e3a556001206fd22b00090376744800481ab38c400240d3895a0012066c6790009032e339800481931a7c00240c78ce2001205ec66f000902de32f80048167197400240a989560012053c5df0009028e2f08004812719dc002408f8cea0012043c4a9000901ee9eb813f0d2601ec107406f855a0012025c06711c100f60338890805300f4045804b005201bc043808e805304b4045802d0052028c00080b280530014096804b005a149404e8007100600a433b839512d2377c30b8093230e17040548902812700b4096802912d203cc1ca85250126357c6128bb908f203dc6b382db194500a6002802d1d6204b42928bdf01c21dec657854d0052142c34a822f1b8a188c09f4029800a00b40968eb10a4a2f7c070877b195e153448186510a621e143c0876b1bde1a5c6e0802d120625a4014844508fa07242d74093800a00b400386771d2a25a428684450ace0dc4298877b0f061d8406c890118fe44044b78aed1b1901be016806e809700147f880c5005a09940b28f1b1e32012c6478ca303a232b4049404b9fe20314016826502ca01040258173017a125c50b40939802024c668403d805a04b401e80a7016e028c7f882e48147031c6798d210146073c6d040c7800a00b400380c505ca36746798677230e0dcc6d040c5805a08fa05bc001014e00b4059c005000e3c3c78c92bd1b3a34846aa867703a23682053c12d005a001c0538275016602dc0b280bd0097001425680070cee19c478d83951e1e3c6404b809917e2012c62c8cd301ee2f8205ecbdf18ae3c6c20140b7800a04b4053800704ea00b44b68803095a2f7c070877b25b63cac26640b3800a00b47499165255625b2053c00505a600b405393891f7a25b495580ad8392071c04b8f10814f0014169802d0146029c2568ff112d9029e67e8d2f039e370a051c005005a001c33b85df19fa34bc0e68d65072e03047838ff1018d00f601e802d01460b94049808714e6200a051c179012502860278234812703e4678403d812605e4049808b005a03b47138c3b170e00f4401845d188d024e240802d012609940b28c0101fa2e1a049c0051d62022c016808f12da133491b855325b64fc4113877a811f004c65a408b805a0b94044d2bd1e1e3fc2043c0871c4a30ea043c0f9178d021600292370aa6072c11140838c1a044a01fc005044a002423383310a9a106c9bf803e80ff0014255812c80fb001400385a3001501e600280d5000d01d600592bb061d01ae5f7815d1f1d01a60168069000a261c2558011143e01ac0bf8e5b0b1628ba035c987143e03a400289870956004403a807900160dd451a8837037a054c0028a0b0d3e022449481a700d62bec8b28afc80f3001428d8a3280eb001425592ab145e05fc50f8e5b0b1501a6002851b00d201d403c8645136101e603c816d00f901e6002851b06ea01e203ec2cf06ea01f4277899480fb001428d830b07060b4c4d889ad102a25cc02d816f1f7a07944864075800a01a4167851b06ea12ac292817109d205fc03a8079134612348e940798b8647844c940758c8a2b4c24689a080d301a4167807502da39d203ac0050a0e12ac14f850f154e0014255800b08de1a7c1b74069800a))) (q (q (ReplayFast.packedGroup 6 0x9e011896d010e13e4096806b08dd008e0968027143e007c02c80dd06ea2ab401b803f005627c4552899f14b20b1c32286050caa008c78487d4807f00fc55340378152002c01b8055873611ba01bc0a90016007c06686370731009e00f8027025a02a4005846f08d20e6c06f4027804e00dc01fc087008613e400f812d00f201b405f817a806f009c172807f008604a401b806b00ea0a6c5f88054806f002c021846700123bf412081230535009e015807f004e00d6120829e804f007c09680dd00fe004403c89f105ca0a6c01f80270246027c10d850f01222254692402b803e13e40438558803f1a3c047846f025a0cc41a18073011e01ac016801100be0dd402c868f0196032414f8469048218ec31f844f04f606dc7938de9003e00ac01b821a8057094401a802b027201c2039c12d0d1e1a340478ef100e60d0c1e592e280e71a3c047846e80e302ec64f405f8d1e023c237838d02590176006861700be01744d9405f80be03140208265001a185c4d9898713622434071811d0c8a0b340d3860724e215bc26d809d01520abc237405f801a26cc4c38973025a038c4d6837d134501762b5814d011a0474096400d805a017406580230b26185c006805f00e60e3c4c389b10c8a01c4781890d016a1f144b984db05ae0b1c185808123c101ce30b859300ba0034165805f8146017a006c12d001a0694039400d805a0174049802300fa04b405183a907463c6c055800d02962672006c9b1130e0c8c4ca808301ce137c4d6850b001902ae03e8f1b00ba04b41d183a90046028c01689b10aba261c40880930b92186c328857f0f1a1e5c6f786fd03ae07642cd824b1b5a36ac65e852f05e204bc34d407d825a01ce016802300ba261c05189b101963ac412680711e06243410b87c480e3008c016805d130e024c0b5816d02e622644d684cd01c9018e22e814b183d0176096805d0046185c031802d133a4d748b18f71020e191c0ed81a5132a13ac0d88273121a482c3d280d91bf9018e03885cd00c501c60118069805a26c2031c05d0046157403180ed016e26744d18489161626543068435030a039a031c05d009e008c04e802d133a26b4034800d801a24340b98497161a0b4c7df806280d314344d1405d805a013c011805d04a2243406c812d00fe01640088297136230ac6b580fb1e050176011812d023e01a444c404f804600b44c34023825a008c13f86510b26185c0de804f05ca10244e3825b0cb21c3c3c7805d00e20fe40e38a33029a45b449440718b26185c693821f0b9a28cc9bf8fe280bb1e3c2c98093017a032c0518a330c8a15748b687ad1252110c3078693033a01f46918a17092e111c1118a2e809f06f413f861704ca03140b2804f014602d451991691251013e0de85930c2e013c2e6859514663f8c50f937f01d20a22027cc19008b03a450f402380460b340f982d90b26185c124825121f20bcc2d881bd0e4e1be43888799050601142ca8f2504fe0fe47f1937f1a1101160de82d90506094413f86510b26373c1f481a508f22aac1fc91631a0e028c038402385b2185c01182c7008a06f402e860b12b21734027405d8f4a0394075404f84fe33041328165018a1e943488057009e09fc09e80e90a1e303c0398c16809f424c60c40458c2e008c16382cf04fe011415089e718da2392022c0b5115a03c44f84023808a0b6413f8617009e03f40558125004601e44a1805d020a255202ec1730265008e2e6864512723fcc37a8789110e250c02e807f118215a41328023055d04962e686450c061a3430689390dea1e24443894300fe15a406f92a4815703f42e680450c1e06f416c827f0b26084c69380ab257a086207ec045009e09fc32885930c2e256430781bd04260b6413f8125016a0b944fa8d23175e096c07e8d36824b031c0038ac305422aaa027c2d904fe164c30b804f018e001c63f80eb92aa0a844a4404f87f24d749e6860b0aca458c7b881a1042a06c402780eb0232250c00592e281d744c495e80ea823312244a44045808a028c09640458c2e011432881bd0196024c16c827f0b2625640a681c70f8a01f454a80b505ca27d4691825b092e34dc561816d01e223ea05ac60f016a0462022c55d0b920b6432881bd024a0114024879c824b19142ae81250262096c0de82d904fe185c095828301d204f6065894913ce183c90681e90d2608d4636897f0bfa0f940fe412b8c8a1574092813104b6097412c81bd0aea0b6430c861b0ca21c4c35787110f361f843938d8723020bcc17a824b02920a9c37f874302d618642c98617027a18ec09589491f86279a095d18101264874287812b048e08e44f8895510d22fcc7f8413d82d6460428380bd012609fc09e921d025627c40ce8113041104f606580bd033a19042f2894913ce0a1c307857118da07a434982fd027216ac68141318ca21eb438792d0824b0b6430c86510c6206f496881871a6e1c4c38881490f361c9c6c382f300920c0c23b81670e7a0a1c0964119a22248347e181e9208218f49f9406580ca010c7a9823d0936188c2f38c6b17de032411b406b86860cc4035817f25aa0dd49c0815b0d5a086a035c00b08d218dc14f837500860324076839f00da01aa003c119000d044e662800681ff459c00340c7818e001a05ec0bd000d024e0498006811f023c0034071805a) (ReplayFast.packedGroup 6 0x4b401bc0a70001009e323802d002626cc16c88fd14ea483c37a402581e2094200bc03f006a00c4017803702e60df41509021002e009c16980248073004c034401f806e12240968013003e00b4240801500722ab4020899e808725b44f8825b0fa63be2020c5cd001d00f604980008027004c0964009801200f201fc0091b0900a60048028802b005408d403b801215b201cc009018500de0048a8e806b002404e4033802a05ea018c009142d00be00480668057002454a40278012266a011c00915310076004899c803300244b340178012278200ac0cb0001004e0518000801f00340de82d9237a25f43ed862f16d1001e00282451e363c7400740058002001c02190811c4e035c0518017013600340008f1d1e360914049802d01163fc48c18023000a0194671890d20a61f742ce4007811600240038013183e12245ca40138012000409680a701ae003432880a301360e5c1d183a9183e024c016801500261f2478780951ea603d466e8beb01ee318200ac02d034a069c7f88900802708841228001012617246428bab246633e40908cfb0162051c8d48325063a116402483fb0bb21d6c14581bb019e0ae2003c0010126004c0c68cb71736018c65840059b4e310c07c8bce8003022c0008005004e038445f800722c204347f88fbd0326014401d93be800f001c008c02d0045001e0008011000e031c31c801f00263cac65b40118002007c01680f30002287c002802d004e0044074812d01c230f475883a707420e545818c3b186a00c461b40118012027400889808007010c01680ac8003005400c800104a2000c6a580070c7201da001ceeb1b023ac40608f191cae01ec09b4001805a008c172802b003a00b4000827b01fe000c758812d009a0db40df80d4805700240b5802d1d623c6ca0b827b0ea218e4003809d01b632bc007822f0a0603346608481016500667f88f1b002a3fc40168eb11e1e00ec09b8097257a0434152801900a24efa00ec01300a50056002802701c200b444c82d9005e01040628ff100660054015801c806700b4050402f805e001401380e1005a226416c88ad1bc6096c20788e4805f001401380e1005a226416c8655048a09244438c7f11f600ac4568de304b600bc72d8015037234da017c005004e038401688990c8e029447280b911f900ae002802701c231fc47d80c5002a029408a88e511fa23542448308802b00b40bf8e5b00a64af400a40278012012c004802b048a009c50b802d133a0b6402d82e513c6004c004825b142e0b1c16c8655255a34dc00681b91532010c029402b801200b44ce8009005e00ac50b8a8f02e600b416c82f70e4637bc99c822f0066036c1c382e5193500ce78b8c32804f009c017c0070c723ac40158f2b1f49009e0048c1f04a2285c0168005151e05cc01380c70c7209ec0798f1b194a03e45fb4027801200ac50b8a8f02e6094460f812d005a3ac465780cd01e612041d383a1072a00bc78d8ff1004d00be09f8137164e328c64e8c9f04624d7c019402b8012012a013c009013a307c1288a17005a200c1728f691aae2b547068c9b011e180c90f8e0902fd00961358100803f002450b8489143d004699880f7204100160028011003e0b4c7df401f802209940168089000a0af400981e122b2009a008c02d05ca008c015802d00460b948c38f19271d0016004801f183e00b40178265000a00444c38a2f172a284c1b8802505a6011c45f40058012007c0178005183e09244a4802d121a0b6480d8359004a2554443822300ad007e128801f177900be0168034803f0024002801f005e28cc5618a9502e63eb4555402f800a007c0168251006a09940b28b83005e01144c3402f80120274017800902e604244a18fad129100be004809d21b225544d6914b059a47f200fc251000a04b405280d3053200bc00f8a1e805f03a40178489177500be0048251005a2e0c149811310062eca002c02d025a001401a802f05a60314128803702fe396c0a28584806f3c147b88b81068900be002812d006a03140178251024e4af400a8e5b1ee2458c19e8272806b0b94011802f84a200ae009802797662f345cd81d31e362ea2011d1791e4100160168009000a0044011899d121a268c096844509120b3408b899524160c12011c005025a0076004801101a6038c12880c50226007c074801d0912378460f8a99001a489200fc94900de0034068401d98be309c0e88c148023002450b8a1f005a04b405280c5022612244c380d31d1628d2002c009025a034c071800505ca004450b8987143e28d40278409037a12246d393791a450046096800522f20024096800504a20b940088c1f1765004609680d3000a09441728bc91766092408c400b822208bc09d4009825a0024054800b08d1002600f80090c6e01fc0664009805a024c005812d08d218ec237833106860a7c05e80091e0a3fc46ed8039032a00640858142801300b40118525001201fc096806b0ad205fa004c12d0152008c2928035025a02a4005802305ca004400e8d9f00560e942858008803b0044011850d12d1004609680a9053e04b4054802305ca004401b8d9e802304b4054801100460dd44b4848d003a31740b9802f004e086a015cd9f0016007c0668637073a119a013c80b1031008e096802312da043c011896d09f2009c015808700a9)) (q (ReplayFast.packedGroup 4 0x94400280110801005e007803d00163c3c78d80950132154c29180ee802b00f4005800f1fe23c3c78d80990109004e2ed8000801f0934000400b807a004c006812d0012003c005802d1302287c074844501e6007c32a8a2b002a28b42ae81bd0086031460a400f8012004c01d400d8062002609680370016005c004802d0002172400789ac801304b400b802d01a600042e483a9001a006427d8223001e0024223802d0002172400780090072157400e80e1080d007601680010b92003c44c400d825a034c00083a909fa03bc0b58f1b1fe200042e48017005a0034328800f255a25ca00bc00b025a00b47588017003a034c000802107520e8c1cb84fd005203bc0458f1b1fe2240c6ca8b5f015e363a010c12d005e007406980010752006427d8026803b002c5624019806602fc0774017955a122401140038126172401680f3037a03a460a80030205002e09680130002029c016800b002e2ab46ef850d146a04d402e401780021724016800b001a377c50f800f1345002e009802b025a00dc0188173002e2ab401680310a4a003432892ad00320084005850b0d2e1f6c3cc859d0039008601880410011002e758822f01b6002a00cc0310082006200bc03102e600b429280350ca600fc00b837d05424084006801900120b4c5488020808b) (q (ReplayFast.packedGroup 2 0x287c004802d130e0114016800d000200140b58015000e240c2448002800f00b4007803d0026002c0088019000a001c04580f3004a1002008c00b000a389c00d8007017e005c13d8269002a022c27e84fb0446420c29c806117de236c00881fe800b00b4005800f1d6200f40098017002a022c07980ef042e) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29792 : (runProg 6 (evenMask 217) (s29792,get4 s29792 0) p29792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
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
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29792 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4228,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1099,(R Z5596 u96 96),Z1099,Z1099⟩,⟨(R u7 Z1990 7),Z7197,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z293,Z4930,Z293,Z293⟩,⟨Z1358,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1358,Z1358⟩,⟨Z2242,Z7398,Z2242,Z2242⟩,(R Z3123 u122 122)⟩,⟨⟨Z599,Z5208,Z599,Z599⟩,⟨(R u1 Z1672 1),Z6906,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z7568 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3524⟩,⟨⟨(R Z808 u96 96),(R Z5436 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1823,(R Z7038 u74 74),Z1823,Z1823⟩,⟨Z2585,(R Z7761 u28 28),Z2585,Z2585⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4391,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1137 7),(R (R Z5623 u96 96) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z7241,Z2030,Z2030⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z330 71),Z4969,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1387,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1387,Z1387⟩,⟨(R u12 Z2260 12),Z7438,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z652,(R Z5239 u96 96),Z652,Z652⟩,⟨Z1726,Z6929,Z1726,Z1726⟩,⟨(R (R Z2452 u107 107) u127 127),Z7600,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3613⟩,⟨⟨(R u65 Z856 65),(R Z5475 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1859 68),(R Z7076 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2638,Z7789,Z2638,Z2638⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4541 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R (R Z5669 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),Z7263,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4989 u96 96),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5838,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2319 u61 61),Z7463,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3384⟩,⟨⟨Z705,Z5271,Z705,Z705⟩,⟨Z1752,Z6968,Z1752,Z1752⟩,⟨Z2488,Z7669,Z2488,Z2488⟩,Z3649⟩,⟨⟨Z958,(R Z5514 u96 96),Z958,Z958⟩,⟨(R u117 Z1911 117),(R (R Z7132 u28 28) u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2662,Z7843,Z2662,Z2662⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4644,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1254 57),Z5725,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2159,Z7289,Z2159,Z2159⟩,(R u121 Z3059 121)⟩,⟨⟨(R u12 Z453 12),(R (R Z5018 u56 56) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1591,(R Z6888 u74 74),Z1591,Z1591⟩,⟨(R u62 Z2356 62),Z7492,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3451⟩,⟨⟨(R u71 Z745 71),(R Z5418 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,Z7006,Z1787,Z1787⟩,⟨(R u57 Z2516 57),Z7714,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3708⟩,⟨⟨Z1051,Z5546,Z1051,Z1051⟩,⟨Z1955,(R Z7164 u74 74),Z1955,Z1955⟩,Z2706,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4319 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R Z5602 u96 96),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z7201,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z2792 62)⟩,⟨⟨Z297,Z4935,Z297,Z297⟩,⟨(R Z1366 u28 28),(R (R Z5765 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2246 12),Z7412,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u62 Z3193 62)⟩,⟨⟨Z625,Z5212,Z625,Z625⟩,⟨(R u65 Z1694 65),Z6912,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,Z7581,Z2402,Z2402⟩,Z3534⟩,⟨⟨(R u1 Z817 1),(R Z5441 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z7050 u74 74),Z1830,Z1830⟩,⟨(R Z2607 u122 122),(R Z7766 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4428 u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1145 7),(R Z5630 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),Z7245,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z2940 57)⟩,⟨⟨Z334,Z4973,Z334,Z334⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5800 u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2280,Z7442,Z2280,Z2280⟩,Z3328⟩,⟨⟨Z663,(R (R (R Z5244 u56 56) u96 96) u120 120),Z663,Z663⟩,⟨Z1735,Z6937,Z1735,Z1735⟩,⟨Z2459,Z7604,Z2459,Z2459⟩,Z3617⟩,⟨⟨(R u90 Z895 90),Z5488,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1863 68),(R Z7086 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,Z7796,Z2645,Z2645⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4559,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1193 20),(R (R Z5695 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),Z7270,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z370 71),Z5002,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1509 62),(R (R Z5854 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2325,Z7470,Z2325,Z2325⟩,Z3390⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,Z6976,Z1756,Z1756⟩,⟨Z2495,(R Z7688 u28 28),Z2495,Z2495⟩,Z3665⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5519 u96 96),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1925,(R Z7141 u74 74),Z1925,Z1925⟩,⟨Z2666,Z7849,Z2666,Z2666⟩,Z3874⟩⟩,⟨⟨⟨Z247,(R (R Z4664 u56 56) u120 120),Z247,Z247⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5732,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2185 u74 74) u122 122),Z7300,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u12 Z503 12),Z5029,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6892 u74 74),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u62 Z2364 62),Z7513,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3458⟩,⟨⟨(R u71 Z751 71),(R Z5422 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1792,Z7017,Z1792,Z1792⟩,⟨(R u121 Z2542 121),Z7727,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3718⟩,⟨⟨(R u117 Z1058 117),(R Z5557 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,(R Z7168 u74 74),Z1963,Z1963⟩,(R (R Z2717 u84 84) u120 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4357 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1123 u94 94),(R Z5609 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),Z7220,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z317 7),Z4956,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,Z5772,Z1372,Z1372⟩,⟨(R u12 Z2252 12),Z7420,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u126 Z3207 126)⟩,⟨⟨Z635,Z5224,Z635,Z635⟩,⟨(R u65 Z1701 65),Z6920,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2417 63),(R Z7591 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3575⟩,⟨⟨(R u65 Z840 65),Z5457,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z7061 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2612 u122 122),Z7774,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4443 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),(R Z5636 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z7253 u28 28),Z2058,Z2058⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z342 7),(R Z4980 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1470 u61 61),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7453,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3341⟩,⟨⟨Z680,(R Z5259 u107 107),Z680,Z680⟩,⟨Z1740,Z6941,Z1740,Z1740⟩,⟨(R Z2475 u64 64),Z7625,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3632⟩,⟨⟨(R u90 Z908 90),(R (R Z5496 u56 56) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1893,(R Z7107 u74 74),Z1893,Z1893⟩,⟨Z2652,Z7819,Z2652,Z2652⟩,Z3841⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4591 u107 107),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5710,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),Z7278,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u1 Z398 1),Z5006,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1520 62),Z6057,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2339,Z7479,Z2339,Z2339⟩,Z3430⟩,⟨⟨(R u7 Z722 7),(R (R Z5289 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,Z6983,Z1761,Z1761⟩,⟨Z2501,Z7698,Z2501,Z2501⟩,Z3677⟩,⟨⟨(R u20 Z977 20),Z5534,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1931,(R Z7147 u74 74),Z1931,Z1931⟩,Z2680,Z3878⟩⟩,⟨⟨⟨Z270,(R (R Z4699 u56 56) u120 120),Z270,Z270⟩,⟨(R u121 Z1279 121),(R (R Z5740 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z7322 u28 28),Z2194,Z2194⟩,Z3107⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5036,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1614,(R Z6896 u74 74),Z1614,Z1614⟩,⟨(R u126 Z2377 126),(R Z7529 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3503⟩,⟨⟨Z774,Z5426,Z774,Z774⟩,⟨(R Z1814 u67 67),Z7024,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7734 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3735⟩,⟨⟨Z1070,(R (R Z5569 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1974,Z7179,Z1974,Z1974⟩,(R u117 Z2755 117),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4372 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u94 94),(R Z5615 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z7225,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z322 71),(R (R Z4963 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,(R (R Z5780 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2256,Z7429,Z2256,Z2256⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z647,Z5233,Z647,Z647⟩,⟨Z1712,Z6925,Z1712,Z1712⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7595 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3591⟩,⟨⟨(R u65 Z849 65),Z5467,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,(R Z7071 u74 74),Z1855,Z1855⟩,⟨Z2623,Z7780,Z2623,Z2623⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4515,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1167 71),Z5656,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z7259,Z2071,Z2071⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z362 71),(R Z4984 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,Z5821,Z1487,Z1487⟩,⟨Z2308,Z7458,Z2308,Z2308⟩,Z3376⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5265 u56 56) u120 120),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1746,Z6955,Z1746,Z1746⟩,⟨Z2484,Z7631,Z2484,Z2484⟩,Z3642⟩,⟨⟨Z917,(R Z5510 u96 96),Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z7123 u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2658,Z7826,Z2658,Z2658⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4623,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5718 u107 107),Z1235,Z1235⟩,⟨Z2145,Z7284,Z2145,Z2145⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z430 65),Z5013,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1560 63),(R Z6884 u74 74),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2346 u125 125),Z7483,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3445⟩,⟨⟨(R u71 Z736 71),(R (R Z5300 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z7001,Z1765,Z1765⟩,⟨Z2506,Z7702,Z2506,Z2506⟩,Z3692⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5542 u107 107),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1950,(R Z7157 u74 74),Z1950,Z1950⟩,(R Z2687 u56 56),Z3882⟩⟩,⟨⟨⟨Z289,(R Z4924 u96 96),Z289,Z289⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5753 u107 107),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2207,Z7368,Z2207,Z2207⟩,(R Z3118 u122 122)⟩,⟨⟨(R u12 Z550 12),Z5042,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6900 u74 74),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z7542,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3510⟩,⟨⟨Z799,(R Z5432 u96 96),Z799,Z799⟩,⟨Z1818,Z7031,Z1818,Z1818⟩,⟨Z2576,(R Z7739 u28 28),Z2576,Z2576⟩,Z3741⟩,⟨⟨Z1082,(R (R Z5584 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z7192 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u117 Z2766 117) u125 125),Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4232,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1100,(R (R Z5599 u96 96) u107 107),Z1100,Z1100⟩,⟨(R u7 Z1992 7),Z7198,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2772⟩,⟨⟨Z294,Z4931,Z294,Z294⟩,⟨(R Z1362 u28 28),(R Z5759 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2243,Z7400,Z2243,Z2243⟩,(R u62 Z3188 62)⟩,⟨⟨Z609,(R Z5209 u96 96),Z609,Z609⟩,⟨(R u1 Z1674 1),Z6908,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2394 126),Z7570,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3525⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5437 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1824,(R Z7042 u74 74),Z1824,Z1824⟩,⟨Z2586,(R Z7763 u28 28),Z2586,Z2586⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4399,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1139 7),(R Z5625 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z7242,Z2041,Z2041⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z4970 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R Z5794 u107 107),Z1390,Z1390⟩,⟨(R u12 Z2261 12),Z7439,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3319⟩,⟨⟨Z653,(R Z5240 u96 96),Z653,Z653⟩,⟨Z1729,Z6931,Z1729,Z1729⟩,⟨(R (R Z2453 u107 107) u127 127),Z7601,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3614⟩,⟨⟨Z859,(R (R (R Z5478 u56 56) u107 107) u120 120),Z859,Z859⟩,⟨(R u68 Z1860 68),(R Z7077 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2640,Z7791,Z2640,Z2640⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4543 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R Z5673 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z7264,Z2083,Z2083⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4996,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5840 u56 56) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2320 u61 61),Z7464,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3385⟩,⟨⟨(R u7 Z707 7),(R (R Z5274 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,(R Z6972 u28 28),Z1753,Z1753⟩,⟨Z2489,Z7671,Z2489,Z2489⟩,Z3651⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5515 u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u117 Z1914 117),(R Z7137 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2663,Z7844,Z2663,Z2663⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4649,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5726,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2161,Z7290,Z2161,Z2161⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u12 Z455 12),(R Z5022 u107 107),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1600 u96 96),(R Z6889 u74 74),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2358 62),Z7503,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3452⟩,⟨⟨(R u71 Z746 71),Z5419,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z7007,Z1788,Z1788⟩,⟨(R u121 Z2535 121),Z7715,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩,⟨⟨(R u117 Z1053 117),(R (R Z5548 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,(R Z7165 u74 74),Z1957,Z1957⟩,(R (R Z2714 u84 84) u120 120),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4320 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,(R (R (R Z5605 u56 56) u96 96) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z7206,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨Z298,Z4952,Z298,Z298⟩,⟨Z1368,Z5768,Z1368,Z1368⟩,⟨Z2248,(R Z7413 u28 28),Z2248,Z2248⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z628,Z5215,Z628,Z628⟩,⟨(R u65 Z1695 65),Z6913,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2404 63),(R Z7588 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3550⟩,⟨⟨(R u1 Z823 1),(R (R Z5451 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,(R Z7051 u74 74),Z1846,Z1846⟩,⟨(R Z2608 u122 122),Z7769,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3764⟩⟩,⟨⟨⟨Z35,(R Z4431 u96 96),Z35,Z35⟩,⟨(R u7 Z1146 7),(R Z5632 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),Z7246,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z336 7),Z4974,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1447,Z1447⟩,⟨Z2282,(R Z7444 u28 28),Z2282,Z2282⟩,Z3333⟩,⟨⟨Z667,(R Z5245 u96 96),Z667,Z667⟩,⟨Z1736,Z6938,Z1736,Z1736⟩,⟨Z2461,Z7613,Z2461,Z2461⟩,Z3618⟩,⟨⟨Z897,Z5489,Z897,Z897⟩,⟨(R u68 Z1864 68),(R Z7091 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2646,Z7798,Z2646,Z2646⟩,Z3833⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z4567,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u20 Z1199 20),(R (R Z5699 u56 56) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2115 121),Z7274,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z387,(R Z5003 u107 107),Z387,Z387⟩,⟨(R u62 Z1510 62),(R (R Z5860 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2330,Z7473,Z2330,Z2330⟩,Z3425⟩,⟨⟨(R u7 Z716 7),(R Z5283 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z6978,Z1757,Z1757⟩,⟨Z2497,(R Z7693 u28 28),Z2497,Z2497⟩,Z3670⟩,⟨⟨(R Z969 u67 67),(R (R Z5529 u56 56) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1927,(R Z7142 u74 74),Z1927,Z1927⟩,⟨Z2668,Z7850,Z2668,Z2668⟩,Z3875⟩⟩,⟨⟨⟨Z267,Z4665,Z267,Z267⟩,⟨(R u121 Z1274 121),Z5733,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2186 u74 74) u122 122),Z7302,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z519,Z5030,Z519,Z519⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6893 u74 74),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2365 62),Z7518,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3472⟩,⟨⟨Z758,Z5423,Z758,Z758⟩,⟨Z1794,Z7019,Z1794,Z1794⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7728,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3719⟩,⟨⟨(R u117 Z1062 117),Z5559,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,(R Z7169 u74 74),Z1971,Z1971⟩,(R (R Z2718 u84 84) u120 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4359 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u94 94),(R Z5610 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2013 71),Z7222,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z318 71),Z4958,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,Z5774,Z1373,Z1373⟩,⟨Z2253,Z7421,Z2253,Z2253⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z641,Z5229,Z641,Z641⟩,⟨(R u65 Z1703 65),(R Z6922 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,(R Z7592 u28 28),Z2423,Z2423⟩,Z3577⟩,⟨⟨(R u65 Z843 65),Z5458,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1852,(R Z7063 u74 74),Z1852,Z1852⟩,⟨Z2613,Z7777,Z2613,Z2613⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4447 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z5640 u56 56) u96 96) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R Z7255 u28 28),Z2061,Z2061⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z343 7),(R Z4981 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1471 u61 61),Z5817,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7455,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3372⟩,⟨⟨Z682,Z5260,Z682,Z682⟩,⟨Z1741,Z6942,Z1741,Z1741⟩,⟨(R Z2477 u64 64),Z7626,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3633⟩,⟨⟨Z909,(R (R Z5500 u56 56) u120 120),Z909,Z909⟩,⟨(R Z1894 u53 53),(R Z7119 u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2655,Z7822,Z2655,Z2655⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4595 u107 107),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5711,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z7279,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z424 65),Z5007,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z6333,Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z7480,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3437⟩,⟨⟨(R u7 Z723 7),Z5292,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,Z6986,Z1762,Z1762⟩,⟨Z2502,Z7699,Z2502,Z2502⟩,Z3689⟩,⟨⟨(R u20 Z983 20),Z5536,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1937,(R Z7152 u74 74),Z1937,Z1937⟩,(R u20 Z2681 20),Z3879⟩⟩,⟨⟨⟨Z271,(R (R Z4723 u56 56) u120 120),Z271,Z271⟩,⟨(R u121 Z1280 121),Z5741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z7344,Z2196,Z2196⟩,Z3115⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5037,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6897 u74 74),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),Z7534,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩,⟨⟨(R u12 Z777 12),(R (R Z5428 u56 56) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7025,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7736 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3737⟩,⟨⟨Z1076,Z5570,Z1076,Z1076⟩,⟨Z1975,Z7184,Z1975,Z1975⟩,(R u117 Z2758 117),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4379,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R (R Z5617 u96 96) u107 107),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z7232,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z324 71),Z4964,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1377,(R (R Z5786 u56 56) u120 120),Z1377,Z1377⟩,⟨(R u12 Z2257 12),Z7435,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z649,(R Z5236 u96 96),Z649,Z649⟩,⟨Z1717,Z6926,Z1717,Z1717⟩,⟨(R Z2449 u107 107),(R Z7596 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3595⟩,⟨⟨(R u65 Z851 65),Z5468,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,(R Z7073 u74 74),Z1856,Z1856⟩,⟨Z2632,Z7781,Z2632,Z2632⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4519 u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1169 71),Z5657,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,Z7260,Z2074,Z2074⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z363 71),(R Z4985 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1490,(R (R Z5825 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2310,Z7459,Z2310,Z2310⟩,Z3378⟩,⟨⟨(R Z702 u94 94),Z5266,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1749,(R Z6961 u28 28),Z1749,Z1749⟩,⟨Z2485,Z7634,Z2485,Z2485⟩,Z3644⟩,⟨⟨(R u20 Z921 20),(R Z5511 u96 96),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1902,(R Z7124 u74 74),Z1902,Z1902⟩,⟨Z2659,Z7827,Z2659,Z2659⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4627,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5720 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2147,Z7285,Z2147,Z2147⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),Z5014,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),(R Z6885 u74 74),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2348,Z7484,Z2348,Z2348⟩,Z3446⟩,⟨⟨(R u71 Z739 71),Z5301,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,Z7002,Z1773,Z1773⟩,⟨Z2507,Z7703,Z2507,Z2507⟩,Z3694⟩,⟨⟨Z1023,Z5543,Z1023,Z1023⟩,⟨Z1951,(R Z7158 u74 74),Z1951,Z1951⟩,Z2694,Z3883⟩⟩,⟨⟨⟨Z290,Z4926,Z290,Z290⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5754 u107 107),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2209,Z7377,Z2209,Z2209⟩,(R Z3119 u122 122)⟩,⟨⟨(R u12 Z553 12),(R (R Z5044 u56 56) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1659,Z6903,Z1659,Z1659⟩,⟨(R u126 Z2388 126),Z7548,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3512⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5433 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1819,Z7032,Z1819,Z1819⟩,⟨Z2581,(R Z7752 u28 28),Z2581,Z2581⟩,Z3754⟩,⟨⟨Z1088,(R Z5588 u96 96),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z7193,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u117 Z2767 117) u125 125),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4241 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1101,(R Z5600 u96 96),Z1101,Z1101⟩,⟨(R u7 Z1993 7),Z7199,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z2789 62)⟩,⟨⟨Z295,Z4932,Z295,Z295⟩,⟨(R Z1363 u28 28),Z5761,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,Z7407,Z2244,Z2244⟩,(R u62 Z3191 62)⟩,⟨⟨Z620,Z5210,Z620,Z620⟩,⟨(R u65 Z1689 65),Z6909,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2396,(R Z7578 u28 28),Z2396,Z2396⟩,Z3528⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5438 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1826,(R Z7044 u74 74),Z1826,Z1826⟩,⟨Z2590,(R Z7764 u28 28),Z2590,Z2590⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4411 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),(R Z5626 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z7243,Z2052,Z2052⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z332 71),Z4971,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,(R Z5796 u107 107),Z1393,Z1393⟩,⟨(R u12 Z2262 12),Z7440,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3321⟩,⟨⟨Z654,(R Z5241 u96 96),Z654,Z654⟩,⟨Z1732,Z6934,Z1732,Z1732⟩,⟨Z2454,Z7602,Z2454,Z2454⟩,Z3615⟩,⟨⟨Z864,Z5482,Z864,Z864⟩,⟨Z1861,(R Z7078 u74 74),Z1861,Z1861⟩,⟨Z2643,Z7792,Z2643,Z2643⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4548,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z7266,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z368 71),Z4997,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1499 u125 125),(R (R Z5844 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2321 u61 61),Z7468,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3386⟩,⟨⟨(R u7 Z710 7),(R Z5277 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,Z6973,Z1754,Z1754⟩,⟨Z2490,Z7674,Z2490,Z2490⟩,Z3661⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5516 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1919,(R Z7138 u74 74),Z1919,Z1919⟩,⟨Z2664,Z7845,Z2664,Z2664⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4652,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5727,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2164,Z7298,Z2164,Z2164⟩,Z3071⟩,⟨⟨Z493,(R (R (R Z5026 u56 56) u107 107) u120 120),Z493,Z493⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6890 u74 74),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u62 Z2360 62),Z7508,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3454⟩,⟨⟨(R u71 Z748 71),Z5420,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,Z7010,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7723,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3713⟩,⟨⟨Z1054,Z5549,Z1054,Z1054⟩,⟨Z1959,(R Z7166 u74 74),Z1959,Z1959⟩,(R (R Z2715 u84 84) u120 120),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4331,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1109,(R Z5606 u96 96),Z1109,Z1109⟩,⟨(R u71 Z2007 71),(R Z7217 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u7 Z304 7),(R Z4953 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,Z5769,Z1369,Z1369⟩,⟨(R u12 Z2249 12),Z7414,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u126 Z3201 126)⟩,⟨⟨Z631,(R (R Z5219 u56 56) u120 120),Z631,Z631⟩,⟨(R u65 Z1698 65),Z6915,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2407 63),(R Z7589 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3572⟩,⟨⟨(R u1 Z825 1),Z5454,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1848 68),(R Z7059 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2610 u122 122),Z7771,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4435 u96 96) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z5633 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2056 u56 56),Z7247,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4976 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1461,Z1461⟩,⟨Z2285,(R Z7448 u28 28),Z2285,Z2285⟩,Z3337⟩,⟨⟨Z675,Z5250,Z675,Z675⟩,⟨Z1738,Z6939,Z1738,Z1738⟩,⟨Z2463,Z7615,Z2463,Z2463⟩,Z3619⟩,⟨⟨(R u90 Z899 90),(R (R Z5491 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1865,(R (R Z7097 u28 28) u74 74),Z1865,Z1865⟩,⟨Z2648,Z7799,Z2648,Z2648⟩,Z3835⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z4579 u56 56) u120 120),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R Z1206 u56 56),(R (R Z5705 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),Z7276,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z392 1),Z5004,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1515 62),(R (R Z5866 u56 56) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2334,Z7474,Z2334,Z2334⟩,Z3427⟩,⟨⟨(R u7 Z719 7),Z5285,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z6979,Z1758,Z1758⟩,⟨Z2499,(R Z7695 u28 28),Z2499,Z2499⟩,Z3672⟩,⟨⟨(R u20 Z971 20),Z5532,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1928,(R Z7143 u74 74),Z1928,Z1928⟩,⟨(R u20 Z2670 20),Z7852,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3876⟩⟩,⟨⟨⟨Z268,(R (R Z4681 u56 56) u120 120),Z268,Z268⟩,⟨(R u121 Z1276 121),(R (R Z5735 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2187 u74 74) u122 122),Z7303,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5033 u56 56) u120 120),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1605 u127 127),(R Z6894 u74 74),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2367 62),Z7519,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3500⟩,⟨⟨(R u12 Z770 12),Z5424,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1797,Z7021,Z1797,Z1797⟩,⟨(R u121 Z2547 121),Z7730,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3722⟩,⟨⟨(R u117 Z1064 117),Z5560,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,Z7173,Z1972,Z1972⟩,(R u117 Z2746 117),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4360 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u94 94),(R Z5611 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),Z7223,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z320 71),Z4959,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1374,(R (R Z5776 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2254,Z7423,Z2254,Z2254⟩,(R u63 Z3231 63)⟩,⟨⟨Z644,Z5230,Z644,Z644⟩,⟨(R u65 Z1704 65),Z6923,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,(R Z7593 u28 28),Z2429,Z2429⟩,Z3579⟩,⟨⟨(R u65 Z845 65),(R (R Z5461 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z7064 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2619,Z7778,Z2619,Z2619⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4459 u56 56) u96 96) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R (R (R Z5644 u56 56) u96 96) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,Z7257,Z2067,Z2067⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4982 u96 96) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,Z5818,Z1484,Z1484⟩,⟨(R (R Z2293 u76 76) u107 107),Z7456,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3373⟩,⟨⟨Z687,Z5261,Z687,Z687⟩,⟨Z1743,Z6950,Z1743,Z1743⟩,⟨(R Z2480 u64 64),Z7627,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3635⟩,⟨⟨(R u90 Z910 90),(R (R Z5506 u56 56) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1895 u53 53),(R Z7120 u74 74),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2656,Z7823,Z2656,Z2656⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4599 u107 107),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5712,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2131 u107 107),Z7281,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z427 65),(R (R Z5009 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,Z6497,Z1554,Z1554⟩,⟨(R Z2344 u125 125),Z7481,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3441⟩,⟨⟨(R u7 Z725 7),(R (R Z5295 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z6988,Z1763,Z1763⟩,⟨Z2503,Z7700,Z2503,Z2503⟩,Z3690⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5539 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1942,(R Z7153 u74 74),Z1942,Z1942⟩,(R u20 Z2682 20),Z3880⟩⟩,⟨⟨⟨Z287,(R (R Z4724 u56 56) u120 120),Z287,Z287⟩,⟨(R u90 Z1316 90),(R (R Z5744 u56 56) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2198,Z7346,Z2198,Z2198⟩,Z3116⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5039 u56 56) u120 120),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6898 u74 74),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),Z7535,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3508⟩,⟨⟨Z782,Z5429,Z782,Z782⟩,⟨(R (R Z1816 u67 67) u107 107),Z7026,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2560,(R Z7737 u28 28),Z2560,Z2560⟩,Z3738⟩,⟨⟨Z1077,(R (R Z5574 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1976,Z7186,Z1976,Z1976⟩,(R u117 Z2761 117),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4383,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1132 7),(R (R Z5618 u96 96) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z7239,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u71 Z325 71),(R Z4966 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,(R Z5790 u107 107),Z1384,Z1384⟩,⟨(R u12 Z2258 12),Z7436,(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z650,(R Z5237 u96 96),Z650,Z650⟩,⟨Z1720,Z6927,Z1720,Z1720⟩,⟨(R (R Z2450 u107 107) u127 127),Z7597,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3596⟩,⟨⟨(R u65 Z853 65),(R (R Z5470 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1857 68),(R Z7074 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,Z7787,Z2635,Z2635⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4523,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1171 71),(R Z5663 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),Z7261,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z364 71),(R Z4986 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5829 u56 56) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2316 u61 61),Z7461,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3380⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5268 u107 107),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1750,Z6962,Z1750,Z1750⟩,⟨Z2486,Z7639,Z2486,Z2486⟩,Z3645⟩,⟨⟨(R u20 Z926 20),(R (R Z5512 u96 96) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1903 117),(R Z7126 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,Z7830,Z2660,Z2660⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4639 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,Z7287,Z2151,Z2151⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z436 u74 74),Z5015,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1574,(R Z6886 u74 74),Z1574,Z1574⟩,⟨(R u62 Z2351 62),Z7485,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3447⟩,⟨⟨(R u71 Z740 71),(R (R Z5304 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,Z7003,Z1779,Z1779⟩,⟨(R u57 Z2509 57),Z7712,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩,⟨⟨Z1044,Z5544,Z1044,Z1044⟩,⟨Z1952,(R Z7159 u74 74),Z1952,Z1952⟩,Z2695,Z3884⟩⟩,⟨⟨⟨Z291,Z4927,Z291,Z291⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5755 u107 107),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2210,Z7392,Z2210,Z2210⟩,(R Z3120 u122 122)⟩,⟨⟨(R u12 Z559 12),(R (R Z5048 u56 56) u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1663 1),Z6904,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),Z7557,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3515⟩,⟨⟨(R Z806 u76 76),(R (R Z5434 u96 96) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1820,Z7035,Z1820,Z1820⟩,⟨Z2582,(R Z7753 u28 28),Z2582,Z2582⟩,Z3756⟩,⟨⟨Z1097,(R Z5591 u96 96),Z1097,Z1097⟩,⟨(R u7 Z1986 7),Z7195,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u117 Z2769 117) u125 125),Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4243 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1102,(R Z5601 u96 96),Z1102,Z1102⟩,⟨(R u7 Z1995 7),Z7200,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z2790 62)⟩,⟨⟨Z296,(R (R Z4934 u56 56) u120 120),Z296,Z296⟩,⟨(R Z1364 u28 28),Z5762,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,Z7409,Z2245,Z2245⟩,(R u62 Z3192 62)⟩,⟨⟨Z621,Z5211,Z621,Z621⟩,⟨(R u65 Z1692 65),Z6911,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z7579,Z2401,Z2401⟩,Z3531⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5440 u56 56) u96 96) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R Z7048 u74 74),Z1829,Z1829⟩,⟨Z2596,(R Z7765 u28 28),Z2596,Z2596⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4427 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5629 u56 56) u96 96) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),Z7244,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4972,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u90 Z1424 90),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2279,Z7441,Z2279,Z2279⟩,Z3326⟩,⟨⟨Z657,(R Z5242 u96 96),Z657,Z657⟩,⟨Z1734,Z6935,Z1734,Z1734⟩,⟨Z2458,Z7603,Z2458,Z2458⟩,Z3616⟩,⟨⟨(R u20 Z877 20),(R (R Z5485 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u68 Z1862 68),(R Z7080 u74 74),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2644,Z7793,Z2644,Z2644⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4555 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1187 20),(R (R Z5684 u56 56) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2089 57),Z7267,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z4999 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1504 62),(R (R Z5850 u56 56) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2323,Z7469,Z2323,Z2323⟩,Z3388⟩,⟨⟨(R u7 Z713 7),(R Z5278 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,Z6975,Z1755,Z1755⟩,⟨Z2493,Z7683,Z2493,Z2493⟩,Z3663⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5518 u56 56) u96 96) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1924,(R Z7140 u74 74),Z1924,Z1924⟩,⟨Z2665,Z7848,Z2665,Z2665⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4663 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5729 u56 56) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2183 u122 122),Z7299,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u12 Z500 12),(R Z5027 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z6891 u28 28) u74 74),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u62 Z2362 62),(R Z7512 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3456⟩,⟨⟨(R u71 Z749 71),Z5421,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z7016,Z1791,Z1791⟩,⟨(R u121 Z2541 121),Z7724,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,(R Z7167 u74 74),Z1962,Z1962⟩,(R Z2716 u84 84),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4339,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R (R Z5608 u96 96) u107 107),Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z7218,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u7 Z316 7),Z4955,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1370,(R (R Z5771 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u12 Z2251 12),Z7418,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u126 Z3202 126)⟩,⟨⟨Z632,(R Z5222 u96 96),Z632,Z632⟩,⟨(R u65 Z1700 65),Z6916,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2413 63),(R Z7590 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3574⟩,⟨⟨(R u1 Z827 1),Z5456,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,(R Z7060 u74 74),Z1850,Z1850⟩,⟨(R Z2611 u122 122),Z7772,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4439 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z5635 u56 56) u96 96) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R Z7248 u28 28),Z2057,Z2057⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z338 7),Z4977,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1469 u61 61),(R Z5809 u107 107),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2289 u107 107),(R Z7451 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3339⟩,⟨⟨Z676,Z5258,Z676,Z676⟩,⟨Z1739,Z6940,Z1739,Z1739⟩,⟨Z2472,Z7623,Z2472,Z2472⟩,Z3620⟩,⟨⟨(R u90 Z907 90),Z5492,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,(R Z7098 u74 74),Z1871,Z1871⟩,⟨Z2649,Z7812,Z2649,Z2649⟩,Z3837⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4584,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5709,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),Z7277,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z395 1),Z5005,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u62 Z1516 62),(R Z6029 u74 74),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2336,Z7475,Z2336,Z2336⟩,Z3428⟩,⟨⟨(R u7 Z720 7),Z5286,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,Z6981,Z1759,Z1759⟩,⟨Z2500,Z7697,Z2500,Z2500⟩,Z3675⟩,⟨⟨(R u20 Z974 20),(R Z5533 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1930,(R Z7144 u74 74),Z1930,Z1930⟩,(R u20 Z2675 20),Z3877⟩⟩,⟨⟨⟨Z269,(R (R Z4683 u56 56) u120 120),Z269,Z269⟩,⟨(R u121 Z1277 121),Z5736,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2188 u74 74) u122 122),Z7304,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3106⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5034,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1609,(R Z6895 u74 74),Z1609,Z1609⟩,⟨(R u62 Z2368 62),(R Z7522 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3501⟩,⟨⟨(R u12 Z771 12),Z5425,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7023,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u121 Z2548 121),(R Z7733 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨(R u117 Z1067 117),(R (R Z5563 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z7177,Z1973,Z1973⟩,(R u117 Z2749 117),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4371 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5614 u56 56) u96 96) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),Z7224,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2825⟩,⟨⟨(R u71 Z321 71),Z4960,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,Z5777,Z1375,Z1375⟩,⟨(R u12 Z2255 12),Z7428,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z646,(R (R Z5232 u56 56) u120 120),Z646,Z646⟩,⟨Z1706,Z6924,Z1706,Z1706⟩,⟨Z2431,(R Z7594 u28 28),Z2431,Z2431⟩,Z3589⟩,⟨⟨(R u65 Z847 65),Z5465,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1854 68),(R Z7069 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2620,Z7779,Z2620,Z2620⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4460 u56 56) u96 96) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5650 u56 56) u96 96) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,Z7258,Z2069,Z2069⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4983 u96 96),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1485,(R (R Z5820 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2295,Z7457,Z2295,Z2295⟩,Z3375⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5262,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1744,Z6953,Z1744,Z1744⟩,⟨Z2482,Z7630,Z2482,Z2482⟩,Z3641⟩,⟨⟨(R Z913 u84 84),(R Z5509 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1897 u53 53),(R Z7122 u74 74),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2657,Z7825,Z2657,Z2657⟩,Z3859⟩⟩,⟨⟨⟨Z194,(R (R (R Z4611 u56 56) u107 107) u120 120),Z194,Z194⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5714 u56 56) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2136,Z7283,Z2136,Z2136⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z428 65),Z5010,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1557 63),(R Z6533 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2345 u125 125),Z7482,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3443⟩,⟨⟨(R u71 Z733 71),Z5296,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1764,(R Z6992 u28 28),Z1764,Z1764⟩,⟨Z2505,Z7701,Z2505,Z2505⟩,Z3691⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z5540,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1949,(R Z7155 u74 74),Z1949,Z1949⟩,(R u20 Z2686 20),Z3881⟩⟩,⟨⟨⟨Z288,Z4923,Z288,Z288⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5750 u56 56) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2200,Z7350,Z2200,Z2200⟩,Z3117⟩,⟨⟨(R u12 Z547 12),Z5040,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6899 u74 74),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),Z7537,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3509⟩,⟨⟨Z788,(R Z5431 u96 96),Z788,Z788⟩,⟨(R (R Z1817 u67 67) u107 107),Z7027,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2566,(R Z7738 u28 28),Z2566,Z2566⟩,Z3739⟩,⟨⟨Z1079,(R (R Z5578 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1977,Z7191,Z1977,Z1977⟩,(R u117 Z2764 117),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4387 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z7240,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z326 71),Z4968,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1385,(R Z5791 u107 107),Z1385,Z1385⟩,⟨Z2259,Z7437,Z2259,Z2259⟩,(R u126 Z3302 126)⟩,⟨⟨Z651,(R (R Z5238 u96 96) u107 107),Z651,Z651⟩,⟨Z1724,Z6928,Z1724,Z1724⟩,⟨(R Z2451 u127 127),Z7598,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3611⟩,⟨⟨(R u65 Z854 65),(R Z5474 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1858,(R Z7075 u74 74),Z1858,Z1858⟩,⟨Z2637,Z7788,Z2637,Z2637⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4532,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z5665,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),Z7262,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z4988 u56 56) u96 96) u120 120),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5835 u56 56) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2318 u61 61),Z7462,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3382⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5269,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1751,Z6965,Z1751,Z1751⟩,⟨Z2487,Z7667,Z2487,Z2487⟩,Z3647⟩,⟨⟨Z943,(R Z5513 u96 96),Z943,Z943⟩,⟨(R u117 Z1905 117),(R (R Z7128 u28 28) u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2661,Z7831,Z2661,Z2661⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4640 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1253 57),(R Z5723 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2157,Z7288,Z2157,Z2157⟩,(R u121 Z3048 121)⟩,⟨⟨(R u12 Z444 12),Z5016,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1590,(R Z6887 u74 74),Z1590,Z1590⟩,⟨(R u62 Z2354 62),(R Z7491 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3449⟩,⟨⟨(R u71 Z742 71),(R (R Z5310 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,Z7005,Z1782,Z1782⟩,⟨(R u57 Z2515 57),Z7713,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3707⟩,⟨⟨(R Z1046 u53 53),Z5545,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1953,(R Z7163 u74 74),Z1953,Z1953⟩,Z2700,Z3885⟩⟩,⟨⟨⟨Z292,Z4929,Z292,Z292⟩,⟨Z1341,(R Z5756 u107 107),Z1341,Z1341⟩,⟨Z2212,Z7393,Z2212,Z2212⟩,(R Z3121 u122 122)⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R Z5054 u56 56) u120 120),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R u1 Z1666 1),Z6905,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z7559,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5435 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1821,(R Z7037 u74 74),Z1821,Z1821⟩,⟨Z2584,(R Z7759 u28 28),Z2584,Z2584⟩,Z3757⟩,⟨⟨Z1098,(R (R (R Z5595 u56 56) u96 96) u120 120),Z1098,Z1098⟩,⟨(R u7 Z1987 7),Z7196,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u117 Z2770 117) u125 125),Z4227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29792 ok29792)
