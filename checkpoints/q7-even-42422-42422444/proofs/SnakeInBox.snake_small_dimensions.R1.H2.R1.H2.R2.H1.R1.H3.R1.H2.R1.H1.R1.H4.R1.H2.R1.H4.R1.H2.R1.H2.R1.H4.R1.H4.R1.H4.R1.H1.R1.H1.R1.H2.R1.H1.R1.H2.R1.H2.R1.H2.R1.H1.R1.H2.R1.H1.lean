import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s32224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309887) (lf 130857454469230) (lf 57349)) (node (lf 15369281669) (lf 123152416636952) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 1035947767908483158) (lf 1663051) (lf 1663051)) (node (lf 7181492323) (lf 891797393312530452) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293049477) (lf 3424615) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 1035913683316555804) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1130496975293464602) (lf 14966972615) (lf 14966972615)) (node (lf 13355938164705535475754) (lf 7305703369191469744150) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10182981044251920580612) (lf 918834388870463542) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 1008906378532274230) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 936857581996605510) (lf 1777753) (lf 1777753)) (node (lf 974951) (lf 7674611234566125731872) (lf 974951) (lf 974951))) (node (node (lf 2214846487) (lf 900805692213133336) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 15301689444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305051) (lf 6125039685380314759180) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 8191210143922015158310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597573) (lf 3244363) (lf 8781623061066245931070) (lf 1597573)) (node (lf 19864616996) (lf 8486276978811053899804) (lf 19864616996) (lf 19864616996)) (node (lf 981896882577490058) (lf 9150621008329054142554) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1062977070778040516) (lf 127554489204756) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 900814489246040108) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 936836691275677728) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906480301) (lf 8191210135125922136086) (lf 15906480301) (lf 15906480301))) (node (node (lf 48930482233367) (lf 14227767307) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276715) (lf 12483117114) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865689) (lf 1130525566756962392) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456441) (lf 7969849211738563002400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095703) (lf 12214255640) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 9150566955237920948296) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087639) (lf 7453232280287582666764) (lf 6376087639) (lf 6376087639)) (node (lf 3326229) (lf 1044953872214982698) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3408215) (lf 1044953874362466378) (lf 1351813)) (node (lf 1417261) (lf 10469851164) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 138003608412254) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407277777063) (lf 999907975236206612) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 8486484153190006341676) (lf 1466531) (lf 1466531)) (node (lf 14698586323) (lf 1130512369261789222) (lf 14698586323) (lf 14698586323)) (node (lf 7449747505) (lf 1044953870872805398) (lf 7449747505) (lf 7449747505))) (node (node (lf 120409073885339) (lf 16644137080) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309487) (lf 136352864600136) (lf 105015911309487) (lf 105015911309487)) (node (lf 1794139) (lf 891789696731086860) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 8781623044573571514400) (lf 2105595) (lf 2105595))) (node (node (lf 1008894837821505680) (lf 954873077803057176) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 8265123241897275113548) (lf 127007083520195) (lf 127007083520195)) (node (lf 53332690018337) (lf 127555697999884) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473693) (lf 8191246178216592326704) (lf 3473693) (lf 3473693)))) (node (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 8486457122796149047324) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 137999715434516) (lf 5436465223) (lf 5436465223)) (node (lf 9076870067985174806694) (lf 828750302432985110) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 5771558919) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 837769593363054646) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679573217476) (lf 1130514568956166192) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023603) (lf 8781415875692177211418) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477261) (lf 119852807929863) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 14630469718) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956933029675210) (lf 8191029985643268849676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249009888) (lf 1044943976207532068) (lf 17249009888) (lf 17249009888))) (node (node (lf 15235063971) (lf 1008922871206674456) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 116555346788436) (lf 119311039013063) (lf 119311039013063)) (node (lf 123709890896033) (lf 1044946173620207628) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260715) (lf 999903583229689918) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 1044942878440718398) (lf 155655)) (node (lf 6912663591) (lf 1117018059967332376) (lf 6912663591) (lf 6912663591)) (node (lf 58829979607107) (lf 1035951066443415638) (lf 58829979607107) (lf 58829979607107)) (node (lf 15504007363) (lf 101165807435796) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 3441003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 7527109346167288709164) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1130514567479771162) (lf 1712209) (lf 1712209)) (node (lf 893035) (lf 8191147084731138834454) (lf 893035) (lf 893035))) (node (node (lf 84022336846697872777953286) (lf 12483387450) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638710399019) (lf 8486511180285328752694) (lf 34638710399019) (lf 34638710399019)) (node (lf 48934106603545) (lf 138004280164422) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798647) (lf 7674638256163890004000) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112411) (lf 981870486713761816) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 16643981418) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305045) (lf 7010483400919983849484) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 8191291208715307974694) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1044943978355015748) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 102265050841116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140427) (lf 1035951066711900256) (lf 51132727140427) (lf 51132727140427)) (node (lf 1062977070777794724) (lf 936845484885409812) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 8412634126500250615852) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322191048) (lf 1130534359092019232) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 909419) (lf 7674728322658879438870) (lf 909419) (lf 909419))) (node (node (lf 1261056276323049492) (lf 1138774) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1126004372998078634) (lf 981886979388653626) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526426767385) (lf 1130534363252768862) (lf 66526426767385) (lf 66526426767385)) (node (lf 136904835801273) (lf 7969876233336327274528) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53328528793629) (lf 102261695397912) (lf 53328528793629) (lf 53328528793629)) (node (lf 7822338331541218279556) (lf 954875276960628812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025195727) (lf 828755799320117260) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 999900284157935664) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 8781623070961850581072) (lf 13221798021)) (node (lf 33538124898341) (lf 8265042150715703230492) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323589) (lf 1130491476795719692) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407143526599) (lf 999913472794427412) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187981) (lf 3539325) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 1008900881645305900) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1130534359494672422) (lf 14698569875) (lf 14698569875)) (node (lf 202317387923504) (lf 6125039693076896153626) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 8043618172539944263818) (lf 109960491614280) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015844192414) (lf 123158993305676) (lf 105015844192414) (lf 105015844192414)) (node (lf 52232909840411) (lf 999876089398591500) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105565) (lf 7010528450110397169700) (lf 2105565) (lf 2105565))) (node (node (lf 123156108116112) (lf 1026930672914726936) (lf 123156108116112) (lf 123156108116112)) (node (lf 126457260597442) (lf 8412724216084984234060) (lf 126457260597442) (lf 126457260597442)) (node (lf 12986944728738600517664) (lf 7969849200743446724620) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 8191291214212866113584) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1269899) (lf 3473761) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 1008892084881113116) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1130491477466808342) (lf 6375989323) (lf 6375989323)) (node (lf 136904835899593) (lf 7969714098252183502870) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 82814444134824463330082835) (lf 123151744958471) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505339063) (lf 116560447045686) (lf 135802505339063) (lf 135802505339063)) (node (lf 120960776315076) (lf 1130525564072607792) (lf 120960776315076) (lf 120960776315076)) (node (lf 1859795) (lf 7674737332057157451802) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663780156267462668) (lf 7114244107) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624729795) (lf 868438) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956382669815962) (lf 6125012663782550487052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 828759099599880230) (lf 3219847) (lf 3219847))) (node (node (lf 12013887651) (lf 119852807929880) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 8486484175180238897236) (lf 14564270279) (lf 14564270279)) (node (lf 141302345375905) (lf 1044949472155140108) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391789) (lf 972886383511928902) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 1044943977952362558) (lf 548875)) (node (lf 100067236438178) (lf 94568469331996) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291233317385788735498) (lf 1117018059967332438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13134604257418382426180) (lf 936836688792256532) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7527046286980775231620) (lf 3375473) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 116559775957036) (lf 16040468655) (lf 16040468655)) (node (lf 6510223437) (lf 138004279803930) (lf 6510223437) (lf 6510223437)) (node (lf 893029) (lf 936849887629803542) (lf 893029) (lf 893029))) (node (node (lf 84023517546408279781031942) (lf 102261695397895) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576115739) (lf 109963645616186) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882121) (lf 999910175803162698) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781943) (lf 855785095008075808) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858207) (lf 1116978477548142616) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 954873077937373256) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832803997) (lf 7969714092754625363980) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 7010555475006696325162) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1044953873959813188) (lf 1089541)) (node (lf 102816082665643) (lf 109961632350236) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 1117019159479009382) (lf 44535388872717) (lf 44535388872717)) (node (lf 65427854647335) (lf 15570763796) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695883) (lf 3449251) (lf 1695883) (lf 1695883)) (node (lf 11879694480) (lf 8265096202707324796972) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322158224) (lf 1130514568150859812) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449960551) (lf 8191246163922941165590) (lf 7449960551) (lf 7449960551))) (node (node (lf 85231410240267290920763402) (lf 15033171979) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124077) (lf 981886980462428218) (lf 4094124077) (lf 4094124077)) (node (lf 123709622493385) (lf 720652908340871180) (lf 123709622493385) (lf 123709622493385)) (node (lf 1121531562716496056) (lf 1044943975939096608) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 53328528744465) (lf 704536) (lf 53328528744465) (lf 53328528744465)) (node (lf 8412670172896167501956) (lf 8486457149184428113996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123160269373598) (lf 7453250294686092181516) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490073) (lf 7305766433879904206896) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1179780) (lf 3391835) (lf 8781650096957661364312) (lf 1179780)) (node (lf 90673421238059478307651620) (lf 8265060165114212745244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 792710508083281932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805726941351) (lf 1071975465952673812) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1319057) (lf 3441023) (lf 1319057) (lf 1319057)) (node (lf 12349489316) (lf 1035922479409578028) (lf 12349489316) (lf 12349489316)) (node (lf 51133264076869) (lf 1130512369530224682) (lf 51133264076869) (lf 51133264076869)) (node (lf 974899) (lf 7305631313796454940698) (lf 974899) (lf 974899))) (node (node (lf 18143888236565) (lf 1008918473160097803) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 136353133035596) (lf 1597507) (lf 1597507)) (node (lf 12765570287955624935450) (lf 6272568601973985820684) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 7986864191) (lf 855785095276511268) (lf 7986864191) (lf 7986864191))) (node (node (lf 2886000675) (lf 981896874993221656) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 1026932872340865100) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025212113) (lf 7674737324360576057356) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227943) (lf 8781623053369664536624) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42333143932933) (lf 3375461) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062944631225090188) (lf 8412697168098940895260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 1130512368188047382) (lf 7449862223) (lf 7449862223)) (node (lf 136355080077512) (lf 828753600967917590) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 12013756563) (lf 10470121500) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 125356540198966) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 1130512370872401982) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 1044953871141240858) (lf 991349) (lf 991349))) (node (node (lf 121506840682637) (lf 1026940568519524363) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 126458467762266) (lf 15235375299) (lf 15235375299)) (node (lf 6241869901) (lf 7010456379322219577356) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 6778363941) (lf 7114244120) (lf 6778363941) (lf 6778363941)) (node (lf 128107668906181) (lf 8486511196778003169364) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445746397716005126304) (lf 1071984264059142156) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522871) (lf 972891881070067792) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8191291221909447508030) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 774704903586414620) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416439491) (lf 8486511200076538052698) (lf 120410416439491) (lf 120410416439491)) (node (lf 13134604257418382180388) (lf 855774093314916372) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 1130500274231050272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315693613) (lf 7231979443291280621590) (lf 7315693613) (lf 7315693613))) (node (node (lf 12215107735) (lf 13690830855) (lf 12215107735) (lf 12215107735)) (node (lf 11584834534455804051482) (lf 119859250413626) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769429) (lf 999913474338046032) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583256) (lf 127555698163744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14966595743) (lf 981879282806915096) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 981894675970048072) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338139) (lf 7969732107153134878732) (lf 6510338139) (lf 6510338139)) (node (lf 3178773) (lf 7453367404769078444074) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 1044949476047454278) (lf 2483200005)) (node (lf 783720904639398026) (lf 119857237147676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939107644646129676) (lf 138000118751274) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407277777123) (lf 972881979022753812) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 927837191354318986) (lf 3187075) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959840803) (lf 1008900880974135340) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 1130500274633703462) (lf 6107603027) (lf 6107603027)) (node (lf 16040706222) (lf 7969930271034297679894) (lf 16040706222) (lf 16040706222))) (node (node (lf 102815008792731) (lf 15436177510) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 13422477384) (lf 1564735) (lf 1564735)) (node (lf 123159866671304) (lf 792710503452540940) (lf 123159866671304) (lf 123159866671304)) (node (lf 893021) (lf 8191291205416773091360) (lf 893021) (lf 893021))) (node (node (lf 10625756950164884619280) (lf 15435874328) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98530627489893313900199942) (lf 1008918473160179788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 8781415867995595816972) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 1044939578966261808) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1638544) (lf 3162463) (lf 1638544) (lf 1638544)) (node (lf 97318390292645) (lf 9150503880653881835548) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1130525561656688652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076870068535266394278) (lf 6272586621870053474326) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027071633) (lf 85771235328007) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 837769592020877366) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 1130525563669954602) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13651122103079349665842) (lf 7231889373497756303386) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 15944730714125) (lf 1026937269984591883) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 125358553464916) (lf 5570617411) (lf 5570617411)) (node (lf 122610245066955) (lf 7305586270103599759372) (lf 122610245066955) (lf 122610245066955)) (node (lf 210014640652350) (lf 1044939578160955428) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6644129827) (lf 112157300195352) (lf 6644129827) (lf 6644129827)) (node (lf 114912455614661) (lf 981901273039814740) (lf 114912455614661) (lf 114912455614661)) (node (lf 123710025179297) (lf 8781541968785162420236) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408169) (lf 891817192172601406) (lf 3408169) (lf 3408169)))) (node (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8412724189696705167388) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 1130534358420930582) (lf 16040730831) (lf 16040730831)) (node (lf 61030076801099) (lf 8191120063133374562326) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 46731190542357) (lf 11543863340) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 7822338321638029361206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1130525565012131902) (lf 65426780905495) (lf 65426780905495)) (node (lf 991351) (lf 7674593220167616217120) (lf 991351) (lf 991351))) (node (node (lf 120956816408716) (lf 123152416636939) (lf 120956816408716) (lf 120956816408716)) (node (lf 55530505183301) (lf 126458870415456) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321693) (lf 7674539165976971395084) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 127555698212902) (lf 3514795) (lf 3514795))) (node (node (lf 15369281699) (lf 119853881704472) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 1035944469642133588) (lf 14564335817) (lf 14564335817)) (node (lf 6913040483) (lf 747682203089190932) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 127557845844056) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 7305793463174249873470) (lf 155653)) (node (lf 1026915284114751620) (lf 1117015860944044056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 119853881704534) (lf 58829174317131) (lf 58829174317131)) (node (lf 15504023779) (lf 936833390257324052) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479093893) (lf 3457383) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1130500273828397082) (lf 16040714439) (lf 16040714439)) (node (lf 13355938164705535279146) (lf 7453277321781414592534) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10182981046451145187332) (lf 981884783653765174) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16644513974) (lf 1116992771199778870) (lf 16644513974) (lf 16644513974)) (node (lf 53332287348821) (lf 1130517868967493702) (lf 53332287348821) (lf 53332287348821)) (node (lf 974935) (lf 828759099197227040) (lf 974935) (lf 974935))) (node (node (lf 4228128799) (lf 918820090991050776) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 136354743648356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853205) (lf 6272613637970259607564) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 1044939578295173158) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3342667) (lf 1044957172092092478) (lf 1204363)) (node (lf 1400875) (lf 774704904928591900) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1117012562409242714) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1062977070778040484) (lf 909820588183601172) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 81605370723245044590002182) (lf 3473779) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 401455) (lf 7822338316140471222316) (lf 401455) (lf 401455)) (node (lf 114912724066449) (lf 1130517866417356832) (lf 114912724066449) (lf 114912724066449)) (node (lf 130307430383788) (lf 1044939577221431318) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 48930482233365) (lf 14228217940) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911276699) (lf 136351925076026) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 138004280311896) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 8191210140623480274976) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966579351) (lf 954863182198259736) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 9150611991234194735176) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087583) (lf 7969741114352389636108) (lf 6376087583) (lf 6376087583)) (node (lf 3162391) (lf 855785096081817648) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3424599) (lf 8781623067663315697738) (lf 1613957)) (node (lf 26941055131685) (lf 136349911810076) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 76973665845260) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805324288199) (lf 127556636950548) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288604689) (lf 3441021) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 981879283881033772) (lf 1466515) (lf 1466515)) (node (lf 14295916739) (lf 1130514568285077542) (lf 14295916739) (lf 14295916739)) (node (lf 202317522370640) (lf 8781623039076013375510) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 120409073868947) (lf 918844280247222283) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309471) (lf 116561923440716) (lf 105015911309471) (lf 105015911309471)) (node (lf 52233044189259) (lf 909804095509004300) (lf 52233044189259) (lf 52233044189259)) (node (lf 2056429) (lf 1044957170078826528) (lf 2056429) (lf 2056429))) (node (node (lf 123156108132508) (lf 109956934729752) (lf 123156108132508) (lf 123156108132508)) (node (lf 127007486189767) (lf 8412697194487219961932) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332689952801) (lf 7305766414088694906892) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 1044943977012838448) (lf 3490077) (lf 3490077)))) (node (node (node (lf 352267) (lf 3375457) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 954848890023739420) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 138000520839188) (lf 6376005711) (lf 6376005711)) (node (lf 136904835916005) (lf 7010483406417541988374) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3422724115) (lf 5771558923) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 9150422830154240180278) (lf 101717107957911) (lf 101717107957911)) (node (lf 120960776315090) (lf 936845487368699952) (lf 120960776315090) (lf 120960776315090)) (node (lf 2056419) (lf 7010555466210603302938) (lf 2056419) (lf 2056419))) (node (node (lf 33537050976269) (lf 119852807929867) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624713411) (lf 15033172054) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956933029675162) (lf 1044917586317459468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 7969930278730879074340) (lf 3162371) (lf 3162371))) (node (node (lf 11476983971) (lf 1026937269984591896) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 1117009263874195540) (lf 128107132035271) (lf 128107132035271)) (node (lf 141302345441489) (lf 8781559983183671934988) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309867) (lf 127556101013566) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 7674737351848366751806) (lf 286727)) (node (lf 88859811120685952352403462) (lf 126450951569432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 123152416637014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007331) (lf 855771894291628052) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 3457387) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 6510223439) (lf 936833392740794394) (lf 6510223439) (lf 6510223439)) (node (lf 7315742821) (lf 1044931880639922198) (lf 7315742821) (lf 7315742821))) (node (node (lf 84023517438318590189256710) (lf 918836587893719098) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638710399003) (lf 9150593966940080570422) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348809) (lf 1130534361642156102) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986667575) (lf 7969786161343779700768) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596059) (lf 1008892084880637976) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 7822338331533634011208) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101305037) (lf 7231844329804901122060) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 1044949473899970598) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3490125) (lf 8191291225207982391364) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 7527109337371195686940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 9150621011627589025888) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892455) (lf 972874282441244692) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 3375481) (lf 1695889) (lf 1695889)) (node (lf 11879694508) (lf 918828889097732140) (lf 11879694508) (lf 11879694508)) (node (lf 8265082710607389065360) (lf 1130496975964553252) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 909415) (lf 8191237156723686408214) (lf 909415) (lf 909415))) (node (node (lf 1269787) (lf 14630469639) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1116994970223034426) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 103971162662587912732344344) (lf 138004683096174) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153058410315186392) (lf 8191237162221244547104) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 53328528793625) (lf 13422362648) (lf 53328528793625) (lf 53328528793625)) (node (lf 8412634141899923931268) (lf 8043735291414593568844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025195679) (lf 7010528436916257636364) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 127555698294832) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3277145) (lf 1044957173300052048) (lf 188423)) (node (lf 24741897609229) (lf 7822338307344378200092) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1130493675819008012) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407143526567) (lf 127557308121108) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 9150593961442522431532) (lf 12550824099) (lf 12550824099)) (node (lf 981901281160872082) (lf 1130500274902138922) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 958563) (lf 828750302701420570) (lf 958563) (lf 958563))) (node (node (lf 8043618171440365453450) (lf 1026930672914726923) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015844126878) (lf 125358016593996) (lf 105015844126878) (lf 105015844126878)) (node (lf 50033349713947) (lf 127552744226828) (lf 50033349713947) (lf 50033349713947)) (node (lf 1941725) (lf 7969759141945038684196) (lf 1941725) (lf 1941725))) (node (node (lf 1335331) (lf 1117002666804314136) (lf 1335331) (lf 1335331)) (node (lf 126457663258823) (lf 8486511192379956658252) (lf 126457663258823) (lf 126457663258823)) (node (lf 12986944728738600452128) (lf 1044939576550342668) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277089) (lf 1044949474571059248) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1400971) (lf 3490145) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 1026906483659030556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1130496975025029142) (lf 7449731147) (lf 7449731147)) (node (lf 136355080093924) (lf 1044923084546768918) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10403111059) (lf 123151744958475) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 12214517814) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 1130534360165761072) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 8191246166121964421146) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 9329000534) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 16643981398) (lf 14161600707) (lf 14161600707)) (node (lf 1810525) (lf 6272586616372495335436) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 855785095410728998) (lf 3227907) (lf 3227907))) (node (node (lf 15235113123) (lf 123151745466392) (lf 15235113123) (lf 15235113123)) (node (lf 15638012103) (lf 981901274113589332) (lf 15638012103) (lf 15638012103)) (node (lf 9445746397716005191888) (lf 1044953870201716748) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 999907981276201030) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 7674755366246876266558) (lf 286739)) (node (lf 126455515504802) (lf 7379472334386467536924) (lf 126455515504802) (lf 126455515504802)) (node (lf 113813212455107) (lf 1117019159478976598) (lf 113813212455107) (lf 113813212455107)) (node (lf 13134604257418382426148) (lf 972865486348091412) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 139275) (lf 3408241) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 11543429164) (lf 11745452199) (lf 11745452199)) (node (lf 5436448785) (lf 1130534358689366042) (lf 5436448785) (lf 5436448785)) (node (lf 893005) (lf 972878684648833046) (lf 893005) (lf 893005))) (node (node (lf 100066162565266) (lf 102263910383674) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638576050203) (lf 112162668904506) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106505241) (lf 1130525565817438282) (lf 48934106505241) (lf 48934106505241)) (node (lf 2039929) (lf 891813892027105312) (lf 2039929) (lf 2039929))) (node (node (lf 10805829787) (lf 11543085080) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 8265096218100487585864) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 1044923083875680268) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 7969786166841337839658) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 7674755370644922777670) (lf 1409392645)) (node (lf 102815948431523) (lf 112160655638556) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551661581) (lf 137998105485324) (lf 59928551661581) (lf 59928551661581)) (node (lf 13208400242012121219142) (lf 882809985133166612) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433759) (lf 3473785) (lf 1433759) (lf 1433759)) (node (lf 11879678096) (lf 8412670155297269645356) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229187940496) (lf 1130517866685792292) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449960527) (lf 1044943975268007958) (lf 7449960527) (lf 7449960527))) (node (node (lf 85232590831888008332066826) (lf 15301640199) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 1035930175990972474) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930389) (lf 738667307118788620) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058409375531192) (lf 7674755349754201849888) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10625473221738958618640) (lf 14630469656) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 954875278302806092) (lf 1630279) (lf 1630279)) (node (lf 1008928926708908190) (lf 7674611223571009454092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522841) (lf 7453340386469849055280) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13422952580) (lf 3440987) (lf 1071984269159415896) (lf 13422952580)) (node (lf 90673421184014633310388236) (lf 8412634117704157593628) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 1130500272888872972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407143297191) (lf 127558247759892) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1450129) (lf 3473791) (lf 1450129) (lf 1450129)) (node (lf 1507506) (lf 1116987273641803820) (lf 1507506) (lf 1507506)) (node (lf 48933972254741) (lf 1130514568553513002) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 7674566195271317061658) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 1117004867103031372) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 14227783764) (lf 4765294659) (lf 4765294659)) (node (lf 12765561280206010400794) (lf 6493929530858903093260) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7986733119) (lf 127555698196516) (lf 7986733119) (lf 7986733119))) (node (node (lf 3422871587) (lf 1008918473160097816) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 9150611993433217990732) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025212065) (lf 7969885229540465754124) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260711) (lf 1044957171152568368) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217805837) (lf 3391845) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 8486484144393913319452) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 1130514567211335702) (lf 14027448523) (lf 14027448523)) (node (lf 61030211084363) (lf 7010510428015306260502) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 14161240211) (lf 837764092583575559) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 126456051843126) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470535) (lf 1130514569895690302) (lf 52232641470535) (lf 52232641470535)) (node (lf 958565) (lf 8781623041275036631066) (lf 958565) (lf 958565))) (node (node (lf 87971467575436) (lf 119853881704459) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 14630600794) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 7231817308207136849932) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923200854310916) (lf 136347495612440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270277) (lf 1008922871877861460) (lf 14564270277) (lf 14564270277)) (node (lf 9445746397715736690848) (lf 855766396733407252) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3359035) (lf 999913478834339920) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1044949475510583358) (lf 1138821)) (node (lf 3288653861) (lf 8043555121041219354652) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 1008926170412744794) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108474425509) (lf 972867685371379732) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 253963) (lf 3506545) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 126455380754476) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 1130507970812559392) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315497005) (lf 7305766419586253045782) (lf 7315497005) (lf 7315497005))) (node (node (lf 100066162565266) (lf 13690830859) (lf 100066162565266) (lf 100066162565266)) (node (lf 11584834534455803985946) (lf 123157785346106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287332377) (lf 1130525566220091472) (lf 53332287332377) (lf 53332287332377)) (node (lf 206716307144792) (lf 1071957877122252832) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10671579287) (lf 1008900880973791256) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 1008916274136924232) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338135) (lf 828753600296828940) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 1044943976610185258) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 1044953874094030918) (lf 4630683653)) (node (lf 837765199746654346) (lf 123155772080156) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344827939109294114897932) (lf 138000521404464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608643239) (lf 127556100014100) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 94565114232876) (lf 3959840787) (lf 3959840787)) (node (lf 6107619411) (lf 101166210785318) (lf 6107619411) (lf 6107619411)) (node (lf 131407076245678) (lf 8191291199919214952470) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407194837147) (lf 868363) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341815) (lf 119860189937736) (lf 4228341815) (lf 4228341815)) (node (lf 136354476007636) (lf 101164465160204) (lf 136354476007636) (lf 136354476007636)) (node (lf 892989) (lf 1044949473497317408) (lf 892989) (lf 892989))) (node (node (lf 123705863954589) (lf 868376) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 1026932871938097228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690051161) (lf 7010555458514021908492) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277083) (lf 8781505959779352690736) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13422952580) (lf 3211615) (lf 13422952580) (lf 13422952580)) (node (lf 97318390292621) (lf 954848888681562140) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 1130534357749841932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8781695141208057757862) (lf 7010456384819777716246) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027202705) (lf 100059182202891) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 8043618185729653817398) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400518164) (lf 1130534359763107882) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056439) (lf 7305676349792728727578) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 1035944469373550599) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 126458065109076) (lf 6644359235) (lf 6644359235)) (node (lf 122610245066907) (lf 7453160222693544607756) (lf 122610245066907) (lf 122610245066907)) (node (lf 210014640521278) (lf 8781505953182282924068) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11208532131) (lf 1117004865827602456) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 1008922871206690900) (lf 119310502125765) (lf 119310502125765)) (node (lf 141302345490641) (lf 7674755338759085572108) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424553) (lf 909831590682116158) (lf 3424553) (lf 3424553)))) (node (node (node (lf 81000834017453136398098442) (lf 3539301) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 8486511165991677591580) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1130491477735243802) (lf 13893198023) (lf 13893198023)) (node (lf 61030076604459) (lf 828759098526138390) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46730922074117) (lf 837769595577647158) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076626847213796245654) (lf 8265060179407863906358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 138004280098878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 8191102054232423186464) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017759884) (lf 125353654567012) (lf 120957017759884) (lf 120957017759884)) (node (lf 55531042054213) (lf 15033253984) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820749) (lf 7969687071156861091852) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 1071957877524906022) (lf 3547567) (lf 3547567))) (node (node (lf 11611185285) (lf 1117012562409111576) (lf 11611185285) (lf 11611185285)) (node (lf 15638077641) (lf 1117009263874359380) (lf 15638077641) (lf 15638077641)) (node (lf 7181475939) (lf 101165404733460) (lf 7181475939) (lf 7181475939)) (node (lf 3309885) (lf 1071975470918910040) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 7674728344649111994430) (lf 286725)) (node (lf 1368103) (lf 1035953265466703896) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1117012562409111638) (lf 58829979623499) (lf 58829979623499)) (node (lf 15369789635) (lf 972862187813158932) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 3359083) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 9150404810258172526636) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1130507970409906202) (lf 16040845519) (lf 16040845519)) (node (lf 13355929156955920744490) (lf 7674638250666331865110) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1237015) (lf 100064887128118) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8486484158687564480566) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 999907976779907142) (lf 48934106603593) (lf 48934106603593)) (node (lf 974903) (lf 7231916398394055458848) (lf 974903) (lf 974903))) (node (node (lf 6375612447) (lf 954848888546885656) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115943860034904068) (lf 15435907174) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832853197) (lf 6493974566855176880140) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 8781505954281794551846) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3375437) (lf 1071984267414585406) (lf 1335435)) (node (lf 58827026571307) (lf 100066027552796) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 8486529217773582450784) (lf 1679437) (lf 1679437)) (node (lf 1044961022799544484) (lf 855780690384781332) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1187979) (lf 3506547) (lf 1187979) (lf 1187979)) (node (lf 401453) (lf 8043699245025388494892) (lf 401453) (lf 401453)) (node (lf 123709085556881) (lf 999887086058979360) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 8781505945485701529622) (lf 1957999) (lf 1957999))) (node (node (lf 1261056275853262868) (lf 704519) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911211163) (lf 8043699252721969889338) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287234073) (lf 127558247948382) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303956185273) (lf 1044939577892519968) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966841503) (lf 1026920777309929496) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1035937872572366920) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376054863) (lf 8191102043237306908684) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 936849889374634032) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 8191327260602071187536) (lf 11074117765)) (node (lf 33538393350187) (lf 7822320292945868685340) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793849485) (lf 137998104690700) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805324288167) (lf 936859778536783892) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436088337) (lf 3473789) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 9150566939844758159404) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 1130517866820010022) (lf 14295916691) (lf 14295916691)) (node (lf 202317522370608) (lf 1044957169407737878) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 6862900449933387776138) (lf 954873077803057159) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 13690912844) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 51133398212635) (lf 936825693675880460) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056413) (lf 1071984265401319456) (lf 2056413) (lf 2056413))) (node (node (lf 1008894837821505680) (lf 981894675969933336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113263121064130) (lf 981896876067078220) (lf 113263121064130) (lf 113263121064130)) (node (lf 53332287299617) (lf 7453340366678639755276) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 8781560002974881234992) (lf 3178785) (lf 3178785)))) (node (node (node (lf 614411) (lf 3408225) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 138004682096660) (lf 7449747535) (lf 7449747535)) (node (lf 128108608659657) (lf 7305631311597431685142) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812127763) (lf 9328836632) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 109963377180726) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761551708356) (lf 1130517867491098672) (lf 118761551708356) (lf 118761551708356)) (node (lf 2056403) (lf 855785094605422618) (lf 2056403) (lf 2056403))) (node (node (lf 51129237020685) (lf 123151745466379) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161584323) (lf 15301640278) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956933029609626) (lf 8781325796003048243212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 1044949473765752868) (lf 3187075) (lf 3187075))) (node (node (lf 12013854883) (lf 116555346771992) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 8265123246295321624660) (lf 14027399367) (lf 14027399367)) (node (lf 123709622460577) (lf 7969930265536739541004) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326251) (lf 1071961177267748926) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 7969885257028256448574) (lf 155659)) (node (lf 127005875298467) (lf 136347495776280) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1117015860944044118) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1035953273856082082) (lf 882793492458504212) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7527046280383705464964) (lf 3506539) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 837764095804915756) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1130517866014703642) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742797) (lf 855785094336987158) (lf 7315742797) (lf 7315742797))) (node (node (lf 84023517546404981246148614) (lf 981886982677020730) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064422427) (lf 9150611981338590085174) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769431) (lf 936859781019861066) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 8191147090228696973344) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112407) (lf 1026906483658555416) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 918844280918343752) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101304989) (lf 7305631306099873546252) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 1044957170481479718) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3178833) (lf 1044949475913236548) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 8043618171436002656284) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 1117015860944126048) (lf 42336231399437) (lf 42336231399437)) (node (lf 56631493189671) (lf 127555160375316) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302667) (lf 3408249) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 954857684774584364) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 1130500274499485732) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 909391) (lf 7674737329858134196246) (lf 909391) (lf 909391))) (node (node (lf 50031738724379) (lf 14630469643) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 8265123232001670463546) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 103972048137830297584074776) (lf 675616911396077580) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153058410315186360) (lf 1044942876427452448) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53328528777241) (lf 13690830872) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670170696942895236) (lf 8265096220299510841420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123160269373646) (lf 7231889365801174908940) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326231) (lf 1071957878195994672) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3342681) (lf 1071984268622544976) (lf 319495)) (node (lf 33538393350181) (lf 918820091662532636) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 1130494775330652172) (lf 130306155323533) (lf 130306155323533)) (node (lf 127008828350631) (lf 999917870841004052) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456909) (lf 3383707) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1026915280154820652) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 1130507971483648042) (lf 48933972369477) (lf 48933972369477)) (node (lf 974947) (lf 7010483408616565243930) (lf 974947) (lf 974947))) (node (node (lf 8043618172539877081226) (lf 112155958018059) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015575691422) (lf 126457528238156) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625001034) (lf 1071933684510261260) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 140754267504860) (lf 7010555471708161441828) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 2617548835) (lf 954875276826345496) (lf 2617548835) (lf 2617548835)) (node (lf 126457663250626) (lf 1008918473831350348) (lf 126457663250626) (lf 126457663250626)) (node (lf 12986944727638820388896) (lf 7453367388276404027404) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227941) (lf 8191327243009885143088) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1663115) (lf 3514795) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 85769021210652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 1130500273559961622) (lf 6375989319) (lf 6375989319)) (node (lf 128108541542600) (lf 7010501420816051503126) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013723795) (lf 9329000472) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 119858981978166) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 138001461477438) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 7674755346455666966554) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682651) (lf 1008926169741606923) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235342531) (lf 123159932829786) (lf 15235342531) (lf 15235342531)) (node (lf 6510321755) (lf 6493947545257412608012) (lf 6510321755) (lf 6510321755)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619))) (node (node (lf 8338730055520019054755) (lf 125351037157400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035269) (lf 9150566961834990714964) (lf 128107132035269) (lf 128107132035269)) (node (lf 8302034753247350751392) (lf 8781623033578455236620) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522861) (lf 127556637884486) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7969903271426765963326) (lf 548883)) (node (lf 126456052375714) (lf 7527046286976412385308) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410416455883) (lf 136347495776342) (lf 120410416455883) (lf 120410416455883)) (node (lf 13134604253569890156580) (lf 999887084514967572) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 253969) (lf 3441009) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 119858310889516) (lf 12819226795) (lf 12819226795)) (node (lf 6510223433) (lf 1130494776672829472) (lf 6510223433) (lf 6510223433)) (node (lf 892973) (lf 999900282413105174) (lf 892973) (lf 892973))) (node (node (lf 10604437650) (lf 1116994970222804999) (lf 10604437650) (lf 10604437650)) (node (lf 32439015923739) (lf 116560715481146) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882073) (lf 1130534361910591562) (lf 66526426882073) (lf 66526426882073)) (node (lf 1693419988264583256) (lf 936849888300892192) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805829783) (lf 918828887084204056) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 954873079279550536) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 7010501415318493364236) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 127555698245674) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 8781560015069509140550) (lf 2483134469)) (node (lf 102816082649251) (lf 116558702215196) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939109294114947140) (lf 137999045009434) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13208400242012121219110) (lf 891817184522125332) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695903) (lf 3506553) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 954857686116761644) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130534359360454692) (lf 1728595) (lf 1728595)) (node (lf 16040902862) (lf 7674755344256643710998) (lf 16040902862) (lf 16040902862))) (node (node (lf 85232590957989897477251082) (lf 15301640203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094009373) (lf 112163608428616) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026697) (lf 747674506507747340) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056411) (lf 1044946174962384928) (lf 2056411) (lf 2056411))) (node (node (lf 87046200935750735069642768) (lf 15033171992) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687899719) (lf 9150539935839179931724) (lf 56630687899719) (lf 56630687899719)) (node (lf 123160269275294) (lf 7969759128750899150860) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162395) (lf 7969849220534656024624) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13422952580) (lf 3473755) (lf 1071984269562069086) (lf 13422952580)) (node (lf 90673421238059478307651596) (lf 8486421093999130017820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 1130507969470382092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805189808295) (lf 130857453862932) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1712273) (lf 3506559) (lf 1712273) (lf 1712273)) (node (lf 1458340) (lf 102266795671606) (lf 1458340) (lf 1458340)) (node (lf 102762974726248130400632900) (lf 1130517867088445482) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 7969714100451206758426) (lf 811059) (lf 811059))) (node (node (lf 33537319477275) (lf 981901273039798279) (lf 33537319477275) (lf 33537319477275)) (node (lf 5033730115) (lf 119860995244116) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287405265141786) (lf 7010438364923710062604) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7449862207) (lf 7231979450987862016036) (lf 7449862207) (lf 7449862207))) (node (node (lf 6644097059) (lf 1026932871938015256) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852103) (lf 1035940071595622476) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025179345) (lf 8191246158425383026700) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 8781650074967428808752) (lf 3309863) (lf 3309863)))) (node (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 981870487788011548) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 936831193717538838) (lf 14027448519) (lf 14027448519)) (node (lf 61030211084331) (lf 7969741119849947774998) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 945853788618670227) (lf 11543085063) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 135802505322647) (lf 12214681654) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907527) (lf 936853183950094398) (lf 65427317907527) (lf 65427317907527)) (node (lf 958549) (lf 7969732118148251156512) (lf 958549) (lf 958549))) (node (node (lf 120957017759898) (lf 119856096428122) (lf 120957017759898) (lf 120957017759898)) (node (lf 55531042021443) (lf 136354072559706) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510321749) (lf 7305604284502109274124) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 972878685722574886) (lf 3449251) (lf 3449251))) (node (node (lf 11611185315) (lf 1008926169741606936) (lf 11611185315) (lf 11611185315)) (node (lf 15638012101) (lf 9150593983432754987092) (lf 15638012101) (lf 15638012101)) (node (lf 9445746396616225063072) (lf 936831191234035732) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391803) (lf 127557308973136) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 8191327250706466537534) (lf 1204357)) (node (lf 19864535076) (lf 8264916049926136627228) (lf 19864535076) (lf 19864535076)) (node (lf 927853687049044106) (lf 9150593986731289870426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 125909316706469) (lf 101166210138132) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385035) (lf 3359091) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 11543593004) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 1130512368859136032) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906676941) (lf 7674701301061115166742) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143619768341) (lf 13691347020) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584825526706189451290) (lf 125356808634426) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426865737) (lf 1071971068376105040) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956300009) (lf 7231979448788838760480) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12819095707) (lf 1026915279751708696) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 1026930672914841672) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510338127) (lf 7010510422517748121612) (lf 6510338127) (lf 6510338127)) (node (lf 3227925) (lf 7969903260431649685546) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 8781623065464292442182) (lf 4630814725)) (node (lf 837764100167843978) (lf 125354795368476) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 138001460928574) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726957799) (lf 1071961172301299732) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 2214731789) (lf 3375485) (lf 2214731789) (lf 2214731789)) (node (lf 1499315) (lf 1116987273641639980) (lf 1499315) (lf 1499315)) (node (lf 5839151171) (lf 138001058676774) (lf 5839151171) (lf 5839151171)) (node (lf 131407076245678) (lf 1044949472826228758) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 102814874558611) (lf 1138794) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 125357748158536) (lf 4228341791) (lf 4228341791)) (node (lf 136354006204616) (lf 855760899175251980) (lf 136354006204616) (lf 136354006204616)) (node (lf 761917) (lf 8191327234213792120864) (lf 761917) (lf 761917))) (node (node (lf 123705863938193) (lf 16643981336) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 112157300277324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690051153) (lf 7453277316283856453644) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293467) (lf 7674737344151785357360) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138699) (lf 3244383) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 8043735265026314502172) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 137999044263956) (lf 1695823) (lf 1695823)) (node (lf 9076843046387410583718) (lf 7674539171474529533974) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 109960491499544) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 8264979114614571089974) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237843) (lf 1130507971886301232) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023651) (lf 7453250302382673575962) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477269) (lf 116555346771975) (lf 33537319477269) (lf 33537319477269)) (node (lf 5570650179) (lf 14227947604) (lf 5570650179) (lf 5570650179)) (node (lf 122610245001371) (lf 7674521151578461880332) (lf 122610245001371) (lf 122610245001371)) (node (lf 210014103650366) (lf 7969876235535350530084) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 11476967587) (lf 116554004594712) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 1026937269984608340) (lf 128106595147973) (lf 128106595147973)) (node (lf 123710025113761) (lf 7969903243938975268876) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457321) (lf 936853188446388286) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 1008892085552283676) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1130493676758532122) (lf 14966972619) (lf 14966972619)) (node (lf 58830516477995) (lf 7010555464011580047382) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10182728842672787832836) (lf 12214255627) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 8265096208204882935862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1130534361105285182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 1044926383752790048) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 774704900767711256) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 136354475212896) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820701) (lf 8191048000041778364428) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 7231979452087373643814) (lf 3383707) (lf 3383707))) (node (node (lf 15369347237) (lf 1026943867054456856) (lf 15369347237) (lf 15369347237)) (node (lf 15638143177) (lf 1008926169741606998) (lf 15638143177) (lf 15638143177)) (node (lf 6778806339) (lf 855768595756695572) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 127558248497246) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 7969876249829001691198) (lf 548869)) (node (lf 6912532515) (lf 125351439925272) (lf 6912532515) (lf 6912532515)) (node (lf 58829979639883) (lf 1026943867054456918) (lf 58829979639883) (lf 58829979639883)) (node (lf 15369789603) (lf 747685501624123412) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 3391851) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 102266124582956) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 1130512368456482842) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 7969786155846221561878) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 12482723851) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638710399027) (lf 8412724203990356328502) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526426882133) (lf 1130525565549002822) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 7305703374689027883040) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595991) (lf 85767678558232) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 136354877866086) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832853149) (lf 828750301761896460) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 7969930279830390702118) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3391821) (lf 7674737355146901635140) (lf 1597579)) (node (lf 58827831877675) (lf 8264961085922410414108) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 1026943867457142880) (lf 44535388921925) (lf 44535388921925)) (node (lf 1062975421309026468) (lf 891809487940616212) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1302673) (lf 3539315) (lf 1302673) (lf 1302673)) (node (lf 401425) (lf 8265060173910305767468) (lf 401425) (lf 401425)) (node (lf 123709085524113) (lf 1130525562998865952) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449960551) (lf 7453367393773962166294) (lf 7449960551) (lf 7449960551))) (node (node (lf 1261056276323049494) (lf 704523) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 102816351084699) (lf 8043735281518988918842) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769369) (lf 1071978764957499486) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956054201) (lf 7674728328156437577760) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1318945) (lf 12482723864) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 1117002666804592712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 105784551419033653416149022) (lf 1044926382410612748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 972878686393663536) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 1044953874765119568) (lf 13221601413)) (node (lf 26941055131661) (lf 900805693153017884) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 1130488178260787212) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608413863) (lf 972891874627551252) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3506557) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8486511174787770613804) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1130525563401519142) (lf 14698569923) (lf 14698569923)) (node (lf 1657385143260282928) (lf 1071984264730230806) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 8043492070650799079562) (lf 954873077803057163) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844192430) (lf 119860458373196) (lf 105015844192430) (lf 105015844192430)) (node (lf 52232909905995) (lf 972854491231715340) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105581) (lf 828753601907441700) (lf 2105581) (lf 2105581))) (node (node (lf 123156108132496) (lf 1008916274136809496) (lf 123156108132496) (lf 123156108132496)) (node (lf 1035941177416278210) (lf 9150566957436944203852) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 12986944728738600517712) (lf 7674701295563557027852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211553) (lf 7969930285327948841008) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155211) (lf 3440993) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 981870486714236956) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1130488178931875862) (lf 5302214727) (lf 5302214727)) (node (lf 136904835915977) (lf 7674566193072293806102) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422740499) (lf 119852807421959) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091735) (lf 112162400469046) (lf 105015777091735) (lf 105015777091735)) (node (lf 120960574963908) (lf 1130522265537675312) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056371) (lf 1044939577489866778) (lf 2056371) (lf 2056371))) (node (node (lf 85837127537679366701088780) (lf 125351037157387) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15235326147) (lf 15435874390) (lf 15235326147) (lf 15235326147)) (node (lf 9224362949183415074970) (lf 6051225687487578062860) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 15235080355) (lf 1117009263874179096) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906183) (lf 8412697198885266473044) (lf 128107668906183) (lf 128107668906183)) (node (lf 141302345441441) (lf 8191291194421656813580) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375405) (lf 127556503666756) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 8191246185913173721150) (lf 286731)) (node (lf 127005875364007) (lf 6862963500321660567580) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 125351439925334) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1876069) (lf 891800691847462932) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980976582794) (lf 3285391) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 112161729380396) (lf 12819243183) (lf 12819243183)) (node (lf 5436448841) (lf 1130525562596212762) (lf 5436448841) (lf 5436448841)) (node (lf 7315742765) (lf 891813891356016662) (lf 7315742765) (lf 7315742765))) (node (node (lf 84023517546408279848181766) (lf 1008908577555300359) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576115755) (lf 1035927976967716918) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287348761) (lf 1130517869235929162) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130743) (lf 1044931881311010848) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596055) (lf 85769020735512) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 8265060189303468556360) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832804045) (lf 7674566187574735667212) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 828759099868315690) (lf 3244303) (lf 3244303)))) (node (node (node (lf 873787397950750852) (lf 3211601) (lf 8191327254005001420868) (lf 873787397950750852)) (node (lf 90068884532267569981440010) (lf 837755299711893532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162629) (lf 1117018059967381604) (lf 59928820162629) (lf 59928820162629)) (node (lf 61029808136231) (lf 104465953177620) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 3424633) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 8043735273822407524396) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322190992) (lf 1130507971080994852) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 909359) (lf 7969885235038023893014) (lf 909359) (lf 909359))) (node (node (lf 50031738740763) (lf 14630871130) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 8486484160886587736122) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 103972048137830297449857048) (lf 693631310173995020) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1153058410315055288) (lf 7674737335355692335136) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 53328528777233) (lf 14227767320) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172895966150788) (lf 8412670172889455689804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1008928926708908190) (lf 7305676342096147333132) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424537) (lf 7231979457584931782704) (lf 3424537) (lf 3424537)))) (node (node (node (lf 581639) (lf 3359067) (lf 1044957173836922968) (lf 581639)) (node (lf 26941055082509) (lf 8043699236229295472668) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1130496974353940492) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805726941383) (lf 127557845057556) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940557) (lf 3408255) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 9150611975841031946284) (lf 12416606373) (lf 12416606373)) (node (lf 46734814781461) (lf 1130511270018580522) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 7231844337501482516506) (lf 974931) (lf 974931))) (node (node (lf 1286173) (lf 981896878281670732) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 13691076684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765570287955625000986) (lf 6124994649384040972300) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 7986864223) (lf 7969786163542802956324) (lf 7986864223) (lf 7986864223))) (node (node (lf 2885984291) (lf 112155958018072) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 123710025212121) (lf 7453376395475658784780) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211559) (lf 1044953872617635888) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 8265123215508996046876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 1130507970141470742) (lf 7449731143) (lf 7449731143)) (node (lf 136355080093896) (lf 6494001593950499291158) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14161207443) (lf 10469212171) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 114361558278224) (lf 52232775720983) (lf 52232775720983)) (node (lf 1126035161941164210) (lf 8191291202118238208026) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 121506572230797) (lf 1026940568519524359) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 125358956118106) (lf 14161633475) (lf 14161633475)) (node (lf 6241869909) (lf 828747003226963980) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 891813892429758502) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 126450683002904) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 8412724220483030745172) (lf 14027399365) (lf 14027399365)) (node (lf 9445746397716005191840) (lf 8781650055176219508748) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424567) (lf 127556906319946) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 7969930293024530235454) (lf 548899)) (node (lf 126456052433063) (lf 7822194192156302082076) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410282221763) (lf 8412724223781565628506) (lf 120410282221763) (lf 120410282221763)) (node (lf 107598678076771388835266596) (lf 127554086502420) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 385041) (lf 3457393) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 123156845821996) (lf 16040452267) (lf 16040452267)) (node (lf 6510223377) (lf 1130496975696117792) (lf 6510223377) (lf 6510223377)) (node (lf 7315693645) (lf 127555698081814) (lf 7315693645) (lf 7315693645))) (node (node (lf 12215050386) (lf 13422362635) (lf 12215050386) (lf 12215050386)) (node (lf 11584834534455804051498) (lf 12482953274) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287332425) (lf 1130522267685158992) (lf 53332287332425) (lf 53332287332425)) (node (lf 206716307161204) (lf 999900283084193824) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12819112095) (lf 94563771711512) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342661) (lf 9150539933640156676168) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690034775) (lf 7453223273088327909388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424531) (lf 7969849217236121141290) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 7969930297422576746566) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 10469687324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947084) (lf 137999716098084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13208400242012120989734) (lf 936853181466918932) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1695919) (lf 3539321) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 981879282807259180) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1130496976098770982) (lf 5839167571) (lf 5839167571)) (node (lf 16040902830) (lf 1044946174291296278) (lf 16040902830) (lf 16040902830))) (node (node (lf 85232590957989897410068490) (lf 15435874315) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1423171021246398492) (lf 116561655005256) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 136904298930377) (lf 765688905285664780) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056379) (lf 7969930276531855818784) (lf 2056379) (lf 2056379))) (node (node (lf 10625756950164884652048) (lf 15301640216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 981896874993303628) (lf 56630687883331) (lf 56630687883331)) (node (lf 122610177917086) (lf 8191120057635816423436) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195163) (lf 8191210149419573297200) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1638532) (lf 3490139) (lf 1638532) (lf 1638532)) (node (lf 90673421238059478307602444) (lf 918820093004709916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 1130514566540247052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870068535266394310) (lf 5903651740395191353366) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879587985) (lf 3539327) (lf 11879587985) (lf 11879587985)) (node (lf 1507492) (lf 7527109351664846848054) (lf 1507492) (lf 1507492)) (node (lf 102762974726248130400632852) (lf 1130522265135022122) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 51129505521691) (lf 1026937269984591879) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033746499) (lf 123159530176596) (lf 5033746499) (lf 5033746499)) (node (lf 122610379350171) (lf 7231799293808627335180) (lf 122610379350171) (lf 122610379350171)) (node (lf 210014640652382) (lf 7969849213937586257956) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3422904355) (lf 1035940071326973976) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852101) (lf 1117004865827848268) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345490649) (lf 1044943974596919308) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375401) (lf 1071984266475061296) (lf 3375401) (lf 3375401)))) (node (node (node (lf 81000833945388945089052676) (lf 3457381) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 9150566931048665137180) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 1130525562327777302) (lf 14966989007) (lf 14966989007)) (node (lf 59930564976683) (lf 1044926383081701398) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 46730922074131) (lf 11543085067) (lf 46730922074131) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 1130517868430622782) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 828753601639006240) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084556) (lf 1117012563684425818) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 125359358771296) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 7453178237092054122508) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 999900283486847014) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565667) (lf 1026940568519524376) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668971721) (lf 1026937270387376212) (lf 128107668971721) (lf 128107668971721)) (node (lf 1859683) (lf 999881586956746772) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 999917876880851032) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1044953873557159998) (lf 1335429)) (node (lf 19864616998) (lf 8412490002516081475612) (lf 19864616998) (lf 19864616998)) (node (lf 981897982156300426) (lf 1035947768177016922) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108474179749) (lf 855775192826560532) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385031) (lf 3391859) (lf 385031) (lf 385031)) (node (lf 8781505959783715651750) (lf 136350985551916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 1130514567882424352) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676909) (lf 7969849206241004863510) (lf 15906676909) (lf 15906676909))) (node (node (lf 48929945346069) (lf 14227767303) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834533905444192282) (lf 126456320278586) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 48933972287513) (lf 1130534362313244752) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303956299961) (lf 7674701306558673305632) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14966579355) (lf 1116987273641295896) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 109958277021768) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338079) (lf 7231871351402665394188) (lf 6510338079) (lf 6510338079)) (node (lf 3277077) (lf 1044949474168406058) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3359063) (lf 1071984267951456326) (lf 1155205)) (node (lf 837765199679471754) (lf 126454307012636) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082829) (lf 138002266234954) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407277777095) (lf 936857579513495572) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 8265123224305089069100) (lf 1532083) (lf 1532083)) (node (lf 5839151123) (lf 1130507971215212582) (lf 5839151123) (lf 5839151123)) (node (lf 7449976913) (lf 8191327228716233981974) (lf 7449976913) (lf 7449976913))) (node (node (lf 120407060603027) (lf 16643981323) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 13422641224) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136354476007624) (lf 882782497342128140) (lf 136354476007624) (lf 136354476007624)) (node (lf 1711431637323710524) (lf 1044953871543894048) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 88521290514576) (lf 918844280247222296) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 1117004865827684428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690018385) (lf 7969786150348663422988) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326235) (lf 7969885249331675054128) (lf 3326235) (lf 3326235)))) (node (node (node (lf 106507) (lf 3277151) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8412670146501176623132) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 137999446966292) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266164902) (lf 8191048005539336503318) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 112155286503435) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 8486340043499488362550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307530437) (lf 1130511270421233712) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023635) (lf 7969759136447480545306) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521685) (lf 116555346771979) (lf 51129505521685) (lf 51129505521685)) (node (lf 6644392003) (lf 136353669906516) (lf 6644392003) (lf 6644392003)) (node (lf 120410684874907) (lf 7969669056758351577100) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 7969885242734605287460) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013838499) (lf 981901273039798296) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1035944469373567060) (lf 13490512069) (lf 13490512069)) (node (lf 141302345490593) (lf 8191264172823892541452) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195179) (lf 972881985465417790) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112710479126669) (lf 3408231) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 1026906484061798428) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1130494776270176282) (lf 16040714443) (lf 16040714443)) (node (lf 13355938164705535475786) (lf 7231916392896497319958) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 83418980732527781374738436) (lf 12214951990) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 981884780365398070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 1130514570432561222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 7453250305681208459296) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846491) (lf 10469212184) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 126459138850916) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241755165) (lf 8781343810401557757964) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 7969849215037097885734) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565637) (lf 1035951066443415576) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262142083443769540) (lf 1026940568519524438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778806307) (lf 882790193923571732) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 1071978769453793374) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p32224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fc0a980a300ee46063c588b90efd45fe033803f011145f639b86a9166545ee02991798e8a45de01f8178a27711cc89d47739036028c3b98794a2eb1e3c051517386a645c605183bb0f1e45be45488148fab1f544308818998301340278cc0a277019c39a913aa2db0d5c27b83bea2d71cd42db512780d2449a8b4d0bb1a0d459e072914ca12b010484a4c6180a20104630516580da458623980b8a2bf1eec108515da29e028a8a6d14d0145455645487a6a29f1e9c454878ea29b1e448598108a25701840318c808f4722e43d1512385320b94108511f814e1eee00f80508edb223c3dd47658eca457489b476982d645123b2c765015a45323b2cc5b2246457c8a78ca9017a0a3c02f916119b645548a681a5034206746948c791926054c3b2811d18c91d96072804b223e44ac3b680a304fe332410882d902121e8c3d287650ed21f143db81b50b3204ca8a6d123229a457a8aad12322be0a3c39b834b18b6448c8af914f195200a43e98c9302a6458466d874304e2076c664827f009a00b405e912b00be1cd405a81a50342108c6948c791a2a447c072854922a9458e45d87b6a2c3316c891915f229e32a405e912b051e017c12087370e6a096411f8cb5005200b401a87d31926054c03a877f0eca1ed41a580b5034a06842118d2918f2345407285490265457e3a1873704de09cc035829522b1457639b9113814e444a8adc27322b3077411f515788fa16da408c8b91021455609980a322a71edc8a8c8bb0f19453e0cb914d8e6e452e147834aa2931f140da476d81ca012c3b65147818606cc892c0a3224a1f128a2c7370e6a05260348148a27b065c1a5476d8f161e343c787650ed21db43e287b70f4e06d4099859702151f4e0ce91088f531ea444787d2a2474514891913d19b61d1439b834b014e02b40ce8197055233ac1218247196a316c022817501114516891913d19b602a41478ceb0486091c65a8c5b008a01428a1c1b301fa44e63e3879b91761e6a891d1230e6e450c1a55123a272448a8a1c0a905320a3c6648ceb043632d48a0c04100a1448e39a81a5034206740cb8d2918f2448c68a90bb1a1613dc55b513f919a227289ec737225f01ac897513b887e107a852c06d21491dc63b887d4a2731d143a08735015a02d40d2819d032e34a46498ca90b4216642a491211a2a107c50c8ab902ee10fc2f85137807e014289ac8cf22672304443513185ce044a893c7370e6a449a897c295047544b61f98056a25705f439b873502fe06046498c79225301a4893c0eb0299449645c878aa247324c65491210e8a1cd42a48175143544860a88c64a23f1cd42368469223b342c85d8d14a237029c054834ea2330a6488bc1db042144560ed8212912f234c36287778eee225a889c0a9069544463a186e30082010c31350658df21d648328714a21f010c842510d81920152885c48908a1442639b8735220f01a40a65067890216da1a4c6f920cd0d1e1a480b3068d44161c987f18b1e13823bdc77b0fe1079e0f281e70ddd440e29a87798cce1caa38cc4d7107a1c643bc88b4a20315e40d685c880ff01fc22d50ff8df61c5287ec8ab0efb1df446590fb8df21d6a87cc2bd05a5439e39f85cb21ce22fa87bc70f21eb0c0439750f3a15200ba878c5c90dea12dc433883909ad43be0ee8045040543b6382875aa1d702dc2da50e9906e439e4608864a1cb02dc1a650e38b0a1d32870c10705bd228645086d8907322c441c47b18ef21ec286fc835109f233442750dd81ae0aa23bac7750fde0b7a86dc54f0db2214c45888a0a1b320d441fc8cd107d435e39b832b065a0b2c11c50d58b2601fc0de8176a1a71c2c28790d1820e13f2867c29304714336299875f0e55432e3ab86c31196233444850c98e2a431e2e384b3915e22c443344a9895202ac25950c58c421d2c27050c383be077419750c186560cbc03581dd052a08e285fc0d300a142f61fe80568bd30da42f450bb80da11ec1b48422a1731d7c338432f8e6e0cba85bc0ab016a0702003c0070006000423083d509e20ee408590b5902e42ce44787a8a1630afc16850af816200ba856c6f30c3242ae39f88751162230a854c1df03c21bba853c47b0789429623e8422a1471cac38683cca14303641fc8052a13f03440ca81bea13b121405c4e4d8b16115a720ce4d1bee13c4720509b833216ba398c70d0e6142660688050a12f03441f9805290b322e442c41c98b16116a0e1c1c9014e070a84ac3fb00a9424e350874ca123034c02a508f87ea0152846c0d70561422e45c882c8bd301b423d841a8bc31d043a285f48bb717a42f0874c8ba3176c2e8874ca11311dc25880a70b65420e0cc81be8b6301b41b190828b5b16c405a85aca0ff11d483f50878332177423b85b2a10b03541f78052a10710f4239841aa10311d41f283c4a0ff0f94258507d840207e4017507b8b261d3283cc54d0e7e213c83bc8cd117941d60f18236a0e71a342028682a0e31bc438b861320df22b4439c8c110e51fae39f87eb11322312836c6a10b161d32835c571080a154a253c56d0a9d127e24f84a7017141a637886f90cc21a94833c7170eb241964559063919a232a830c6f10dfa145438c505f81e6051a82ec6e90dbe197432b829b0421416e26184c5005d41662b685970976153282bc6930aee10d238ac6f10e29) (ReplayFast.packedGroup 6 0x13493a912b090a120c94680a325230304627928f807e4662946ccd319a20d5c6408cd90a92117c895878d1176207c20584270856333c6278043233149d693a828104fe32fa93ad27519994a2e055928985220ac2943c3cf00b14a1607e879f911e1e7a941c45d08ce30cc678528188fe491a93cd27918f149fe6708ccb0cf633aa907c5470a8641da207d20f081e332a93ec063232d49ee05580b705610d763aa835ca4f319ec635527799b618bc65b44f589ea13cc83b4c478e8a1cd43a1806900ce01b46238457129e322293ac285196d486e16d921aa4e711e48fe5271831a064463b9127191d49be65f87650e6a1b8c36d866119e218bc60f526da2c6204a1aec73506b949ae85d8660a4cf1cd42db9224a0f310942564d0ba0f2499c68592690eaa0d7a934ccf708ea33c2685d2671a3e11d4685526788f2120c6815265890a11e468d435f8e6a1cdc6838cd91a5242ec189835f1a25253e215894ea4c747a40dc526186ae488a92fcc1b0b36300a594c7350e6e2cb42cd8b28a4bb33642408cd0a4b706240c58cf886931bc41a452198afe41da4bac73500d648644ba52518eca32fc39a86e30db60ecc928525981b6494a92bc81324ab22ec40f525380d60a2c05c441f80da107a928c6610c5e1aa460f51ff9026205445d88a9103e1e3c20580a3085609fc62a91ff1999493e05581c6a29f028c8a7810aa2fb18bc8be52418e6a108e0368422a47b1aac8be520d8cf62b8283cc4770902340a662c28d017130de6878d1f0cf630da0ecc7b70fbe207c0ec4c3787661b8c36d8737247a3312619c29b24190d661ac85b68ceb0624030924086b312042428d0a845b1f7c3db8061002a005c1ac8131045e08a42b983350cea41e20ecc3130502062403087370a961514204867b081a08bc489822d084a1a6c00981cf03b2075c12087510262053c19a807320ee30cc61b8045012149362429246910f221c460924b919e1d5a924c0b70b6d491e14d86b8a48b09ec1428cb8a48712148fe524181ca0b6c8cb523f998e34a437186db0e6e341c91ec661247718bc59951ff851647fa67ec67920ed1d963b28cfca4731d5468a5237848e1d3a91ac47f0d7148ce39b806b052e08fc016873508fe108a918c479245f0a5c35c522ba4563452916d121195148969128ccc8f2b1e54051522b8eaa344a914cc770a9231ca88ecd290a921cd488e52278e6a33c467c90bb0a9233ca912d21d19b546be8d78c92a44719ec208522186220c2c83b440985020c4c00a8017026e1024117521f871e189a90ec75519b1486e27b9196a2d31e2c051474f86262a1a207d20f04f633321aed1691a25072e3aa8ccc82af0184238817d0e6a1cdc1ae8755197e072c61e8cf30a9219ec598822b081e104418683150e9e055a1aec7350e6e0d7464d435f8cf62cc21aecc9f062619ec2a48b3082af1a6c00a835d06be41dc0ab8132a43319ec666489f9182227c36c52178e6a1cdc576833b16314856189833ea42702d48e0c0b30d71072e05980ad0e6e072c0e891c0a42316e42d651a18e8a1d04031805f00ca325c6278cd3234244ec27b85f119aa170c4b2520f850209dc66e520d8ca61af2905c0a70561482644787fea40f029c05982b0a40b0cec483520388d2028a636ccdd05b631b28a8c019014645443b347938f2608a43f1c8610fc545660359158a403068c08a480b9152202a40dc803103547fe033873704b608ea8fec2910d7146068c080a2a3f722ec8fcc78d0145454e18980a322a604c2845c0a30932422c3c551f799960c4c66e51df80d6477a891c1db224547d61898228a3e715b425d85970a9d452e0ce914aa3e3018c11451ef8fba22ca8e9d1d3014547b606b91e4a39b1bc48e651eb8e861cdc1398271051608fa8efc73723bd1fd646087f4a3d345543e451e79066200c3c447878fc621843c351e5851a0ac28c4c067019a09948c451e1a3ca31f48f08041233242646248a40a3cb1b9c8f1c1ef05a947863a2817922f246628efc1e3052608fa8eec71723b71cfc45688c1117d1f7644c87dca3b3010416a51d7803a00fc0bd814aa3ab44940db51d3911e1e4238cc6f1097214842b78718a3a30a3488b4caf843632ba8e7c6e705a9473637c8716a397233c428c8c110a147260538050a38f27e42d089f0915f22c445751c58f26028a8e1c84510da235241bc8c1106d470611f8ccca37f1cdc8decb2106762bd28ddc7030b361d6a8dcccf308d633f28dac0690e6e46d28dbc19d069d46d611e823b005202cc884476983261da2893c19b224d46ce15b833b063146c623c86b8a35f320433d8c88a35b11e405c51ab85ce0d3a8d4c19d0695317e064917e98bb0a7435c4c49989231746228151188d31760ad815318b9312662f8c7b02b231228d3c05101561ae2898c1a12261469606881be995708ac05191510fbd312e6558c4b189d42f602090bca34702d405b834aa3431cd466990bb19a1467e0e8862f04151f4645487d09957093c1238caaa33b06841738118a3371b046625199819201428cbc04b0146453c0885195818e028a3f9c8cd0fe5312e1218c4aa327330c3178cfe8f0322ec3c050778db21cfc83b889ca3231d6c465c73f20ee232a8c7d06310e1463668191851a35462e309913f8db244fc4385189808a02228c3c8bb0fbd4616240916aa307)) (q (ReplayFast.packedGroup 6 0x253e2e18b6c92071d1439a874308ae05dc48587350e6e253c18989030a922c624a7c7410e8a17c46278c9719b2335421585c31691242e24285b6825f242c097491199ee33cc3a2874318aa115c0bb842b02a6295a485c0a70dce47640284905808242fa481c73718b2329c68d8153085628aa480c31324191d4e1f580548397036c23a80b8825f1cdc097806b0516072c11f43b386220c2c3a8907686bf036c1acc4770171072e06987ba826b460403c412f8dc61b6c39b8135039608b40c4925b19e632fc6668765230a19ec3308cf124de18bc0978b328397072c642924324e1072e921925a826b44ac39a8135039608b43a9890106b233cc3b280d30cf6240c1af85b707661cd4913848707ca015401f9179189229d21afc48106bd240e0698c3f037d0d6639a83591a2a1d548338d1286b30c4c1d986e70db60bfc39a873706b224144818b3124f219ec16d8cc892070ecc1ac87350b6e240a482c6e70db60bfc24092171207152491482db198d0d6618987350e6e2b6c57085490cf60d6469449018ea6072c11686db0dc61cdc330890119e632fc678876501a618bc33d8a8124dd240636d81cb0dc619843a9822d0dce04d417f8737062624046618c731a2a464c16d8ade92031d4c0e5822d0dce1b6c09a82ff120245ac23b83130e6a1cdc482890315b5241636d86e30cc21cdc4828cc90cf62c82482c73705b631c463c92792475240e05587450e861cdc570867b080a2b5c22b84511a5600fc847490186261b9c36d82ff242e152494f8d288ea7072c11686e70db604d417f8735199a334c65b8c6b19b60b6c3a9906724391e9e01f80548ea7336c61c87350dc61b6c39b8cd10cc249dc56f8b05161e0d76188830b0a9615143a886790ce641da0e5c6e70db604d417f87450e860a4493981cb23c232146448c7f1902319c64680d305b61d4c24180b900ce0d74623475398fe319c16d91e10cfa19dc61a87350e6e490c6438c8f09ee2b6457f875306120c3c90741cb826a072c3d383b30906461493982910dce1b6c17f87450e6a1d0c06980b900ce115c4808cf3244e33dc4a78c5492031cd439b831311f62434489890b2452101416d8cc28f4f49cc14886e70db60bfc93a912b0e6a33048fe924308ba1e9c6798cbf19e233e46378cf706ae13dc2a48aff04120efc8ff908d24b91e9e92191fd24e61cdc18987a7242e48a44808cc319fe344c16d84f715b124063a287430e6e48a42a48cc71a0e0b6c5708ad9080a13c456b8d2108ae114401f90968f4f117466087450e8217c448092290f4e03946618cff1a26343c90d49018e6a1cdc56d8b29198e0b6c63b47a788ba1cdc2a49229198e329c93280e505b6031456e80a30f1a1e3c45d88a90f6e1e9c09881ad0211072e93982910dce1b6c17f87450e6a1d0c6668cd3196e31ac06982db0396120c05c8067120a240c1aec457080a24020e5cc6b0e6a490c6688cd909ee152457f4135a522072c933822d026a2cbc8c283b301a649d439a835d19e6326c91387650cf6121c1f2917b199e29d40a98c54890f33e464d87450e6a1d042f88cf70b86306a1aed185076608b4895848706ba0c4c8c283b30e6a1cdc235867b12222cc42a481d9194e22ec3c680a3017a031462c918d07ca333a243c313230a0ecc06987350e6e32a488e848707ca45ec6678a2d02a6316a243cd290e8a1d042434b2f965e4a5c84f4b2f8db61b8c33080d30e6e2cbc6798cbf19e21d94928862f0cf62a06599812d150230fe8bc8050965f1b6c371866106262cbc6618cff22fa3452597c7350b6e0c4c597867b0eaa48fa597c6db0dc6198406987450e8234a42a4929b2222121e2f8929d1a3d08b68d791e0826b4a440e5926708ba02ac93a912b0e6a1b8c36d873706be16548c284771982198409a8cf3187e330c67f8d0f1a2a0c4c31780a3165e1e343c788bb115208b440a9287077504d636d92670dc644ac0e5835f230a198466084770b2a117405592750e6e04d465f8cf124ba1d941ab862f014619ec3c7926f166622a4096881515020eec1e7917a826b330422e87350e6e0c4c6328487166219ec65480c501461e3445d87b7245a04d2632cc372319121e18986db0dc61984660845d0e6e121c33d81d9166622ec3c680a3018a32543178c9c890f117465480c501461e3445d87b7224204c40708c6486bf121c1d9847524561d043a285f108ba49d46858cf9198e34a46538d1b06be013406291fb03b1342e39a85491a164a7464d87650b8619ec60d529d8e6a1cdc1898755165a170c654448781561b8c36d8661090e444494e922ba45633ca94ed29d19f234a4189929f8cf648fa94ec549253649bc33d8764a5371d54695511187f619b48888054a5334a340895297a2f24262948c115251b007484c528b81ae4a22933d28b23f9343e68780c5193d497667b80c51935072e895928d0396499c6698cdb08d632dc02692750e6a49740519225210e4a4466a525d99b611ac65b804d01a633343c788a9102a1d5492e835724ee0eec1e7929580a64a4e00e811483974a3489581cb24cd333e01f90908397325c6698cdb08d632dc0269275199e028c0628cd508ee072c66c4ccf99b611ac65b804d01a61e3c45488150396336492e847706ae49dc66a83bb079e0f44667805b8086016a946d1fd19a649cc66a845f196e) (ReplayFast.packedGroup 6 0x7663a087450be21cdc0278cd11a0e340c64e83130b86243a0abc483186504be48280d3051a477c3a182ad226e09c2029c15700a604bc63f8c8315ae086c63e415780a631fc0978c8302ae08a40ec8c9319061b046464157825e014c63f8c8302ae076606a821b18fa42546484157991e31ec64491e10e8a1cd43a08743191a17c42e18b6d080a2d24947845680a704bc0298157197e337456b8cae82af014c0978cf300c2326c0bf81d92372055c66e8c9b197e1d9439b829f00d619cc11f81dd195d19ce05980b722d50a7e061804d04f2028c3c688bb0fbe33340e8867b054a08aa0abc76519e633e42a489750ce6055c67d80d50e861cdc1fd909500aa007c01f82730479055e6798cf90a9219cc06a84890eca25d464d817f00c233740618cbf009a09e48dc80a30f1a22ec40f87df0f6e333414f926102ae49a405c46738eca33743608cf683b308a40ec454b852e1af21d9c04100a908a624291c122d5076667c854903b248c466680d50e6a1d0c39b8b1916e6089c54a826d212a33ea0eccc9b19f215243a087450e6a33dc2f8894e80a704bc47981d900a608a41d98735210e152c8cd8735210e2b5c57f454b853e066437186db0e6e49fc8fb80d1122602e491e8407890219821d9c3b319d5014e0ec812f00a6330c6708ad71219014e0ec822900a50ece56b854a845301ac39b80d115ae014400f803f23d608f2029c1d915be04bc0ec805311e61e4c91240539996014c54441d991e61b9c36d81d90452345491c8d1303460bfc339422983b202cc056812f11e61cdc54681a3080e08ec114825f0dce1b6c17f83b3237e1aa42a546738d5246fa2a5cad919910ece37386db05fe32e461d8ceb18da485c2a2854b0e6e0ecc8df44078dce1b6c17f92450e6e2a2c2038c95192e32a463482db1201101e90b85450a9606240308737018646fc20392790096028c3c8888f0ffe1d3c33d86790ce630e465b82db0cea2b5438192208e9f06246648cdb05b64852359c7350e6e2c6459085490cf634a20ecc12f11e649140c4873503b2330c6708d15009a1d3c91c8d13160a338464f80c300c21d1439a8c5702ee08a40a980b7148216cc35985b923a91d3e68a873719a60c4c3548b2083b304bc47981d912162a3456e874e876719e433983b315a92b7639a8add0b6e332423b919a95bb1cd456e8b058b6e01ac39b80b708ee08ec12f8aff8d82086c6594add8e6a2b742db4a0f8b72032401f81b7029e283c0454add80d61cdc05b823b04be2b6610d8cb4951b23cc947874502ee2a346548755194d2a3639a8737151a1d546208c5906bb054c51c8a2906ba2902546c7351a522bfc62d490b99d61d54674928f0e9f1cd4924822980d61d0c39b915b0475076609788f3248a0624030829f15162c943a78067019202e422e8477090233043a8831315ba2c143c688bb0f6e1f7c114801303a204dc0ec8cc88453032401f80670e8a1d0c114822f048219ec0468451211e34aa3a8ccdb0d8233523a7c12f11e62a2c3a287430e6e09bc0bb875112162c9409792450e6a2a3423b85b30b721d3a546c12f11e62a2c3a281770ea20c4c5948b250e6a16dc0e8804d062649140c4806108ba120454688bb0f1a2b6456ecc371a052a3618980610fbe0764114824718b51d463a1826f248a1cd439b8cdb187232dc64b8c4f009a054c5988a39142228a4520856d0a961a3c19883110ea233f2545c73724fe47dc59048f38e8604bc479806b052e1cdc11d823f03ba09cc00f9198921b086c65848f3a42623ca485d237189923ce4798cd306261cd448589038e6a1cdc58c8d130b422c5a479c12f0e6a240c5999087186a014c56f8793862604bc922818900c21cd43a1873704de2b7412380bf151623cc5468549080e331c05181d10f25014e18980d90e6a421c3a187370dca33a42a4890d15ae09b46568a8b0496314c01f808d00a64214850910518c6337c67384d3164d30d639a9087248a06246658cb719b20134234854915be1cd48438cd901b2018462780bf01461e44447885f252e07042dc85e50b4e335c27784ed18d6334408a802b21012cce48184790e6a16dc5924a0f894201523a7c04d0e8a1d0c13781771662283c1898b290e8a1d0c39b874f1642312c20280411626421422c4a0f8626013403087350e6e326462980d5017a054c5078a2f145a092c2028407230600cc6304b318312018439a8ccb189e325c0a980bf036e290451c87cb080e474a597c79101452c96097928f161f1d143a1873704de05dc5878313164a2ca42a4923718b12ca639a873716312c9639a87371932314c67481530a9228b2587c735189e325c66c8aff82a6152451c4903920632dc18987350e6e2c642a4890b198d240e097890315fe2a22582c45f23292bfe242916a95c30f3c0294a8995122b7e01f909895131d1439a87430e6e09bc22b8adf06262b745448ce51a36091c2a48a8a95bb1d0c13787350e6e314c62c854915ba2a2a544c7350e6e10ac5448b25048e15246744adf8e8609bc39a8ccb189e336466a854908562a9456ecc4b15af010484c4903825e491439a8903121601340c4806115020c4c0e88adb0f1a22ec3ef822904822b5a56dcad919ca328c68d80c324052b6622f80a3018e031464c4ad781921d140ba917e95031d043a285f10e6a325c66c8cd50a92))) (q (q (ReplayFast.packedGroup 6 0x71a634c3f900b1193e0d285b4855b036c15646498c92193c3774c678a8216da632c0b318a5183630686ee98c7019c0bc436d86da0dac3774c6180c60a048a945db8bb6070a62dc28f18a531661b383a8910b2214429854c98ab0af41684c5381b60ac2626c4810799312e231881c9893068405c4c478346046a620d131187f00740284c3d8036014261dc1a1051e46aa61cc291055930de05981be986b0a3c8464c3381ae06fc599c0b321192cc62c7874c965b0c4c0c4813096530d2c1a682c5065d2c9e14782b086bf0a3c0d2835e964b069456d4b0f8b8a1262582c35307711e2e0d0878a95ff06d403b8add8f021f1a1d6c36707591cfe2bd873e85eb0bd417886ee95b70a7484e4ad989020f2a56ac79d0f052a3624083c4921f243c07e4a8b886201da544c3f500ad2a0623a83c4945f17140da4a2d821642cc00c4a2b8e5219c2134c2690e99283e1b083a892eb00b41d5494fa152080a488c5c109de06d48f4810a921f1e8c3cc490d89ee0442485c81d2291240e26980fe92030d841e648f3857e0cba466c35307752326348886c918f20b424c48c5860a0d1236cc77b0db1230e067844b01190d9e1b383650ddd230614e834c917f229443585c6917b20ac45242fd8e5219ba17bc2f70dc20bf23eac7d5077522ee3f09209067d04d602f8134917302f48c148b180c647d2454c5952341229e03292229147019493048a1809e467a44cc46922d9223e39b90c0853f060414f46158de6185230bc6f30c2d04c6030813080f3017c03c422b80c608aa099c061026504de03081368777013c1dd407580be01d2206c06508190ee602783b8877f013c1df43bd809e0ef2105c04d0415044602581108217012c085410d80960432087c04b021d0426025810888170194205407780be01da03dc05f00f5222e248905689b71bd426d44d98dea136226bc6f509ad08be031822e8823019420847178de21c5a38dc6f10e35135637a84d48c331bcc30c46118de61842309c6f30c25221645888a081d322c4074488191622202421c8b110851fbe45887ee8fb722c43ed47af91621eba43ac8b110e921b646088a2904f230441347e991821fa23b5c8a90ed5212645488488f9b22a43e6479d91521e7240ec8b922d11d8e45c8762900b22e440e47f9900a1fe23f6c8050fd91ece40287b290d721b4435485790da215a422c86d108920f6436883c905721b441547c390da1f0a441c899111521f644c8882905322644144877913221da3b7c8cd0edd21864668884909b233443e480390062132419c8031065203e401880e866f218419b485f911e217a425c88f10951f2e44787ca8ecf22ec3b348099176202239fc8c90e7d2296463873e914722fc39f489d917a1cfa411c8c50e7d207e461873e8db3229c36c47fb914a1b623cbc8a30db11dbe44e86d8866f1fec19b40e98f2e03a200cc76f00311dae3b580188ecf1d9c00c47638ec6006240ac31303120a0419f475182fe1d42400c19723491ffe38691028fbf01ac86747b781aa41fa20dc06d083502460338090811b019c046441d80da1072210c06d084108fe035823e846f01ac11b423980d608e211dc06b04751ed60359074847b01ac11e432b8e6e0caa2b1c7350ac5159639a85648acf1cd42b345618e6a1582045c067011502260338088811f019c047432d8e6e0cb2194c73706511e9e034905e828f01a40a3414580d205120a5c069029515a639a85688f270da48534791808242423c7c0d521291e3602190968f170a748d647658f9206ca3a8c06101c205440984113832a044a3a7c6a104d91ace0ca92988cfb1a842284673833217640e044f58bb2070a243d1550ff9103e06c84ac88132184400435d8b362ada116c803104505360298737051e482c1a540a391721ed2029c05300d21cd439b80a303264a340a640a380a608b43a280512332029c051429f81be0474084422d80d21d1439a873723ad028e0bd914480a7014c8ef80a3045a0a6c35b86411921028e05186e703b32b5c16a415787d2195a097c4e3075d028e02991df22561d0c09781d919e6337466680a30eca19ec0ab80d5053e0154020803f22f209b46258c4914450a7e1fd8cfa82af0764679805323be3334895812f01461d9433d8c9b251e2442051c29b23624a0c64d817f19ba030c8ef840f02ae33c402780a30f22223c42f878d1176207c1ab8ccd187a1d043a287350e6e33dc92384850be233e42a485c3090e102c59685a70cee19f4214830d062a13d20ecc05323be1cdc0ec8cd306262c84481924d0d5234520ecc053025e0764339835d0626102414f467583b6080a1aec0d523be103c66d867507ca1e9c64b8c390e8a1cd439b817706ba313a33ad1df1996325c3aa8cd9018611ac0c4912b0e6a334402780a30f1622e43e2867500ce283c2d64675809e1d5466c87450e6a05dc9088b308ce7014c09791df03b219d418984090ce6014439a8679814e02ac2db46758ea2332a339ca8106261aca0ecc053053646c40ec44098e8a1cd43a18737007e45e40218c4908b228b4517840514550a7e06a805083b3014c0ab829b025e06248ef840f2256491c0558485161e2a040ec803f15b61e343c788bb11521edc3ef881508121adc8ef815703b218ac3208ae1053e0eec684429f88ce117c681422980860142097c12f00a5) (ReplayFast.packedGroup 6 0x117c213840b0702202c410524f89060f1a458c0b5249d1af605580a90d791e1e221855b86c6106a0f3c55b220d00160f3821080070c4c12380050262000c0098786800b1ef43b687e30f0a22c40028074a57f152409b478784ee1e1a95ec18701ca044295dc3710ddd4ae613f820aa56f11fc1b8841ca56b208c441867ea567220c42a52b1822a0bfa957c8ad10e6184286dc573056e04b486d52ad8e6e1d32955c37b255317ec30845f18b1a17c2953c197233d22f63448599117a1b4c3678887910e19fa45ec5990d1245f445e52a58d2215d428b92a386f6415a8a2c57522894a863a58174a4f3180c93c4829904620a421d50a78d221aa42fd90a70cfd4a7e16182d4917b15b42cc854c911715dc45e888aa53b1a9c300867ea5371a84043826ea5330e2c1ce802ea52f3d9c7b8867b1ef54a363538f7aa50f21d444a4dc19f2a37041238faaa50720fc27e527f8afa03e491652798cca188293bc6230dd60b4293ac1f10c3149ce24786c2a4e301b403485870ac949be9378d5d084e355a937c42b085a3aa28a8c35722a1344e1b98d12a4d300941085267892222fa932c6ed05a546868d085c8a4c312842fa525da0c61d623fdc7fb24b720f426a4e098b26115a6fdce091bf6054c69d52578ae64772928c6f923b9482e033806b0d3e482a926c53109c149264568716a48f1d2c137524580ce01a42c88178a487141c6654c3d814a30f20e0c581038136ee12582431b7548fe05880ad00da01a42da85649e9b36541238f4ca47b1bfc8eec6f123b948ee40f9239915e1c6a91bc4050a9948c625c84d6a45301b403485832451438638590e0a45b12dc28484d6a457101434252298982159a913c74b02ed48962fd86128c7318e4377522390461ddc361522191061fda90ec82310ee184247fc33b11fd484613780af014a0ac2905c1fd04e1335e66b86809bfb232c3ac4d898662482a45bc6eb05a91dee45b877a85bf1bfc16f48b7a422382c0ac8d888eeb1dd4468477b9bfa3b3216fc2df0e2a1dec45b521b8b32153a6bcc15b02a235e290bc7771045339e673881ea10b421426a52158de2332a6fecdfd02b635c2908c15102a634f26c8c1591b21483e14981e304254836023808ca4171a3c113889d0fe60c5a0f4c1e903d61bba901c6ef03d60cba8ffc06304ee47128fec5b5014e12ba8fdd25708211d8e02681cd0ec547de31783bca05f0bc408d4f2b884e10c46e24f299e5216fc2e28f2a9e5340bc2e18f28819b033412d808ca3eb1c043ac51eb81ae065c05c51e9833202e28f0c4750959476e348916ca3b317ec83851d7a0de1c5a30bc5fb0c2d47568cf80b900d20cba8e9c42b084e34fa8e0c6c5237f1ddc45951b9a396153a8dbc54908151e1e12387869ab318bc6ac478780ea1e1c8f851af8cf610328d5c18701ca04c28d2c28f0699468643588a4920700ec481519f80d60a5405c519b81be0394697519981e2441a8a7c04b229d4656024802ea32718248c6c7110ddd0246313869d0d3e02428c5c277039e090c1155185816e02ac109801f00a9460e0cd80eb023545760c0915d021d4606340917f8672088c194517d90ae235442a88830d5219fc594c6cd0ead0ace1a583231651099e13380cd01190aae15980a9055545ee2c9808702f545e68318756a1e31cf428190f0a2db17e4309516b896e140c26b51698c6a21344385145896e45128adc5f92315454e2cd91bb0b92452643588d4a28b140c8dd84d71072234289bc58909c144ae3548758a2430ce48dd511d872613a2888c6db0e99440e27086e90c41433e2609104a18b0a541a650c189821382853c611076321d444443a7874e00841d8509790461ddc3645095819e0232848c72b0dba188a847c6eb0c4d421641e88a4a0ff1d7c3a650778b0613042715075915a4732661c68b1985417e0a088f2a0af20dc43986110da613522aac5a10aa9340e3448d029a5713042734d2983fa0b52690c2bf05a9347e0a081788d071a3c44e88610d05346e2cd850d0b9134561cc84e89a2720e426a4d0f915a1c6a685c59521f534261cf86269a0f22bc8e64d038d521a0a67fc339065533f62c38cf699f721844124cf990ca171a67bc1410ac512ce259871499e70e648624cf18c0e00ba674c5990aa1339e41c84d699cb0a541a54ce1901220ba66fc8ad0e29337624884378d2610da66dc6070c0a00ba66bc8611139335628c84d506e605ec22d81a709121732668c4c10ac1333e03280630d121a0a2a9c56f0aa533360de81bb0171332e8ed871499930afc1944cc783ba08e265fc06500be32fa661c06500c632d2660c8af111132fe2488436997347cc4298cb7915e1c5265ac5fb0d090c7e15b833b063d154e25c855299670a5419291b699630194235881c995f019c06580b8995b0d841ed83c48f2f18d443e879695bb06cc56e80749953011c0454ca7883e108c1b181c8994706440c78e7c993f3edc0c68e88993b09f41448dba9937012c27b8899216a044264cc033009602f464b829f0f461dfa64bc15b00e9325613d833e992309ec8e28409067d323e2c6817a991b00fc0454c85833603ac0a24c838d4211622f9c0ab01521ae22f6c5f30e9217b263ec07515ba06d263dc0f1057e051263cc0d318ef010c8474c7384060b041694c7186c22a32637c0c1006e10c403c4c6d832e)) (q (ReplayFast.packedGroup 6 0x4f068a485c6a77f108c239845aa6934d2451e53bd816a0d329ddc5a1181512ce25985c8a77300ac21153b78b362ffa9dac88910ea4aa2665c6fd19954ece145823ea76300a4015823f016e108a9cec0b3016a4e729d7c29523514eb64288cf8a7571a4491d4cd58a32335438d53a9892a1b0a9d3c4a3017132d63458cb4a74b218444853a386e2108a66ac593115a22d441b886b19a9492630086fb113e49229d0c83d10f14e7e23f8297273907ae0f581dd0c454e7611f802d08454d4e37d9353190d4e6e9c68d079a0e23429ccc39524f14e5e0cd80eb028d4e5606c84b0a727198c301938aa5e3198c9785391a2664e3e44986c2a71b1c043558756a3b7476c362821b0c694e2e38686569f531aac5c24fa58d562fe2781cfa51e06170c7d450df8b32166c5ec45178a36145a2a9c4b90aa6437c26a4c098b4230229c4c59921f91c6607c8718a70f02cc0e353858d5245e29c1c1dd0c4d4e0633086590cce0f129bfc4a10a6e17aa9bec6a920c94dee024845aa6f30e8c0ff8626a6ef1aac8fa5375832602e283ac86d20e94576025915ca6df0ec430953678df241c29abc28b05614d260d689b6a663078c149823e8a2f145c28189c2a5fb1c04104932ca05714344ee4f298d2230ba70ac501205616fc2e28f2909a63852815d2fd2056170479352fd89a639242e08e1099971434665400384f6000a63ec0bd18f924460c2891098c306246304101807604023b9c46d0ee54bde06192fca5df02f497b52c18e024bba95fc0d100b13d361aa92c09b7736ec7a651fd88ee47f264dc18f19352b6e34593488383019c56d40798326070201ac03500f1457e146915e917b1aa445e52ab83164afa8fbc68b255545f6344917ca3d711bc8fb4a8b81822a2a674c28f23d5325e0198c968aab12ec2aa4ca38ada33a264fcca3193d32fe3498cbe914f11ac45348a388ce228a450c283114122660278898a49b1624926530f8b0e4dba0f2c1e526ad4bee22f9330a5cb067c97252e3833e4c3a919c03325f545ae2c992e29927065408a46178d16185a644c0eb2591321e344929c918306944604c818aea45aa620c0d318810a7e025829e8ea7034c3a94c7f80c21cd40328c892176321c0318c8123be31fc9198c930dc61b6c9b353738e6a1cdc0a5802b029202d4211819d00a5079e0cf81e68f6b0a4c3da5371a6d64dc40464cf7883e1074016836f19ee08f29b8c01f004208e405b841ca6df05042b2536d8282158c376832ea6d702a40558239005a10729b4c485052e02e29b3c62f0cc224da82cc481195925ce24885c6929701944b4905912e5251e29b853312960df44a353658fd609529b1c8750c254d862989360a6bf4d7c94e489b9056226a9b0c4c1226d4d7e89988930d894d760f8869922d94d6e1468216a6b308748b688730fb104062698100a6af0b8410a535583b608529a9ccc10e294d4636491bf0e354d3e15f832a811f033c047534d88fe152a2d9c485034a16ca95cc1d125714d2e1998a369b2315bc6c84f959fde400433d8f94a6930df430b53478d121a4c3488bd09dab1a5455a4d918afa15ec5274d7b9af6364476a53458b12138a9a1c9df0ae626125d2c6ab0d522e929a0c7110c06195a99fc0d305614cf694386c483cf03cc0f34adb81922b6a886c03f07f6443299dc3f9258932360648c8ca673077410153378982158a99ac6ef06ce4cce305802ea2f31be48bc533186aa109c205524f8c7e493a3efc1e30fbd4cbe06892cea5cb11f4972513181d644c20e0c16d0382051a35bc1a106991ad635a80b70d6d4cb6355875911a21fbc44082dd0daa18d28b4c5f923b61aac8b4532b851a084a670c3d7086200dc060846106a63384963881322de202441883810a361262670c3d7086200dc06085090a1e0e04670849897eb1424287851517e91dce030804f09da062c3b992c6a653034c967532780b2015c055932580420f12991c6970c214abe37d85f9255e1c5a990c69720e14c7e2c9817aa5fb056c97e531d8b1e139a98dc16b01154c6608587a50f36040298bc56f0972135298ac6910d854bde01992f6a6271754988c5410b5d4c3e2ae8146a3ff47c43f191fe95bb056c05e8adca61b132c3774d7b82b605446bd530b8d3a41ea984c6df0dda0bfa983c2d906994c160c7930389ee042a980c43d0b624bfe83b83a8a5fb093c03a52fb82b602f403b52f98f3a1ee297bc15b15fd2b5601980bd15a94bd637484e6a5e71c6c8df86c280f3093c03c52f18c061882977c6ab0c654bb637e8714a1fb43f48e652eb824206040dc52cb82824b2a918c56f246145e638a9179115507562ea84b083a707540e9876ea5d3205c8b790b322ea00340854ed18bf61a2c3094d8d8c06188a45cc0611171197e2fc86108cb7197c36e865a95ab056c56a4d759aea3b440ac8d8c9aeb056c0a88d748da31b5c36884faa5cf1be43ab52e58aba16ca971c6a1010e116a56ac07715aa03fa93ac69924e94b862b69190a5bf1a7c3a652dd896e13527ffc20b0f5204427f5cfeb0c5e3ffa96dd17910c54b6635c865ea5af161c0a08174a5a34b4486952d58d3e07f484782d0a5a7180c32e52d1907e218a967c3fd00b132560c18c94a59b08fc965c2c506554b260cd8114a58f0d4c1e983b8a58b00fc886512d808644b2961c021004e00b482d84e4a583) (q (ReplayFast.packedGroup 6 0x4e640f58acb18564fae15f868f0d620a94302c6c51126538c44841eb8d3a0e5433493eb0c4201a430281eaa7fb51d45d6caa729220afc9fe8ab1175a1014a7553fd969212e4a4893fd080a512c2d08b62a8eb531ca3a8395289e1a743b095018cd24fac310862900d204f4302907ca8eb51d445e840516a151d6a63949128ea51a45a154ff88fa107aa3ac2bf292e535ca3f94fd0a36140ca3a88bca9fb0afc33485990ada529443285c9034e52b4095921b10a620e4a7e54ada54252b2a7ec669262e0dcc310874b29f74a3c0bd54f9854a1b12a7bc59b180953d6239841ea9e71244a78c2a526a153be3549458a9db1aa4a5354eb8d520a94a2286c4a9d30afc34e94ad027a535ca4b947f0c42188c1c7907ca1f716642ba86f90a3232dc42988d1243643ec0958339269d539e200837308a153963cd8812a94b12e441b885109aa486c1b9812b2949538e899906328cd531e15f94d700ad46fe18090f899e30afc9a7888f237e42c418094c683d71a740f582bf065e04f483e8cf0a9c31684a6fc84f0a9d5376282851f13d5536e285852513b9536615f9497005d535e10082d4a9ab166c9c654d3a96e53460238178a99f124436354cda5321882a65c7df29930b9419454c7a18a065c95050c5865e431419554c5873a1892a61c84d112153061528a96a97f076c32e4fad8d6a3eb28c0c893112244cc83187570eba1b348c054459126224489990631a0645fca2254bd815616d2a5dc6a90e0a1d5a925c86d24954e0e23e841ca37f0cbc1958295270543fea2b91bf21fd52e63018624a7f3088c9fc52438dfa490aa57c42b0d8d4ff69fe94aea94b529444794290c4e007c3a594b782ea05e4065808ca96b12e483554b38d521b0a9c1d383047252c600f802d075152bea5785770ada2eaaa57cbad0ae22f92a56d4a5111e188a8c6c6032319518ea31868d0d1e2a9290dc4b924352a9ea56868d0d1e2a9aa56cbcd0d362b22a3fc6070c0a51fa76ac6891da952ae3828758a953164c34e802101060e8c9df54a7854a5162996c7052659529637586072851528e2ba856f16d9528605690d6a93f11dc20a8450a93b11f42da45538ade154a0f5c1eb28fd526e8238f3f0b86413aa4cd4790651525e034802528514eb62b693aca92b045417b54918b2252441c883a5057e318c16a81f928fd4eb68f985972759524e30086a70d0152462c882bf09ce318c16a948f89865236262907ca91751cc1959489832e05d2a43c32b065a01aca3c499f933e143c55e548580d201ac196548393f6143c60254818a4e143429189c2a8ff51e4017947d827a50a280cd0190a2a14a45cd5019938e14444f54f23a8fa40642e28f22a8fb17042df8f1ea8f73c8480b85c3203951e616582cd005d318e0348c6283db181c0f65477838e05daa3ac405139d51ce0ba81790196071aa38c405151d4efe9df8458a85b50b417f546f81fe44e40da52678aee499aa36c363083951ae35492e6a8d3101445e4aab8d122aaa8b3c04b22cd519e30086b1230247d2a32c6890d2a2b0aa21c68928854fee36783390d02129c11193faa8c72b0c34d8bc4a8c3166c5b0545f8dbe137c39553eb8c424fac314545d896a1382a2dc5a125cd51668e091cca8af1aac36154558cba1964a29c4830789435e05981a521ad514634e9398a89f1a74a02544d8b3614348bc544ba2fa1532a24c5a10ead4f1625d93c4a88f1c3c16292b186520cac3ef8139027a4ac2a22c6a90cfe1b343ac54438d2a2b4aa20c5750ada2faaa1fc59b220150f62bc857714ad50ee429884321a550e61b1842095571a4c34a8aaa959b1a543488acca86f15e42b68a74a243418c89054359836155460553b78b324edaa19c5770ada2f0aa18c7110c161bbaa17c5a10b323032a16c7df0651508637486df284150ae2c780830742116aa14c32f06560a5411c54278ada15dc5a35425979215c460b5423947215b451d5421841a1982a0fc37309cd48ee378923aa83b08cc138541b89ce0dcc30b5417a82e15dc2bc8a52a83350645a4857f147550662bb85791465505e5e4857f14f150562c184c1282701242734ca38b32214c4688ca319ff43ec0958cfea8231ac494e913523e94e0e9c18238a81f12ec556540d869a0ca2863d0c70e35475e34591d72551500e94e91352805502e34c886ca4b74aa443cd25b10f101fe2c9807e82df05bc13854098ade15ec5e153838c0e4e0aa03c69706fa4212a02c73720f5500e35887010ead50061be9056a7ff07c483853fd8ade15ec2ba8bc0a7f704ac19653f9856a0cba8afc0d322bd32d61118cb4a7ef086c69a483d907a21e29fac59b0ead4fce2bd88229983330433f53f1909a22aa9f7c87d0c654fb62fc86fb20e133c63148623074633c29f5c6eb111d421637a9084a7d345fc3ac536d8b0e4db295dc36f25754f9e411888325392aa63458aa895b721d456d4bd197a21a6434b8aaa97a32b3434d8bd095531a3c3468aa8a7cb011404553e394ca15fc5da53e1968615fc51a53df8d1a1a2c5e953dda0de1c6a41ec83d09b54f6e26481430ac54f6639b82c523254f5e2cd91a0a7ab0da423d841ca7a7405c80683d1200d4f46194819d028d4f3e2fd868b279b42ac30952b58bf61a2c95a53cb86de03cc8578422a79314444e453c78e1a19829e2c5a10a994f0e38185a12321) (ReplayFast.packedGroup 6 0x14340f541ab857e06aa0f5c52713d906aea3191d9035622f40f582d5111e04ac99954718aea2d62a31c1eb117a06ac9da8b5921f62dba665c6f119954cce5b78ac916c906ae45e81ab03d62e0a45ec2bf11792aee3049332849b1a2c12648bd957622f45bd5461a86200ba45ec8bd0d1617ec37c945d85aa07bc838544b82820caaa20c5a1157150ee2d08cfea8370dcca2e4c2d871a139a45ec2d5111e05040d58abb03de307461693fb181a1c0ca1788bca387470c27e4cff915a22ac428906319fe153a465c8cb23e54ffe111913326e141be34581f120dd4f762fd868b27fd4dae9ee8612a47346ec91c88d0a5074a0c45551d989824daa55dd41b05aa223c095943b0df207bc56491d9132e2aec2939440a3b32b245b4869923b150eea0d82d5111e0504a1686f903de50ec56194418d1641baa1dcb730d3250d637c906e95931434564542d8a1a149c4f4541ba83606ac16a8b8903564fec447812b03de17ec3098871109e47cc5b55427822a2dac86983392859506e16a888f028206ac5ba53b582824ed29fec6a904894fee34c868b15a5479e8f38498a7d70dcc22953cf83de486a9dbc2bf276b223c16a42458d321bcc122886d113a4f3c44988610d8a09261219370848b09144498873226648941249370a7534ed49b851ff84ee47fa56dc6f315b541be38a906f24494e66290850713d54dbe38a88ad10e6478c91252db86060b4a90dc30321612ca60f58b76835706ac0f58b2916ed448692e8890a1af0ce48694b2983562ca45bd485f965e217c2d350d38e0612ec2d091b90eb53086014947c96530afc86b81ab05a60b5418081ef0d162db45b18aef0e0a168445e48cb825605d245ec6a90eae09368c79224844b2ca434041ab8356089486b81eb17022d2ca348b6e83631b3c25341ab83d6089486b942715524e840d581b1049a22f4465947083632da44dd8c210362143c2e3812b10c644849a748cb857e2aa43549181048906ae9d086f3152a486c0d588ca844b07ac5668224849b15b4379886d113a233c42788610b3217ec354875d27f61d5a122c5fb0d8a0914126936f26e12b363448acc844b08940f590d7273204ac9db8b6503622dba112d3990256435c11290d2a5a31c0c35492db0b91434e1ae8a9303622a52112d3990256435c9d082250aea15b45aa8b7324361aa4469877725a24ea459d4225a7421bcc112886d113a233c427921b0362129c5b486cf21a5486e5b08b730e06434e3548756844b0afc9d08593035606c45b4822519ef0c0416942258d524e8457594bb119e21cc42891332436129c9b88cf7096a0924a0d41b18e0612ec8f9885310ae210c46a91bb0eae0ce4354944715ea434c4dd41aba74224ac5b08b73136624b4381850f0bf61aa43ab88cf11aa21cc899886b26e219fc2e485c7049208940d581b10916185c8fc925525f50d762cc835ca7330afc9cc53a78b32166c4f453a18b3251829ccc59329154dc62fd8680a4071cdc9019428a6d7161c0a08cfd0ace5284a4e50d78b0e050415f948a90df161c0a082bf269e525c86290d7032e159422381768f671ecc437535181a205ea952d2a5271d33de67b8b54a5a3164c8bcc5352239442e30087090d4e43fe10486349dab11f42d74cf988fe4aec2114cb589364e9a5e8c51b0a0626c226cc4d927424aa221ac40508692b6e56d881e8aa710141be93170aa620ec0958883196a0cba554caa917a133de57489af16a633c625d8cf099731cdca14832f005232e2678c597287647ca65cc02d099607a2614c37d24b52eb614d80049723536c5c8850f138107ae0f58141057e223c8588bad289e53a43928760973753745cd8509138d2eb60f59491057e050419785870e6e2eb43b0874d185252849508cb7a97a071a614c5870aca33dc9b8936b016a51da610c491169d2eb69a782bf065e0a5444790b1060233c41a68669032e52b2564c6fd19712ac60778116954f4b442e34a0d8672088c66441eb954e1a74a639399072a28340f58ab1159230a4563c69519f12ac6a4886a90d122b1ca538ab0958f1a742c994a713362b1c290935321fe2ad6200910a954f283455381eb156a306ca768abe956b2834553949103d60afc37c8ab517e62b245e68a01054a148438d9351196e22b4429883705aa4c5c4478427025650d255acbad141b283434e94c7273207aca488ab518422b0c60f946519f31aaca534c218b3243ec5fc89e50d56149c8bc4ab58d3a4e6455a9465184253b45574c21a8ca0afc28c871b0d5222b445988ab22661ddc831946729f22b0255ac69d072a164c15f859921f63b543549181117a100422884890d8528360f59491141a2aac55a8ac3178a30844fc4ab5955643ec55a8bb318422792506d49103d62aac50686a919f22abc5d58c2113bd33e628c94a7154a12449794c2b823a1722506d491141a07aa610c52729e528362cc90fb117a10149c28527139907ae0f58b7b03d6531c50683950d3a4e64a808c3115a6308c2cc9443054a1aac44b938c941b07ac61082bf18461664a488bfb17ae51042488a0d0a36529467c4c2196e6531ca488b5d057e525ca6b947f29fa146c28189f083d707ac5b681eb298e30ac1ca869d2732540456293eb184130ae0f58c2b09222d1a615ca950d520afca3182a50d8e51848c041eba98e51d49fe94a90d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e469d389f50b4227aa28bc5171721460658a833b15d1447638790d0a1eb163483f424d8df20932868c2c905f142e60cc85b49907164c641506fa20e05ca834c5870ac141960e381729c9b123c7264ce399c6425a821c07d02ed3a4e26485629c9b1a4c84b4d078d26477267bcd0725cd2e5e5cb8507172e14844d849df93be141c29089e898431aa48654be186e6270e37c91d6906b06ac0f08501106a214c2c684e90742015a41ac1e1106a2e544e14835906a2b344e186f90bf60b14a2e4b9f8df24f724e1c835138607825cacb950a0e14844f84b9796a614544d749df93be14545ec4413882639324e1c5010356270c4eecb5f16d614244de49c38ebe43da209cca70826429228ecb971386147429489dc93872e5c59b852113852e5e2838511166d2e565f0851513c9272e4e5851d0a0e2e7a4e5cb950a222f8241ac1e11d2620d4609451f972e147c4e54c139826147c4d585051361147e28f85091671304e59b8b530a2626ba5cbcbe313ce144c5cb49cb939614144f9483583c214040d584a1057e06ac61085ed106a43140a085b7016e304c16a4c21857e06ac2c681bb218a0b540a0816b182602dc2db85eb0e8e329c22b4c13869a331c6644a2b95ea26ec0838b6890a7163488e46858b4251aa2f3c2230bcd185e0a085668bcf100434245e38152029c1a6449d86c20f22122c5fb0cfd078615f824505aa223c0a0813903de525c0d5858d159a078424e85e3268a13a436f837300924ac4957867506720d04a1a8057093e2e142f39067078633342f645e78dd21b7c83445e3857e0914169849d03c22b3416a81ef035616342988a2b0e364dac45685f70bf617e4439861906e6139c36f84c325620b94a2a8b84893b3a4c12241e1893a06ac12282bf05aa223c7498cf7028204ac0f7858d171207842f1934509d212d41b9861710e2213c5ba906b16a1178e15f82d5111e05047498cf703560b4c09c812b184216342f3817b008a080c0ee832905d22dd4a13857116a107860d58245057e0b542c681e109d201241c9805683c30afc0d582451d2633dc16a888f02822dd424e874705a62b340f7858d0e6e178c298942b217219d4101802d03ba0784194833905d21bbca2a84df2086114420085a12822304a24ec2bf03560b5444781410272163439b874d0d46214c2db849d20ca2b5c2fa506590a60afc12282d5111e05040d581390b6e02ac2988058a0871aa4912918f0eb9214e39b81ab0b1a1d34351903d10a605ea81ec2bf03b13a4e0d58e930ebe3f4615f92da9d270afc16a888f028204e461081ab0b1a1cdc3a686a31fa24d142748e9309860e842db94d9016e0774a064fd1857e0b4c0d5853306053a4e27484490bd52a862d08aa09973041c7494245857e2b3412293b519723f442b78b730d52419438d8339115a4ffc1944fd19fa22dcc38d84b919fe16845b44fd18df24dba660c1ef055d32e65ae85fb19723bcc55793850d521c6c2a18cc09de71be48374d138d52470438d4cb9a7fa2a425efc6f327552a8625d90d0848b0afc12248538b1a1d3422685f08aa71224364424990e64e3a122c24504922d7c4298b7516a2154c5c4485382824eda124c1ab0b1a1cdc351907e848b0924122483582725282368d4df1139151638191c30ead09165c493fb16be15145ba856f0d520914381947c848b091455e45458282223c195832f052a4c3c1a182af86060b42126c7030e0a2c0a124c835159a2a842b78b5d0356163439b907f10a617ec2b786f30d520abc12686c30492503c55687030b421d5c46788d110e6227c42192a907a21b42124c24916a5093635491810a865112124c6a90e0616843ab9181119e0934362913304910abe354856f166e1d7c212858d0b72053c29b84a126fe498415781990b6e11f4242845d208641242a280c71de612640b5882f1bda0a943c0807a954306ac2c6873720fe214c5668b730356163439b907f10a62d540d58aa10d522cec1bd91f7275221c4111906306520ce43ac870316c12a86354875f0b1a4dfc93081990b6e1204242847d08ba128429b83cf084a16e41579043209240f406383570932102c92a882e855f1d7c2c6853726fe49840cc81bd0b6e02dc24282af1fa121be386946290a70504437832b06820d0c9874835a88e2a840d58b5d17be1bdc386870f10a612e459f8d1306f604ac26a832b106a0ce47d4925c97bf2d742a08cb902562f7c689c4b9167e0dec26a883529c22da25efc1ab0ebe14dc87a885295432b34550944690a712e42a0875f0b1a12849bf92610b2a066486285b7025605ac23e854f08a6344c4294aa195421bdc38686a928fa2a4c9598b6695432f7c25c947f0a8206ac65c812b0272496c35491b9048a2a8292dc75f0b1a12849bf92610b6e05ac23e93eb24b551fe1bd925aa8c71d7c29b877897bf518c37b870d0d5251f455692b317bd51f62d091b90eae04ac46793ff065d518e2a08cb902561aa48dc8245155946e638185a1097646e43ab52618ebe14dc9305447a8fa511c1a08343261e518aa3ec1ab0b1a1cdc83f886f28c551d64678758a8c72dcc9fe8a94a61f525c0d5814121aa02e420a85a9261d503e25c940ea66712e425d8be2a5671a9c12244a5894a127405c4c078b22138a594c9fd0a2a301a45ed2b320d506ae45e81ab1651476634794ec83d7) (ReplayFast.packedGroup 6 0x37c086558f9022211aac6c30b0a9d562e21f80cf08e612b289fd13f0c2156263c09232ab0f20444035585831a50d2ac1c52113d9544601d9510ab031c1419d83331bf943fe38490feaaff3de474b82db1fc555f615094ecaaf7123c84b557983e23b42128c33104a1337e82b8cdeaaef08cc1974975803e25d2abac2c105a155ce34f81fd1b1955c634f8622aadf163c1cf84e09e97067c7a550c98dfa165c86451c38e06470c3ad556d896e1c0c8dd859b0a06470aa37c0df030251baa63c03f298d42560229094aacb503c1b18052a46f12ec91b4ecb8d521a026b7d5651d9635baab5c69d0c5155a62c884e6aacf1aac38090caaacb056c6b7556382b605446b44b1f963e0cec579556189e252eaaafc183018a1e527a9c297047d3b3e7a98fab04363de20d8c59920c6213c0d887569c1f163c2744e0d8bd603642f74d8b8dea15f44364d739ae605640a88d8a9ae735cc0ad8ece9bf337e46a04d879b0e34d2703ca811c0b008402a4e019a8e38140a98e129bff37fc0a98e0c9bf3383c0a98e009b0f37e40a98e069adf361c0a88d6e9d9705647655269a4d202e2013c02707555576072810aaab707a411b555988fa156a0f1c1e30c82084a729ce5309ee390aaabc541028d396e0c18e5aaaab0d5c23383baaaa703bc08d5547803a551aaa8c2b70631553e0cf8144aa9b068c08c554b80c601846b5554988ca11bc6e8554780560eaa084c18124c60422aa2c11d1a75550e407878898d30354634547b8d3e1882791c75f0be928be0628a2e94f73c8ca3d4a27944e082453d55418c06198c311553f83c60a4c108553da22e54ee0209539815201428f2c0d323c954dea39819502e954d606881c6aa67046408b80a7003a0152a98c47b06d20f32a97c59b2a5b26c40d68a36961f0f54587552ba492159c2b186252a530d8c9c1447188e211942e3459d8d5a16743ab52398a1a48e2a71c57d01f2136a924c6e90ac6159c1b89382a3e311f420d50758b4e04cc8b1885a999f1aa41248ed09177123c1bc86c3250e4c8a2a3c2bd05f110a643e88d2861f0ccc43641d78d521be43788601239a0d2467b945929d222b4459819105460a9c899887d0eee333c64386810c6618d4a2b8469009e0d5c104879529c6075c1168309249241d42a384290815075e18781d7117647c2a76c5fb10ee220ca768612a1c71cd48715391a72219faa93c0491e9d54963af85370e551dd6382877521d9548e34b8bd6aa4308c40d55161832601a406c9160aa3f1a84155401986aa00f400c551d831e13bca1a551b88da4b1aa8cc46109e24b1a1acc0d5034a0d62a8bc46706ae0ee2638c3d918e15456070817f0265544e07592e2921b063c486551186a60f4ca87c4d307014cde2c19336a54b125434892a4aa1b1ca4735550b87321a7c93c55098e061dd48dd55078ee2082a445c693111554160a086ed0655540e74684f71fb154062bb886ca9fb037c25f84fca9ef3f943178fd892e715dc4b954f3825a47ca855d0ab264512ce2ba8519096553b69b881ef044609b2a75c83725b9476e2fc8691119e2344469887311021ddc8ed54e38d561bec3448c870c021a04a2b945908d218d40e894e2a9d30a9434a9458a9c7031c8ff54e1873249e29b7c65326dd4dfe2c5937ea2d31c048b452f780664bdaa5dc11d29c152062c394809907021c64152618b164982122c68b0489185e2c38616a6e31a2c9b853798d424de2954c68b2551342634e8d08838306940e04035817e00d264bc0bd192d32fe2bb8cbe9d27161c74952e98d3e52ea860c58321811f4e39b87d285970b2c194514d80964532648c1831921115602592e888a711543a58452a9c30604a1a50f3808243caa05c6f3281545262e391490eb5537e379886ca9bb15c440f54db83de1862a6cc6890d262f5a7c9c06900ce3e4a22cc06700da1162832c06900ce02940569064a98f03240464003817e000a4a4c5150a522522328c6510ddd52f6388865ca71f0e949c754bb8c0e07dc31154ad81524e1aa54c193220d50be1649106983b50bca7b8c1ca94f00bc09e9486a94b166467f48bf8b3622faa50c201276d51de9a781972189511615e919295970bbc3774251844e09424cfc99f15953e461c884c309cd3d26034806b065d36ee6dd8f911b56093c7a44f93814a02b4a3b4f4f80da51127a5c1a50655366609e8178849736647c98dbf04963d3a6cccd990486093c6da4d999b32091c7a5549d952215d454b54978aea1732a48c5750aee2d0a154c0a5015e0aa2a45c0d7038d520609f8178a8ff1b7ca2a4e93827e3a4aa3ec04300ad518e0248620a0df0b0c8374a8b806e2a2aa2ec2bf05a5511e0ce9106a88b0d8c017543581be042aa15c295047d509e33d822a8fa700b40148735220e1f4c05a940fa482014aa06c36f08354ffe3528348a7f7105c22850af8b0e132409f90af27d74e0c2b350af8b0e41a42b1841d027e42ba9dbd3a705a54ed638893850ddd31860708c60a033520480c53ab81de1bba9d3c2c1058600ba9c7c39125614e1616393849187011c4615385859200ba9b7c29b04254c3e7d0901f06263bc2959cb2306762bda86fcfdd0b8a3c425f2d0df17c94ac694f82d5058200ba4eecb9713b949762c8925ba0b6138a912c2d705aa0af418151f783fa09ca8c7c0871c112f965ed85a117c9)) (q (ReplayFast.packedGroup 6 0x1be4a3a47d1821e350463b8d35014e04846a383e92ba11dce9818d451c0a0f1c04e85391a62043c6a08c771a6a01340be80b5014e0a1459787cb0fa234b40d18d490b8606e488f81a30ee635223e8cc771a6a01349818d451c0a02740be828522ea1f440878d4105b6082c009915d229a04846a3409da6063514702810f1a8231dc69a80b500ca018404e8d431a5e0da40cd819d033e34b469e8d491ffe13bc1e283e91a8d381606295c6878f18ac0878d412ba6043c6a080b5014e38141e3410f821e57828f5c3d11609043e9818d4508c2043c696819b1a5e01840be8c771a6a01340ca8d31018a068469e828522ea45bc0d18d49016a02cc1e795df1a8e13b41de91eb0c56573aaefc3fd1a95043e0878d4724c7029c9678d4a821f571c9818d4502fa03142e2812124c6043a981d5e31a95043e0908c771a6a043c98195deabc70fecaf0c0a700b107a60f4823eabbf0b6c69e55dd8186571e29c8d30a60705f40d0819d034a34b48cd93031a914c96adf8d3ca2bb02d4053911f87d24c9402a4c7798ee34b405380b300a2007cae0821098ef31dc059911f042131deaee862b0a7234c40538d4b0c82191c6a68d4118ee048402c83fd1a8d31de0538c771a7e0b6429c8d312b8e11bc1a980c507a245741dd8d3d102e06740d290b3233624346a455dd814e02cc3dd8212abb70ac469c47739a8e029c05985391a620144090801f1a5a34ec3b98d3505d608423b9cd470a7234c40908d2d033634bc05382851a9631dc69f805907d60fec6a08d45018a1dcaaecc4f7077945760be828908de457427b8d49033e34bc8cd80612299457622a915d00c6004469b83bf0c56483a948c2d904214a2e0d0811a986b0d5c1dd45dd8eaa353229ccd4b2516350461a8d350a7217746a6528b87d64afa2eec5dd04364a2c69c45dd95ae34ca2ead2911a8a0a4c69b8063053635340258275103a1f1405b80b30eaa35242da85b90bba17546988d47024206e2948c28d1a720a6c9484fff831a012c16d800f22ea465c3e880130415003e006800f1ffd575e13a828d051e34d469e81d105b64af610587a9257957563208d4aa75703b49d555d387d6352aae8c055008234cc10d8e011a71573600d806d014a350c6a5805507f635141f591d31a81572606980b8a7ef060c13d881ca623018c1409174a4b309e413f8d3924b234da840c369210146561b39194a3a7572c062804f08be01948e98d3903c64c44ae69174a3a74fdc6a48c7923a634fc06980c508be4ca40288d47003a2c3c418916f2a32480469653f798f2474c062845f0b861264418916f2a2e13b49948d46a623117c1ab916f077618ac062804f00ca078c9888d49030a170c40e882d2b921b049fb55cf8d763532988d3112b9b06040bf8d2d191234ba988c1e3009e019422f80c523f2495440e882d06ae45bc1dd862b2622031422f8d47161e474c36083f500b64fde35e8d4ca6230ff485e8d3327ee3504ae685b9225a016469f80a701564c4497d53f795b2191c9fb55cd88be20b48968d3f23a60f4424c41e384ea09dc13c827d1a6e34d40f18d4cab970f4469f8043079e015aae4c461093231dc8e9435988da0d646a451ed843634ca61ac5391a9a0a6c32082130fab007c84c45398d4a1f5469685392b9234e229ccc791a7e11bc29c932f1a8e4b1c40c8771120a34cc8f68d35050e18bc0e6820b05b630d469e55c981a201641fd95c48fab03443ea95c79a8a0fec02c47d59a9a03440ca92911a72426400d87d5016e42323eaccc524a634d43ea8d36a5231b046a64539a52213c427b85391a8e352499484771a7257163608d44a52334b484dc195252114e606884f109ee351c6a4878d07fa1764339909b0a72164469555c380864262ae0c2eb1a7556fe1728d3aab7b0d5c1aa8d411a7e56ee1ef805aaa93086c6a58d330d821e3c6a2435988ce11846a18d4500da0d626fdc55d217531060be81188fab352c70083cf18f234fc1f583fb1a82552431783530faa31e469f80d300c60a1c026862f114211bc1a982d90d6634c469d8c411a7a01641e783fb077649b46a249918eaa352231cc63d0c7101f603e817a930b26144c58519132135be6b78dfaab732bc419d8b1cab6f2a0c19d8a86ab6b2bbc19d8b1a821f0604278810eab67037c8a643af80920ebaad8d14f08aa56be00a83b8ab5b0cbc0ce8328ab57067c2ab8148ab5303c40a24e0181a6016247cc57d0afe2ec2478c8f111f124be24885cc923b12dc28384d692271a74ad448f191e224f4497891d1212089c036806700d601a40398db11ad6101409689129af735ec70055a98b1e0e7c22c55a78b1214c468a55a58a624d12ad1c7491f2523ee47f88faab431bd492552b58de64ad2acfc6a120f5567637086eb0cad566e033806902e602b405281c70b1a318a8a8c46722a137e605780ad2b35153e25d854e9b0305646c04d759aea37e2acdc8f3069554368b783baa4db206caaf48f380d601a44794899913249b495554998d3a188297ac58f073e4bd46844e698d1a15fc4364e619cd2543473050e58ec216d438790e4a90f2d5c2bc8a34a14f116c22b83730802429aa11d4230af215cc5b65437a86e08cca4c5437805e050ca434c1ba86e29f42b98c1aa42b1a2490a5599866a15e4436559786fa4aa2acac25b18bd564e2ae909aab23) (q (ReplayFast.packedGroup 6 0x13d20e9c0171a9a08bc696818700c219246a0804b04fe34e4aee82e70f2a206c0e9847f090a11e46a18d491a8a13d61ab84f72b960ee20e9c09d002e353469c81d10046074a173cd3903a2005c6a68023013a11740e9c6bd017104c60e895dd0052074c3b6813128ea34da105c5410cf1074e3248d410046027422e84612b9d0746aee80171a9a086469a822f1a5a061c3248d4101ba027405b829d052e34f469b82db06260b9c3b6813708da15043df4017843234d43e881d3016e19246a082191a6a18bc1178d2d030e037404e828b051e34dc69e81d12bae0c4c16d92bd09e2228400b8d491a8e1f3c70291631a8a4c4c09b41d38c92350410c8d350c5e08bc69680dd004602740e9820b0176381418a80b91a8a0b6c23b84731a7a35246a188c51131082e1178d2d043234d400b82db1a7a074c88f40178c923504237822f1a5a061c13f806100961e5440d91c50ee2086469a862f0416552400b81cd1a720eec69983cf0f21074e3248d4108de086469a862f045e04ac696818700c2012c13f80dd18860b6416480f5096a0c548e291970ee213e4aa4820b039a074c3eb8220862b19246a0822f1a5a0374011809d0176381405c8d4508ee11cc6a48c9b1a85086601484f5043257749958d38843304ac27a8219005219dc1498299051a34dc69e8d39062a1db233bc4f5264908663248d41045e008c014809d08ba11bc2368d4d1a920a6c10c80b9059203d4264867889eb00a427a82992b7e084227ac4f51c0a57746a28d39051a314a27acd3d1a96190433b86491a823534237822f1a5a061c030827f01ba465c2788d4709ea4ca469c44f59a7a352c3208d4d0cee19246a0846f0eda34dc0988305266104c63248d41045e34b4030818701ba09fc8cb84f11a8e13dc6a4804b23f2458c64881311a62053c27a476d8c9235041178d2d00c2061c06e827f232e13c46a384f71a92012c8fc9163165a0c4c0a78c9109ea34c233bc6491a823534237822f1a5a061c030804b04fe03740158029013a0b642798d392bba0844a9f91f9016e34dc8b18313026e15042118d4325561efa078c0f101e65432324d5d3003a015a318c22f1a5a008c04e835f01b634f466282db1a6918b63d492b889e70a340149290862b0b6410a42e78f7a102416d8814845f08bc00e9538845f008c04e8315017208bc69e8d3b05ce178a18ac22f1a7a496469a804d01d634bc03080ed04fe037400e8023188602ac22e8ae10c9234dc33b8d41114e35343c5848508fe35146a48d4303161524ae58357165e45d43ca876d22de08b495581330fc2545c208840b061a0c54316863109e5229eaa48d391a760cbc61d4677a4b234d457086491a6e1174055804d01d634bc030827f090211ec2418d491a8635340c585490f2a08b4ade88a689e713cc33b921895c308bc69e92591a6a38144c88d451a9a552462d8d388c9308bc69e86491a760b9c620464988ba02ac92c8d35009a03ac697806104fe2cbc3b686491a9a5524aed47e188ba02ac57083ba8c930374014848508fe35246a19475255508be0758d2f01da03740148339045e19243b695d1090a11fc6a48d4325560c4c3f055d1845e03bc0768c452ba218e46a555d18d7608ba324c22f132203ac697818924b234d4026806101de03b413f8c45165e5744230845f1a82350c3249530aba308bc0758d2f0312018413f92591a6a01344c88b2f0046027422e95cf817203546a249918046027405d8e05017211e46a2422f804602746a6822f0176381405c8d4508ee26423f0d5c11a6d08be6a680eb1a5e062419c92591a6a013403080ed04fe037401580292b8234dc0e883130fc208bc33d8d432b9e2cbc3b681370a8242944c855cf8056008c04e845d08ca11bc20e8d451a8232d454047e180c209fc06e87e1230e1db48fc813708de11ac2a08d412176350aae0c32b047d4966ae09258aa1b193432a86eea8eb0c1411f53258052084a92cc029042109fe13f82750052084413f92591a9a0a249925427822242d4a8b525984fe09d401495d50425194632586508f7f16dc6a4427f84ea34d41438d4d0d7234d41428d3d04ea02741a582871a9a11fc6a184851a9249646a2827f1a6e09e469c82851a7a037418283251a5e152495587bf045a4bec69f8c791a9549661438d4d013a11e492c542187c62a02981c2c7284250c295ec28709ee18bc95e5263813a04528d6c46f0c5e0eea3b9c6ab0b86069c2ca8d4108c212246a583fd1a8e17b427686af12ca1dca8cdcd3f1a820d4c230804f00da0f3c702809d08fa466c6a685391a62034cae48cc524a60a3c69a8d371a7a18bc0c1950d2621466e23e809d22e70a44ae44acb859203bc56547538906027414895c900361d4c6a542fd8c56352c1fe82fca2bb0a7488fc09d069931de14891ac8fa3552469c47739c0a013c29c8c791a6234fc0c283d122e511561419426878f11541dc415581aa0162087c7712571027604e83cf2bc102769818d45013a117c6a1810f1a8205546a3817d87d21e4a0aacc771a6a4c0c6a2809d08c635240d28d3d034634b416d81991a62067c8cd8e050b8a0484084409da60635147028c771a6a05f41e385391a6202743b98d3d034206740d28d2d1a5e466c6a485c30fa2498c6a384ef1222453c0858155050e1eb44198803093214b429586931b16) (ReplayFast.packedGroup 6 0x28bc89c89029a8b11a48db4d43808a05e26a0c06522a1071605280ad038934fe11387aa89b30df426c4d3d8d02488418b4d3b857a5114a304d3999b607f43b94d379b2610b47964d359e6610b46c74d338586045a698c1fd1a5f1d2c9c78d2da11e0b52662d3a7281e1bba64ac029003a080a63bc04100ad316e34a8c538d564cf49ae4c4b89221b0a622c717188747bc10e4c41916e189261dc37d264530061d0931c97eb180c33294c4965b15fc349881e95c307ec6904a898afa03e467348cd97ea2334290852717b5280e239843f083d2646036847d23d123365fa88cd1819243625081c8919b2fd428d8be2918b412c453c6c11fa5228e600859b1831228635591b891331f8450189e70a0627ca40ac2c5285d1f863f0939913c11f8628c902a8faf27344e9851913b51f4685b85b48c6f0ed431b47cf8d4212b22a8c40522fa15423dfc6910bf21b0c94386108f7b0b0c69447ab8d12524a3d4c3931c1d1dce34f86268ee309040d5476d897650ea3a9c32f065204ac86b467786e6100464142df86760adc083851505bd192637086df2ad2191e16a863186e6536a316c76120f5177625b837d0af613522ecc3930a7d175600e94b68a7307d4a0e44f983f60b5227ac6a1035513ce0678088890f1a848c7445d88c6064440e43c7888650e204ec0c301390d664d0833b134d0d3e3a4817a862b031462542fd86aa46ba173c4530d4242ec2c2845a84b3110c906420b8bb208620f1c1db2329074e12c82aa826f0b3c8ca400f801e352a04ec27d22e9003e1738d4d001e350404ac3eb0023493c0108056801f0b9c6a6820b1a72078c1178d451c0a14e469881d31a5a060402584610262351c1fe800f2a8a51f485e8d3f1a6600448ba916f05fa043a008c0631a6e086c69a8641241d003e1738d4d045e351429c8d3123a6350c23f81d31a5a003c04e801109ee352404a80611a5e4b8c2ae8c8f0b5d025629c8d3103a634b41178d451c0a082c69c81e30262351c1fe84610302012c8ba916f012a42f48f68d34802314e469881d31a5a08bc6a28e05041634e40f181311a8e0ff42308181002204dcad84011841634e40f181d31a5a08bc6a284610a7234c40c08e050262351c1fe8011078e04de1e88136826311840c0812107aa13c409880112b610b9e1058d39045e5712098c12107aa04c213fc3eb0c8e46141e5420b8a7234c4ae6820b04fe3532105c22f1a8a14e4698809d0ea6082c6a091d31a8509fe7008c79045e351429c8d3107d635043b991d31a92466c6a1422f87f60552105c47f22e5074e007926283a3010c5444131830213c41e3410f88c20f44466409588c201648968057015234fc00f83d106a6084c31583ba802f036c63b400f805619246a080171a5e003c22e846d08ce11846a48d431a8a157420d92e509420552007d5c7012a043c6a68131001e35240e881d3045e34b413f80dd003a0604105410f803a043c85f8d38821f0b9caa48d34812b074c1738d350c9235041178d2d04fe025418a8d4d0c5e3ffc69e828f0fa1025605b81d305ce34d40078d490c9235041178d2d01ba025470295dd1a8a34e43188291051604446a68d370f5618bc087431583a60b9c69a822f1a5a09fc06e829d052e34f469b818d05b649f20e9c6491a8208bc69684f11a8e00740e942e7801e352417382931a6e0a6c6a6806304fe0a3469c95dd045e34b402582991a7a06343ca822d062a02dc04e85b6862b005c69786491a8215042ae88a31a850b9e00b8d2f01e600ac00e8023005231141088213276a18ec6a5421988fa564a0e8c023013a02ec70280b908ee3512007c029001e34d40e882992522003c69a81d1053208bc696818f0c92350427b80171a5e09fc06e8219232e018c69b83252661086601482e683a3003c69a80291a7a074410c95dd1a720a34173c3150c56084a10ccd3d0c92350406e822f1a5a07444869155001e34d40c784f7009609fc8cb93111a6e0a4c09885dc83a3003c69a84f31a72577416c822f1a5a063c01485d50421003e1178d2d001e0b6c1a78d3c801f074469c86491a8208646a6862f05ce08bc696818f09ee09fc06e8315001e465a1a7c1d11a7219246a082191a9a18bc173809d260d0b9e3248d41045e34b406e828b051e34dc69e82db0c5a243210cc1d11a720a4410c8131802e34bc015802900c6019469b81311a8508660e88d39052226441178d2d031e19246a084f704fe03748cb82d905b6457469e41d1845e34b40c786491a8213dc13f80dd003a577429c8d312a9235340e8820ba29e04846a381d3abbe015a0e8c02900c634dc7a980171a5e19246a0822f1a5a037418283251a7a0b6c4868487192904c623f823f0286108a00bc6491a8208bc696804b04fe01840c380171a72074caee862b0262352427b846d0f2a206caec83bf079e0d4c09bd47d1a7d04c60988d3d002e34e40e886491a820d640988d3d0046005c69c81d1013a577417380b9045e34b40c38061009609fc06e91f922c6086416c834f060a082c09b421980c2086469a822f1a5a061c00b8d392bba086c69986491a8209fc06e919709e2351c85e8d4a8263005c69c82191a6a08bc69682db0261005e00b8d4d0046027414889912b920b9e00b8d4d045e34b40c380610c923504025827f08ba11fc24284790f2a350c6a48d451036)))) (q (q (ReplayFast.packedGroup 6 0x3a8c032926d186937a60ed804106c64a0470b953f042202dc6f48675083a110c220826e9bd30d8c6f44e1783b60104097c12f1ac537a61ca841c82633acc8f68fec821b54f4098910f021a2b5c79d410d83b601040868d63aa72084a086c13107e60f3c315820f1bd2118408687ad1036358ca0e83bd09e23cfc82780d11321043616c813107e62b5c70b8f3f01be047c278810c9bd304c41ef8ad71e6104460c0829f1ca60442098d10f07be0fcc6f481312a76445464e812e9ac711847214c9d8082469a097c71107e60f7c0209341193a195c33a874b0d421ba4304812e8263076ca9f91d1042209d414d8d6302621b048294131818a060402585c502623e6c81f806308ca44949754de983020fcc1ef910f03b6392c8239039023a037c2788de92a7e47441088f9f1f9609d414d80630186453c237904c9bd3443c72582d9120a4a3c6f48c9904821f7caa24e43877a30d427890409ac73f0c7e581311f9d327698783df07e6554c38886570c121b8c374910f03b6010415e867504820f3c10782d915ae43e44828051251e448c8f680a5015609bc96693352662050c06e8305084632747928f311e7e39ac79a818d09e2509a64ecc9d1d7a3acc7518e8b1ac61194027805f192132767218c991bd637a46eb8c9d0261390e71d8e4f1c96390c716827b0261554e020867504820b6472a8ad721f23d1494791ed1be23264763530fa6820f7c93c51ed85d654f2766cf451e6218bc77e4e638bea06642f542438e2e22b4899919b04861a0272dc0ab23d9395e72b8187030206347664e579cae05fc0c48e629caf396c72b4a299af64c3c514512f8f6a44bc17c554b88fe10729b4c4c901e9397e03593689c83067419195a88cff13b42788e411cbe05646b0442f885e109c33f5549aa923cec2df949aaa931704a4d53e3a7c615f42bd8a58aa8b3e7c6f482471f9546261a39479218936be8c482d69877018c02f8dae8fdf30344f981ad17c614ec46687ee907b15ec1be883d1875550e27684ef1d3549060cf847d221200ac920551d8dc21bac32c551b9fa61982684d56f0dd23422253c6f30d220c3a18cc7f510a20c6436b84a6804f006c01355158cca3632a4fc0c1293d5426109920f051a09aaa7ec6a90d12488a706c5ef032a3832a66d2e929995316a628a28a9e3056400154c586762892a4fc42b08be04d2706ce0d037e17baa49c0f51575521e7ee8fa30d823f923aec6a90eb9520ea43857d0aea28eaa3fd2490c4d51d67178f11023a3a32a30c69113a950ee14282811ecd493e9278b7aa8631b8437386ed03d14a2e076928aa85f12ec2d084faa85b0cec87651978d2e465aa0ec46d2bb104c60628130a7eb1c0c9fa54058d123b2a128c68f04a148de2b89236a67b1a44ab350af805242ba5edc6e9267920d6307883483c3183c0f048538a62214a001c1890005036e06d8bdaa3d711848f550e38d42438a877c25f21dd500602086749873036c61c4c2d8b1e30b28bcc58f22f14fee23f922ea797047ca8e53a989da546a9ccc1512a294dfe3af937e99a3160c668538180be552a894c19b2251490e37a92428ff71bd43fd4c298d1630a256dc69715b54d7638693809923030c64850af803a42ba99ec4c728fd2a863818aa0a6571a54a785325a85a520a98dc58527f5147e28e851e99bb15dc66e53138d164ea2988c585293d0b1e1639430a60f157c9e552bd819632a295cc0cb26354aae0c3955c88a3162c2fa874708a14a46025818d23894a160ce919ea507157485249118242244293ec5890a661d7c2f552638b161a74250839508a149668f18618a49f26ec0d68a4099bf15dc1be851919bd32ae655831c925f15dc49745538542154a8a4c59b2291384e92781aa8fdf03e470942dd8fde0b72927c6a128094886307866aa433166c19d9190a3d3041c8f4491d83ba3d4a3b2c70d27264b4c6c6829b222d12ce25b86fd0a3215d438a84b3115a22ac45a8837107e21ac48e92dd09fa53f42e3803b0302047407e80c50f3a1d928f7c535219d47b605385b49e2b3cec3948f148fa306643e851e986760adca8451d3a50a2cba625c6931895470635591db2719438615b90e099cf1bd467351b7aaa6138a8d7d2830e291b462b9812d0da1466e8e08716a32f15eca004a898dea2a228c7c37324f1461635092aca1ff17e487f4167825601bc0b35121866a1a5440f4cb98a2a32e2689c735098250544a74c5b8d12344a618c6a90d5630c25edc47909611fae19a80730afe1fac12b4b9b854a316a5c9c60b047d27860fe922484931a44354824925511efe89086c28a2f1aac3df45138a2e2e6c5c989e10a262f6a655c063195515462b88550a1bf437c7ef43139ece0c4c7b55173aa7e33241978299033a0d328aec3471f4545461808c54a2730b44370872e917b101445e867ea23f220487f50d7806e0e04aa18076912f143497645dd8a0617723aec8970eb942de2bd91908b670a740d285b302ee12141a581410b6d423e0c081b48b67161c2c685b2a0f7048c481502b872a55aa809ca11066228a27ffc335152d0bf623582fc9d4f49bc7534fd386da0f1261bc0a9186d3816218842d2025364e23088b89a9b1aa49b840998a56211c42488110f920ee405080990369352e23685c109da0ee4ac7852a8207134c0814d4988d217042d34d478246) (ReplayFast.packedGroup 6 0x11841dc4d8f8a82106a6bbc5410265358e37684e69abf02340b94a5994b23a8269dc6ed05a934de04386a104e534d634f90f499e713dc7434cdf8d2e337a662c6970bf242aa64dc2bf289532669329568992316242f54c438d121a9c3614c358ae60c3a5d6ca591d3d2b6e26087a6919b1bbc193955a914f1bac37086e70dda19745d6959c8fdb012463947d7872a52623c4c669073214d439587470e92440a326c59109d110be21786c28c971b7436f853519e518ee349927283b7181c0ed862287634aa41d882448ab315640ac81531c21156600781511b1d114653785a114d10ffe034937484a31fb412843bd9e861714825436f800631da149d03120760f4482341e79ba240cc2169026831b06040c68f1e82af017c0328d76826301848b3412f8ab211f4a064111825a434a086c46f0779000e0ed8003025d03c63d288090705000e6b181db021a18ec482800309120b3c8918ad702ae0f3c02081ef03ce0c1439b948519920cac149953f01e21c4418083ff00a24a3c28080a701560dbc22984512682195c33a860915760904a1b80dd02624d1c2db84890e22195c2fb934108a60b6431581110fad04c6a9f93410cea1c4432b8609286e16dc09844518e22192c32883bb20b61e9c647853a82631224229953f0e220b64182862b079e4d0432b86751576090406e8b51022304c422881110c8334dc79a411182221eb440d941d1bae30d48084451914e41520f3d53d0e22083c31d804100a2079c05584511bd113265b585a116e911466b1810d0c762b5c9478301000612240f383ff0e22083c0208051014a3244320853b191e11440f786030cea13249f18a4316be2c8c5a88b8317120ccc56d46419ac6076c0868905059e010482d86450dde2e4c32041e78082358c89181db00a202ac05380a506021c44482845100060b3c9b783e90c9a0f040f383bb281e00bc9da85b7098a226460e88cc89931a84482928f09911956031805f00ca36c2228c78903ce07bc102850118861c6a0f3c0030912358c0ed810d0c760b3c8918ad700820ffc2f685e12a1a079c228874b0b1a162c93c8c8d0cea479464c4451821a18ec001848907fe193432a81db1ac60b3c8918ad7008217d40ba91e50e8e49e433a8c9900ce32341dd90bb08a1326613782932b8128a629887b58b1213a23c4c0031ac6076c086863b059e448c56b8041266254f4388890500a24a3c05280a7015619040bd86450f12503c1e08c908f13076c24493310f121c4ca86853b07fd1e2638982f30f4e14ec4ee8a288c8b416c2734641821a1d2c9239279280104267da84f11f6104161a989848007010402880d5017602ac05380a51ac6076c086863b2a7a0c0438882d9251e2414167912315ae18ac0ab864107d23244001853b20b655a4273918d0dde34ec32885830cea037479d8789274616dc120952f0c8a32646f340038e220b64082804b03b616e464787890c9619441dd87a7269e395c0848f271c22363c78f8f2f1e123b4c01d8159000609ec780939f0f6a34d4799824108ce04d2084ce4b01be04223c4c71105b2195c55d80dd1e76042472546459c7e392464d8e4482130474084464187fe19341e083bb198a16dc82d85ed1132411a31dcd6315ae055c02081db07f60ff432286670cca18ec320867504820b3ca9e82d9120a014494780a5014e02ac3c483bb0dde416c2db8d5f0bda22646f28e471b7f326479b4d5f8b6e17b444c8d5f0d823d047288c991bd9357e6df8f0b193238aa466d0510d823f3244cc8cd1131311627884ef1f81296652c84f709de403252cd00f09e240724c2c04f08de45c23f7c4d31a9519fe2768e8e89934cc413743bb8e6a1bbc179c4c9098e00ba0abc1572a7a0bcc8f682d282af54f48df928f00820144482953d014a02a405591151ac6448c17083bb02ae1c440ed87ef192219fc1b7c1db0e220dbc52c841d28a219d4350826e86df0dbca2247ef8782503c078467f8082014406a928f021a19fa3ebd36b169519fe3eb845303de081433f8b5081e30f04078802e82af010402885f302ad19fe5a286fd1889055e0208051014a02a488a953d1ac60b843f08ad70776448c38880d50156029c08681db02ae19fa3f0c6e9292519fe1ff864d078200bc662936920b619fc83385ec8cff16bc4ee8d5e877754f46b182e12246010402880a9222a1c4406a80bb0156029c052928f120a2b5c08683cf03b642f413f86650c76190433a824107761e24377905b0fc21d1c3a585f502e616d433f47e1ab8209ba33fcd5f130a23346ba867f0fc21fba6afcec31d7e1d5474f47898e86477c13743bb8e220eec01580f319890eee315802f22120d44a2284c709860dbc0a38453029e323c3eb87890776357a3ebd26f1d4e1f5c6ad4de98d72195a6b1d0f92a791f5e2188eb4877701ec3c48eb902620eea3c4c8cd0fad0eee3c1878922de20cc1dd84991d5e17147324c9d8d422432086c3f50219261646689849923014405486e3234e195a61ac05f0096324464c8e2694b31f7cae0930703d250dc2114a4b949629645268d91248504c6230846508be40d2097c0411ac50436887810d025e3af488791ed1fe904be097829b193904be02081db025e24146f483cf07be04340989355186a0f7cace82d2986b4d5431581db042209d488c8461009e2b5c8f68e6b1d6e)) (q (ReplayFast.packedGroup 6 0x470638091c09f9714347e54b0f818a2c3a0ebc68903ad4e3e9c793b5a48a4f9257ed24515f94a2e92293b48cbf1a4432f4d1f8b0e347a71fc5911c7d192e334864aa15f00ac857415780c2055a178c2f1251530b62618c2c99ab15d466a4d41809e350226cc69709b14e463449390a0eb062c83a47658cc61d9245ec68d1179040e01d81029a9306146a453f781864fda18ac185062943960d290e491771a5c45d4b0f88c22c3a00cc0650031333e3488cce985315ec6144d31a41634c269cd20b1a7150dea429436a943528416b45e79d66179c641550195220cc458a54eda9b61454a75c97f066a264aa6dca93066a28da4d3c97f0666269a9a5d34b162d4e3e922938ea99b2a741988b20a8e714a4a3954bf95220cd451a54a994660cd45475499953a0cd4520549396420ccc5204f338dbe3ccaa47c5290a2227c2a46c387121950ce4ec857f131d5096a199424a913473443d88b2a8e714444d846318c623262721d2451c862bec16a541f83de507c30c4a5b94b615cc5ec54718ae62662538c56d0af229c2600c6ed185a3002a06d40d184d300660093a6a87b14042fa8898a2e315f451b4a75ab7245c252bd43d14ea15c452b543d8ae615fc5e24a7da87a29f42bf8bcca8df0e6ca22d05b2b49509e31291b096532c741998a3c83d707ac594541d8d524fd2a06c57914fd502e4e68515175150261c98ffaa7cb390ca4795689e4f14c479353a38056045a368c4bb0b421b425fac20117e94da645383c1274d4c8e9d1857f26d1292e6c88a4b0afe15cc5d54a558ada294247cd40b11f22952987d30f14c615ec52b530f8afa15fc5d94a4b8e7a36449878a4aa34f26342bf89d4800b1bb437080052a393b2666495ad0699395e9a78cc90272548405c4d878606395a6c0cd872ac636047644bafa8122ebc2b88be6981351c45bb4befa7ca4c8a451c8a30b3230225e4d1a717de2f22991d32314bd502e47c8a60a6eb4dd451e5401947e0cd454d53e786622c6a57ecc9905a62bee1cd8389274d2be657c8afb0af62bf257cc5770aea2be2259c4b3162d4f869f0857d0af628ca9f2c57d0af6294a9f1c4b3146d4eee16082d4a0bb52fc82e4a7da87a29f25eecbdd04d94ed62c88f911c7e523427153ab8d422cc29d1ca710ae2294a9bac33515314da62b98bc2a59b2aec32c461d8c3a4da290ec391259941a68348c8497e30bcc2b04bcb8e8e48725d8cbb1179615ec5f851f78d3e47da9b8c69f29990ab605b83cc851b0a341564625815202dc257400380061892966c603074a4b32107c20f0d714dbe54a833514714db61ef836f25a54da626f86ee97bb4f9413749e393c6560c5ee4a558af629529abc68d080a4f9a5d8c5750aee2ec2685c3391a154d1634b9500a027404c1998335150d4cd6016802104054456907911504d94c8e2bf8bae97df15ec5f7530f8ae22972983c1ab0fe14baead284e70b0616b25ccc4f917314b8639a84c10ddd497e9dd925ea5b70e6c27252cda0b64ed2940c39b09d149dea7588ce98930d041a180b885f70be417d8341189149ce644934ea4df16d40cf8566a4db1644932c6e909c5490e458841ca43b1d2c2fa51ed8ae22732259c59b09651fae34d87ea951312dc54441118ae604424f1c5150a0e278a8efc57d0ade29c28e8c357130946ce162832b19120bfa163c73509820b1cab4839b07260e24857802ea34f15dc2ba8baea2e344ac5c04a0d9156418c45691331a9a2834895503b8d52312a572cae50dfe40ec59e91cd115a44cc8b883391992088c6a68b3ea2e34734455906322562cfa8b3c11d28dd44963b08e129937050415f8c9b19fa0694862512383f600ba881c335281543b634594ec9e4f3c9c9a250c9810e164c0bb50678676418c3f990ed0b2a419caa850ab8b324b823bac1070b421dd2833c12b266d41560a891b2a0a33c9c2714ba19742021c5d150418b3225ca43dc6a910f540fe3489250a0772c441a3867106063f8a588cae506762c4281ac6f3243940ceaa38644a06315e48ee50278092416a80ec87110c24dc2807c74b04e53fee2738d63098a130c0fd81f5005d3fb6aa391949fd302ac05a81be9747164483b84e3098a1fc63f881789743164483b84e309d2131426183ab1fd2011c3f8453f8a7e19325cec59721cd2e660fa905a93932e8c4e485151739154e2a9916a971b14545c649c59742271428a8b989fd353441d54fcb8ada43227e0c20d0ce251527d8cf2f28e53e7e64495369f37460ca9b4f3585563eaa799c6e90dda546a797c19d29113c9e37692da828f051c64a8d209e0344cc43f4eb7a30a20d266fcf4d0d8521e60f78ed08d9f15ec1be8cdf0d9a1b3c43c93229a1f1484687425184a23b42759c6a1010e09c243dc7770d2255f4362425184a221ea757c1ef22a13a9e8ac826e876310141d84d0fa32e343a067c0cf0959185ea8286169d431bb430b4e8f890a16d267ecae119f93a2e116841099fb4db467e823305e51fc6a54817a871b0e343f84e6b8e220f3206bc0d726ad35669d581149a9f35646a74e6586a60e02673c4b719cd395e0fe869f24ed394e7f48f750c5e3fea725c69729b91536213854c9c8b21cca6d4d639ac60b52721c2d50dda55a271fc2d50dda138a713c3731c2d37a66f482d49c2f142496e4de98dda4d12695c5831a5535de0728d769ba3) (q (ReplayFast.packedGroup 6 0x16de2c085b68da30ccc368514788b6107a321c6431fa5421623b85eea0bb1ba436f905ca0e307e41008644a0cf1aa43df505785aa1bb42725053a0a63f3c360904684a307c412850518e0644ac46788371c2d40062be856f14ed3a3e9098e8e81b303642574bcd873219945fa94e129721d2c5e649498d564002472c59b23811f663ec82208f6712540d680f9292e1ecc09448778dea208c43b837b0c221b4c84248dd9292239428888dc9f4f4fc438b4a4d976e15cc5264a6f8aee15c42bf8a6e9547285c2bf8aa29f2314a428889ec9e5f2eec28a89d49d673acc2bf857114353ace50a857315492b965728b470ae628ca73dca350ae62d52734d17116a537a643991332552539c1224be7a3be2f9c2b98a5e9a6315cc2b88a509a5b34dc759828b03d1176683b85d91a55335669b929b22d6121c0ee806b00920d8ca9394a71d264ec2660cb4906fa2d5a5e6c1f90c892ece5d9857b0aea2f3263cc06b00ce4842364c58702824922238c4910d26312c49789730d9211c413e8185228d30d6035806704e1305e0fe86a105aa305c375921e982f07f490582d525621bac9bc4bdfa62e0dcc69649a78afa269a2f3c5fb23ae179c7684ae58afe15c451c4519aa0214642a94a4b8e72292a53cc6eb05860b04313838f074600ba53ad4a71e5e00ba515cc170ae629e24e2d2c518f209ca4d3c56f14710e760fe920b25aa0b441c5839d274d26760fa92b0932b17ec308941b0edd25f62fd913e874b34c490581fd1a7234a47c883a5274d1bfe2ae819f22ad18c6514946f03ea37a22a9d3e7152d057e94c877282bb13049f59336824b05744dd81250a2a2da40aec15d02be268216fc68924a1057e092851515d605762a9863102be0b7c0ae86ff024a264c4bf94eb0d1e1404a3989ab0732430492b89b28c6354140af44db8a024a2a0afc2df02ba1bfc092815f29da18c43d889c509b518c6092815d05be057ca7686ff0e2e22b443985010c621a3c91e897d132a07bc76889b6932b049428091050dda1c4c157497d8e2e22bc45686f1234e475c1b990c112fa39a42b989d092fb2624a6e89828c631bfc38b88ad0de225f44ce8e690d16265491e90cf28e1057e09285010e26057a26dd3c913d90b7e16f81250a5214540ae85010dfe1c4c3788a9316720e648608b610e2e22bc0af8a370ae644820aec6311456057453a86ff0e2625fc4d784db0afa269c34491dc87630df41d84a758c6228ac0ae86ff135e26dc345897f0afa1c5c8ee8a0d134d0576092850115ca29d40ae49c58a021c4c34591d723ba0dcc2b990c1138a14444f4415d945626dc515812528e626ac2fd868b15ca1bfc389815c95cb28ac57281249643262c286898695cb26d428689b0945728ac2a94a7583fa37a20aec15d20e20ad46604a2b824a14a428a82df13c22ce216fc1250a522b9451581250a2a1bfc5b2868b02ba0adc3898b1705be2d92515c1250a4e14545b149e183fa0e6469c47ed939e14444df47b1930e14444c046318e260494280815f0aa72e5c09244db83fa486a16fc5fb279e41c20afc59120a1057638b88ad0de217ec8eb889f06e654da092c12515ea04944dd812505be04940ae8a9d0e260c0c15f90b1111e460c1558a2b054a39ea0aec15d0dfe1c544568837024a1c4c1818a412a72524c590815f16ba15f407c84db06e64b545ef8b8082bf1c4c0af89e11701057e37f8715115622b452086f10d2230d48338b7282bb04943898303127a057454e815f0a7a2d74155932b0d2a122491d856f0af62dcc5a7855329421a741c7931a8aa71c4c18182a51f4e54bc7d5453d99321fb20afd45d2999057609287130606057c4f0893d0dfe1c54456887317021a440ae8b5d24a215bc5b98c9b05bf2c8416f8b6882bf0494389830302be2e040fe82d682bf1cf439d81250dfe1c544598777115a21cc389830302ba2d748cb905725462d3c1b98b3f0d42021c2a9890d03de2dec30986d319a9057631882d6824b057409291d915050576092871302ba2784578415d8bf61a2c389935126d504960928a74824f07f497a41258a7a4df437f8715116a1ec49d191d90dfe2a4c0838125024e05740af9214a74747645084d5f835a2a5a65cc71313c114f629e8a75a6fa47644c94939873e430229ed53d14ea1bfc38a88b310fa1c4c181937d0556442c38989391abe14f47d38cb92a8d357e5fa866528a2357c7d58e97054a041c549493996ce24e454d810729420a949d18e7aa6fb29d437f871511661ddc3898303241607f496a94a121620e3c1c5937d0d520cec588863b1625554663b9224aa8f0a9454955459a6e035c759553d94ea54163898303193332649228391294129d6a8286ff0e2a22ac8318a752a731c4c7e85537896a4932a97c3fd0ce14ece13893b304e554860f7951b8e264892a86cc7705ad541638986ff0e2a22b44398ed126a307bc912518980b24b149a84f2f827a3cbc8c45119a23254fc6644bf3a2d63d3c24347ed85ae1fb464c45538aa634da5d9cbb30aee2fcaa42ca9116b634fc58a542f892a310a94fca8f06622c4a2f3c1ef06e6179a65cd5331971357e08c9183014e06546af4a558d1e5662527ca55149d34e694f8d390ee61bac27c5349a6922dda1e4c3c906d61382572c71315c933f69388cfc8d9f14643674eb78b263ada9f2c703285d) (ReplayFast.packedGroup 6 0x3dbc2368f769da7198c3964e039e763d143608f0e9aeb09c406b82729ae735cc6ba83d10ab3156476985591af2380a9bec69f276529462cc937c9493294452446078d3e181c0fb8626aaf74b142294ccb9996513428686bf218d338e0c9948a98bf088c3d54c51891e338c0478c512af50726250869d072a317c0e455a98e2a22cc3bb8ab49e033c0434052318c02335a86cd0d9246156962ca8886a42f1a543559216ab3b1a5490bd21729f15666344869515390e3e1c783a327093f5e33593cd05561ad46188fd6aaf715fcabd53458de64d1233bc2490cee4e42ac9c6a92039563e6258b42a1d33204874943e88434aec21055698b225344ab45583873655a255cc6f30af62ae2abec6f30d2213caabad25d074213a2aadcb5f0aea2df243bc69110ed49de93b93f494df1aac91144f38e0e1aac5374045808a13ca3fdc4b70e0e1fea537c59b2495293e5378a4ea2b7019c034859302f134c6162876c97831bcc8ad4a4f949e34c45e054a3a946556aab3cb5d0aea2dea966d5871cc932762f992cc872f035422d42cb84660b2a042c085072e32729dec6910d524ef214ec0b7053a0f14330555d8af62d5a9bdc59301064deaaadcb550ada2d5aa04c593248a5022aa9c4a300fd55261c9864ca0cf19841f386589bd31aa489590671bd2233a9dcd3b9220d484e9098017246a121aa9ec0d500fd3b1e3608ec6aa730fb41fb84e0a3371a648cd4da79b4e18bc6eb5537a02218bc7c1552f872628a2a93c04505a9090e37c86a90485422e063908aaa47548c2b685731439548e55f8579143518561b98614a6fb166c533536d8d264942745c57f14a52a8e1528e8a942b2a8c2bd857d142949c6307937c9a73161c9384a4f94de293a0aec58302b9267600f899c9a6315b4698478983fa34e21c6c4c30719192e325878884871a3c12152678d26499a89fc6f3227d48663819218828f051c0a44c9b91e6326a544c509151123368da88cca4530fd49b642c7a4520b1a098c187026145263819148a9df1654aa444d98af61362a05c2a50fd529c6538850d0a4e27c2868cf4b0b69337e01592b09887337c122442f8d5210ba529cc4323b918ee355863a93ab2754529943f177542161be86189e9f01a40368564975315c45d44bd58d522f525f8cf4f17e12e3684285f485ff083417f4a478d1253ba17bd0d124020bda3d8c7b10a52145452347ed8fda14a45c65147a816451c28389ceaa0b0fb41f885eaa9e31994a5c45bd8b7a1b0a7a8cf511ed6086c7d154c9a51e3272605c6f9181647647d4520fa41e5322a76c2bd05a9539ea0081d7293150fe287943ea96b23e40eb930ea9430b5430e8d12a8e73254a38d3eb0fe201140465461814a0142a0dc3670c1946be37e91aea80f336c1dd499fa51e08bc2294997932e267a9a1d28f120a09ba1d7c367075d302e34a8c0aa03b407476847a7a8524d0c3d353f1857e0cbcad681468c1b42a430653eb9a8652da9f3d2451ff60e6c1c493df933a00ba1adc35b13090c36428913310da0c34a5a53d381ee1daa186c30d20e54f3e3538405272118769c78c9925164ed4167861c875f0ebc16a53cd854a2a7a9b4c6652ae5477e5fa866526d11f8637587e0a33707c48ef4cc5981e49fc5034c87990e3c048854b21842a4d54aba4a699642149c534449f893e17d255cc37d198929a628a8a68932f2ae4293850d132d2ae64cd85151571302e152919a94e3302c28a8a00945729c451553b78fe24edca6953c994860ccc5914f298d123ca29a9c01f011137fe37a8b58992316249a98c9094a312542478a509ae735cc6ff800e982b047479f49bf982a26fa986c367261927263898f9113914d4e33c81be98871b348ef4ab598862ad49a953bd8d8637a62448de8a75b4eb42be8573155d4ede023808ca75b285c2b78a1aa7472c6c2ba8b14a6fb4f7ca91536b8d2e1a64547523da47a2a7a90fc9bd243e290a9a1c0b3047256b299bd183218a0684195531b8af6501a98cccc71d914c5e71d91b79d4604747924acf8d2a1a44567500ba5aa2a7a731c195236d06fe73181bf0be92c4e2b7857d14cd2b9e573833b1625400e9e9900b200a0f54801500b87a60f5c8055271a4e20bcc2b1408d8fe202340539106a5ab0cc459152a3816e4ef27d2c6a91f4940b65888ba5204140568089015203512be06a84aea053372c80d843120114006010802d00da0eec20f42dd8e0a1d6416e88d09cf72bac19d8b168c2b17e430a4293852639ec81683d5205139ee1eb83d3207129968008bed0ae629924d3c9a71cf549ce3a4872ea4af16049ed523d866a290a90fc1ad16f92f4e349869117a540561e890089f2f40547cb867b204148463499460978315e45e051df8de64f328b8c4912759451e290940aa04f4d0c2be856f131119761e0836f0cb92ee628a852717713f763738efd98ee0b520f4c1e904d5388677e811d1c413e8616b81fb276d3bc63a287350e86014cab291469d233a447ee82db1ee537ae69481fd0dd655c24bacfcf1de23e8480f8e4f29e237aa1d3c0df2631009e8ab83a7004e25d471f902709c5455e2c88593074d271e19a9250937f26fc24889c69d1707c43f5477586760adc3ba4d819d161e5260ac495091e274a4f9c9f30b4227ea5fdd19d24e52e9e1048d809397097c1974505939630545fd8505174d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb437486e50dbe433445881c30b2203dc39582930e8e2e8c0bc8139038e522c05486b903564d740f1827281ef1b7c86688b109861bb437486e50a6a51547e9865705361b7c86688b1038616440bc85f307fd02be05684c509821b7c33190cd015e137c26e81c325e21a7c98340af89861b7c374864b0cc6515426286ed0dca1cac149874703c65502056c0b1015e02b405286e50dbe03dc437875f0a661cbc35c8f33060249a207bd245038903be5098fbe80af013c032846722e900c694782130ca203dc13782ef023a00c46ca8d5505d6086c6ce4031839a084c32880f704de09e41fe8057003a4b3c0538115042603dc0e6826f0ca209e496780a707fa015c00e82ef023a09fc018822f0ec603bc74c8e6d1d363a7497b8431021d09fe13f81151ce6086c73642ef839a4a3c109865101ee09bc13c83fd00ae00c400e92cf014e08bc3b182a101de003c70c8e331c6e093c2188c6f021e38d413f8f57022a39ca087c3d1021d09e66f98f0705d6086c70f426f839a08bc3288213251e010485e80511be6029c05582ef1de209bc3748d5884df073485e876309ca4a3c117804100a202ac7788651042637cc17782e3014e02a40528c7701ee0a8407781a7022a3224014802b02e61bbc30d820317f609e45c9863904de491c3a386a1093e50f420e8f97249d09e6109804100a2073485e8df30ca20bbc171928f045e02ac77886ef0c3603bc335410f8f06202c8b78353021e0e0c3159220839b1d8c804928f1b9600dc07b86510426069c782931718d20bac80d90291f06013413c81cd18ee0fa464490111b263b9a3b1d12d28fa0fd478241cd84363d6207bc0f7008651f41fa805101a63ee207bc0f70ec6034c482805900a2073467683fb1e0933b680b81231c6d073667682130ca237cc1758e1f1e0e07340268031251e3c141f58dc9001e38d46708e389b9312240918dc900be10c47328783246533b680381231c651d8e07b8fb50246389207bc76307fa03dc4828fb881ef1d8c1fe80f71eb11d8e700805900ae3894053801d023a045473e40f798d20ff480d83e907fa0f3c896821318d2194494780c5034e40248088dcb205200f41a9805f1c764c5c0ad923305d6435c3bf8f8301ee1d8a328c21301de0c0a109c1a70ca251d4109805900ae029c94946519fbe048c717421387fa3f8a077ce9f1efe035406981a7014e02a467694751666045401482c9223a03bc1098651290d3dfe74f8e2f02463f7c9678fe29d333a6408e8e329eaf389410d8e189c3f3dfc0918e1e9e573e0c7ac821b1f7139ce70f811d1ce53c1e7ab81231c310a2e3a5827104e60a2c99f4e6d9c3204747364e659016401c801900d1cca0d4c9e94e9f834e0c0474f872916664c5a51fca3f035a2de274fc301166637ce6f9811d024238e26f9cdf302463a7a782d01f024638ea764d22924f13a263a382ab240e494c1384e818cc655c273fc59120ee301c32684c5276d33e667c926a88af019c03684569c0b38147958dc697872f0c2d08bba9b0b1bd485b4d7ba50e55e2640c37d04910ede2b89356853f0cd4ace40f1896e1c042ba859b0a064fd493b8545119e234446a8837108621ac64084fb0b9200ec14f83b701e130ae281859b0aea12dc9fa8545119e235441b886b185648b26b9c6f527e534be1cc93b499c70d1c0294c4581aa0324229432386464662236c7a3102213dc23695af26092cce08b8119003a472252cca131f99285e15289929427311474484ed1d0120f645886bd270e1aea3bdc2a515210eb61d68e811d0a354c6708e7e875b04841d6451393424bf44dc4109821239f2224c5091cf5101eaa18a5885832c7cadc91810bf20b021d6cf091b0a3c146708f06858320f4573424b9fba092a14ec5912b361c3439287290e9a38fc60392650c9a41dc16784c3098a01241d683ab03c64ce4224844f02f605e43f88e13199249f40de829d080e0ffa125cc770ef6079663b823b06061ca412581e4847731dc0f2823b04970b5499388a68477348418181e50e1a198c16a86ed0dd60b041618b3303864a3c02c805728fa02a405380ab01a6008482b821103d205149ae851304761a946bd824b1426285c50f92a514392cce599830283cb079400d80569667016411780a7015603442f685b71e450eb6167804903ea0eb439387232b3e3fb21d6d157004e55d4acf871f07592c460bd8ce302f107960f28c770ef52606599948a8ef74a3c02c91891a420b5405380d10b0e41ba0f2d47d03c90d163af906c83cb31dc0f2423d86520a3c76441e5847a07943368d2118d254cc9478059264e015c05480a701a200741a281451a5e19b4588877b262e2602697d0151ae6531211ec1e518ee08f2149c4e509d21b7c3a4872a847b415c690866d060634bc2898059264e0354149823c9a5f19b43af872b0dc20b520f2d47d03c92e9645893948c53029c63d423d868e1ad481641e598ee079445b86270e9646220f2c30303ca1ca4adf41e598ee3104697822f0f120c0c1558d21068e18a416a93bb0dd6079411e86270e962e947dd8513251e4c9c12595b720053eee7918f5b81a206fa5d2c6b5068e2e945888fbb1eb6086c7c246298e8e1c943144d2f9a5e13a2adfcc7728fa3102adec749069e05e40c9c1932a6911e623c86baab63416c32283f309c5101e24284069e1f) (ReplayFast.packedGroup 6 0x3dea0a5c0d11dee03246cd80491eea03941f980111461039601a80a7029e02960a98c7b1dad01260648d9b01a23bdc052814b01aa3dcc07280d11dee00d411b8a2f0f8e1e042e280c91b36034c7b480bb18fa01dc024842b06c63dc211bc18303023dac1788e70829703246cd80331c3903960688ef7006a1bac37080a7197a04846ac8e70814b056c70e4049806a02a40528241049e091c7a38f6703be0124a3c8236812b00d437586e10dda02a41208247119a3d9a03dc45f1ee100d606a8f73006a3dbc0698f690d823dec04a8f78806b03246cd80d11dee01ec7ba803501aa3dcc05d863d1eda187c212842b1ee20d8caac814b0a823b5c0a9817f0c8604cc06e80e5240239c2321c5c501461f140db461f81aa3dcc0688ef70192366c03d8f750c3e2c3a31ec0d11dee03246cd80d51ee610c458788311016544470e407b806a01ec7b780c91b3644b47b680d51ee610c40688ef701aa3dcc23080110176396c2dc84990c3f20bc3c092331c390f9e48b93f680f732f405580351ef20f9c3218ad8806b03547b98f77006a170c37140359eee1dcc7b780c91b361b8c02f804f01aa3dcc2318011017602ac01a8315105a1264212842b086227147b840358c3e03547b984630022034c7b4827b04ee3dac7b3863d106220bc8b792550f0200d47b883570856545c6a2840b09ee3b5c2a08e71064a44a201ac0d51ee602ec05489cb006a3d1c0ee8cc71ea60904192891d00f5272e2128431139518f600880d51ee602ec0558499084a10ac7bc863d1ee1272e7b683632a9518f695b954b269a18f480049c5a8da3db246bc0c91b351dce3b988d6923b054c76b48d781a63da23b9c0d51ee61b047bd8f790c7e1af238eccad1ee91b8e0688ef68d9b1e4c33bc3eb1ef116f60258e7080233de42de83cf0022187e7bd80d51ee6034c30bc6c11ed116f61e780d51ee63dbc1e8947d1ed915d60088f78893f3b5c1b3cc891ce10c5e379869111390b362fd8087214e122433b41f783ee326a09fd483027e09040d593a3059a0adca41813f048206acab3849f062d0b361669483027e09040d593a3290604fc12081ab05560a94ab38227148e0d9caad43a986023eaa1b3c70f057a0c048978f8e83b7198c0ed4365a74a34fa18bc22705e71aa439c873d062e34f43fc86cd05e50946152825085e7235c89541ff8e721aa42de946a83ef4b2c19c90fd0b2a33f209fc1f7027e5274a5187350d4218b4a41413fa93a528ca41813f121a30241799483027e15ac91f81ff19361a842b58739093e1c146f4956685e7520c09f856b247e07fc166cae90aea2bba0ffc08729021cd43879151057a0c040fa91951f42105c64141f7a92255745a4413fa906187c5e4869f027e2be40fb92f1176208249968339093e185c5d98401190d07de09f8af90c3e2f244e587350ad6520c96f923f03fe0b3494c81f700420d941b3836317e21c74386871f21ca159c8c182152afd0b36857948283ff04fc57c8705290607fc74982cd0b2a127c37141ff8c3e2f244e5856b247e4a640ff41f78752020468f81f683ff1bac0fe81fe827f187c5e4856b290648fc15e813e83ff1a7c4e2862283ef02040ff937c827f1c3c3b989cb05e604fc0fb891d280d272e30392e90cd252c20fbc1f703fe501a179c70f05e607dc6a1924907750bce38787730d3e1cd44e5947f18b219a497482f32a55272e00f891d81024df23b9c141058a0cbc85792490466501c0ff94d10ee5187e8df861e8dc7524439c873d169236145ab461f95f2520c64d849f0e0a187c467887329222ecc66092a88c3f44ac5d9449f86764e8a1e3c3c70522484a1e3cd37123a4a6a1d1cd7b01ed0e3e150874e84e341f4a8d41db8d3a1c3c39a92f128a2180c1d1838f0dde0eec0ed8bda829b28fc4dc40918dc602440fe957081231d1434f8091029a187c12f878f08b5053637386e30db61b9434f849f072a2712048c6e326f21cd4486869f03fa09c4048874f078e0532463c45d118d24368bd81fd2a89232e39b939d221122162c88ffa8ec71cdc316466d95c20afc09e8d991396337a335d28f1219194611988348633166409683188c7332d4243461b8e0a0cec85545cd8de62a8a26fc5970ada22948d08857034e232a26ec7030d525122252c6891841127e31387430ddd103e7f08fd909da3f7a11ec2bf0479101e2038bac87571ce439d83a18b36332a17fc59b27824fd20a5c55d23e103d637486eb01e90236046814a85df06b42bc85cc85d707042d9429d8a8216b214dc54920e909fe2ab85ac84f31cdc96280550156035488d8ef084df06948cf423b8d2a53e2109c72f0e1a19b20f1c4bb0b4222120e6c70d1da5071e30186630e1a515488b80b705360f149c941c58602092a07bc69929f1035e3888737243a0b1462c40af8bc62c9a056c0ad09821b9436f80f70cce02bc0e18c371fd216243af85330e5e1ed406b840f210e12941d08e0d032e416c11d86ed0dbe0bfa06bc5330ebe130464840af81ee1644057932f09d102be07b8667015e02b437684df038a49ec15580d719d20ca45d041c589be03dc33380af015a130c0e2905b0756078c2c880f7015e131426081c70399078e33386e503ba4a6c14e8c72839b551498341c78cce1b9436f875f053a1cba0e2c4df009238fa087c2a5153103de05684c3098a)) (q (ReplayFast.packedGroup 6 0x3b5c07080351b363dd40528011197a022c0a789030f32028c01b8ef702e2107c85792490a8204cc0c381891ce23dac17a8112806f38747ba80991dae038405289030f3a05fc6a38f73006e068c1b3409d806a18f46cd409981323ddc2ae819f013a053ca2e8148813b02747b98f75006a366c04c8f7708fa15743c38f6d1c3a02940868e7101be240c3cc88112a3237ec7b7410d81323ddc0cf855d08fa01b400880eb2252311c62494948217202c4188b0e813302747b980351b363dd42008e1d014a16fc09a816302d63bdc0c28099018a06d43e487c522aa4f2c738819b02163db422185bd021a1072085c0c50b7e02940c281b50f921e743e2806d0802387400883d720f60024006810d02160c520b1c135006a366c7ba8e1d191a110c7b68e0f09a628d209ac0351b3602747b9803f1eea16fc231806d1c3a0294008814f191a10942218f6d0076134c1eb8135093220c48b79155101621249d493cb070214bc7b78e7106a2049423d8c851cd64e1417d4135813a3dcc01a8d9b029e031c6d78f68813b00d46cd801108e610fc04e80a1829e11ba04ec011006a366c21f847308de00d46cd809d1eee10fc2398f7502d63bdc20e80998b823874052835106c60da47b68f6f09a60f4c2768098813b157450140359eea38740378033006a3bdc05e815b095a02ec7bb809d1dae15742d88f6d09a6028473891670b724b92050d513191e4b9204ec0351dee12b47bb8e1d02b602ec7ba8367034600dc3ce8312806f1f2404e4035806e02841f28034814300dc1f38f6d08f63dd470e8f73017610c40a781591dae427c73880a11bf63dda050c0c108c613bc30f40379eea3dbc01b8f6d078a3dcc1ea8164806f3dbc7ba813502c639c42788e1d09a60f4c01b80a082c700440ca9294826b0f3c09a816481433dbc1a98e1d09a6069c01980a51976037c278821902c64b1c05083a682c7134c0198813102e20243cd884b0702240c29585770866058c8734219a79642d49d441659ede3dd470e80a51ee602ec060814f02b2058c0b28ed7213e39c432182191eee16fc2964643814a16e42968f770aba4b8c01590a48a5b13c4230846d105a211c24c936d0a5912b670e80331eea029400880bd030a056c2e08aff017606d421283c50f923db48b793a91ede0f9423d84ac821b20447b8847b08fe3dbc7bd84ed0d560432123c369048d127e1b192ff0bd102ee05d849e8b7b0f542de8f6e893f3dcc7b68a8b0f061e740528e1d006603f470e80df01c2127a31ec011088601b41b18fa1241918a621e855a8c3f017c70e80a50022037c0c7914f286a09d43d283ff0f0248cc77b45bd879e1e4a2d9ce1d01be056c01980a5121e52ea2adc47300220fe4256446f8116008420e43139c3a054407080a51eea240c1e28f6c813b00448b284731c3a1ee43a8809d1ed2494c1478312813b3874070817f0f7204cc2a0801122ca156c7bd809d21763dba04ec17f00c2013c237809c8ab7029414881b31ed10f161b1804307de4c021b3ce711c3a0384052910f1eda240c3cc87a32ac242047b741b3818606ca1b0d3a929ca240a178c4f706cd0ac62ad8f7306c20bc4a298f7b078a02dc00886c10561156e2ad85af80220fa402c45a7a58a366a2adcf6d1ee63dd41eb8e1d09a6029433b89c087e30b6409243e7802256ea03dc425088601ec24c41818302423c27880150f890f768878f6c8773443c7b9410b84ea02e200ac8110f460ee400a810a85ef3dbc178c3dd1ef10ac61588f68806f47ac01b843125990bae2e285bf1dee3ddc0cc84810b5d091ea108f78814b02947b98237826a00d20dbcf7302974b1409ac3fb1ef1029694780a480ff065408a801d00fd032e1f88f78814b02947b680bb802208a2052cd9b1ef2004402c83fd07d63dd46708f6e80ff00440284077802230fc8968f6d1dae38740a892011eee00d41e783f907d23dcc78780c50b860394024d28f1b3500d602c801191ae387406a8f7300923ddc0688ef70b86118c00880bb0066056c0728f6d006a479c03b4035806a03547b980ab084a10ac2ad8f70806b150403f80351dae02946cd81530dc502962a080351dae01fc0658ef702a2387201ac03500fe053c314407f8dc603246cd80d51ee601247bb8463006a004405d80a70b8606140528f6b00fe39c40728f6d026a169c42e91552976387209ac0491eee02ac27b84ef0e3a3dba072c43123ce2a2a052c0491eee1d542f98f7a80ff03b4817404980fe034477b8035014e03246cd80a500923db406a8f730192366c03f803501a23bdc11b8a8b0efe028c07282f11c8219e47388d771dad039606a8f730192366c0248f6d15161e143e5807f006a034477b82370dd61b8405d80a7197a28dc0d98d5905ee39c404ac107144901fe0248f6d006a034477b8237002203547b980bb029e025476b80d301923da46cd9227006e10c4545807f0f0a1f2c3608f7b05d63dac13d8919036e2cd445c85c508c23dd41f48f6e812b053c0248f6d006a034477b82370dd61b8406a8f730176029c65e80d301923da46cd803708622a2c04a87850f961b047bd82eb1ed609ec0db848b1ab216f409a4049806a034477b8237002203547b980bb01a603247b48d9b00be01247ba905907e63dbc027846101ca052c70e81730066025403a877f07ce20747b5827d0b66) (ReplayFast.packedGroup 6 0x3849648ed6802f0154738806d1ed21e447a3809f012e443c7b68009030a00d47b88e1d014a004400b8f6728760a0c0e78f6b1ef600643c580db0f9601a403385b92ac606d200bc0551ce201b47b48275221e3db40048e1d014a01ac00b8f7b05123dac0d081cb1ede022c1b080eb1ee9022e70e814f02b656546cd4017806a3dc400484691c3a005c06d819b0b723b5c0a8829a80db004413d827704fa3dac7b38f7b00d61e2a02ad10f1eda00242d98d9b258a387406f80351ee211a405283cf07ca02647b74009806a3dc400484671ede117c7b9846b1ef60f942ba40499c3a3dd426980351ee2029473880df258a042c6cd400980120124050806d1b3501261ee80bf1ef601247ba8009079e0f4c2ba8f6e801302fc7bd80a31ed63ddc00880cd0012015413d943b1ed2397c6328e1d1eee02fc7bd801101463dac066800900aa50ec72f819f1dae054407081a31ce2060c0248f75014a3dcc05085c51a8e366c0c08f6d021a3dba004c0491eea3ddc01a8f711c3a012c004804f1ce23dbc0458f730142366c0868f6d09a6109c07f408b809e3dbc7ba8e1d18e20f945408f6d2586134c4a24055817e3dec0518f6b030601247ba80351ee2019470e80a5002245d48fc881d10161e043e281131b3600fc09a814f011610940dc85b90b8a01547b987b707de3dbca888f6c826b060c01a8f7100ca47e43c0881d0f8a044c6cd80a5145e06da089c1831c3a02940ad80a1192e06cc1208c391ed102fe05f8f6d0226366c88780a0822701b405f8f6d01463dac14480491eea3ddc0088cbd021a3dbc02781131ee611dc461844b07de1f3c2e884aa8227060c01a8f7100ca029400880c50b8a557c485883300f7053c03d8ca8821b0f7c96240bf80923dd401a8f711c3a02941b984d3017e012c004804f1ce23dbc0858d9b00da03fc2128427191a3dcc32683e5128903fe01a8f7106aa387401d80a50702201c40688050f3e102c07f8541029e05449cb8ed6821710b456a40bf806a3dc403280a31ed6060c1448e1d017e01b46cd80bd085a56248fc40bf80923dd40518f6b017e033606280bd1ee6052c6cd40bf806a3dc4032818305120d5470e84d3007602948ba91f919621e7440591870f8a0e04212842d1b3600fc64694c7029e09040d989031ed2004c06684551ecd028e70e80491eea02fc7b684d31eee00d47b880a50022028c7bd81c1164a366c034842d15aa038476b40a39c3a02fc7b6803b1eee069400880a308ee467c7b381a7006a3dc4141810b06be01a40338ed702e635bc6cd88d9085a22e2085c0351ee23d9c33d8f6d00223da47bc83fb0f1e3d1c8c587e5045a41e417e40bfa21e028e0508d9b00923dd47b98f77006a3dc470e80a31ede04347b68427021602fa086cf7907ea02ea05fc4272a21028e0088067164a3dec0d2848101720a3c30b40498092028c05dc0a10b4d028e7bb8049002211dc0ea40a19c3a056c05d4089817a169a024c3fd1ef100de93785ac806b00dc6cd80491dee38740ad80bb18d200d2036c3cf258900de01b86cd1edd00de0248ef7011210fc7b98e1d006e3db405280bf1dae0184070817f02a2043408980a3014201b40088275017206947b5943b04f63da412d93530471044e02480bf011211140ba410d88c2013c062803b23a502fe0518089088e111401a8cbd0e9a175c97240a3811210fc7b980371eda0f4423080491dee03142128e1d014a3ddc05181850b8606d424c815110623b5c8b782f123d50286044843f1ee600dc7b683d108c2012477b80c5084a3874052847d082a3ddc05181850b8606d424c814f02a220b476b846d272e39c2044c0491dee02940448f73018a028423e8f77014606142e181b5029e3232050c0a1009200d464680bf0b9e05d42ae94fe817f3234050804925ca05d42c3841e8143012477b80891ee6031405280111eee06142e180a3014206d2051c03501461f1405f80a5006e3db43e4916f1eee012477b803523d60bc4236807780ee39c205fc0371eda0f3c1e887931edd02262ad80348093012401a8e1d01123b5c0ac809d98d202ea044c05f006a387405280891ce2037c1058f77031e02748b08275048e3dbc78784f7229e02fc7b480eba6523de204ec035011239c41058f771c3a037c01b8f6d014a3dcc04e80a382fa3dba04ec3d108c2026698284f70f5a206c5824037806a387431e8d9b006e02ec0ad878d1ded02260758c92806f18a401ac0351b3600fc04480371eda110c1ef849e806f04340a7808906d211ec04c8ed7006e3ddc0c58e1d01c200d46cd8f75014a240c3cc80a30266150420d843f1ee6351c04e410d811200d46cd803f0022022c21f84431c1e0ac2044c0351b3600fc01b8f771eea38740088f6f09da02240458425087e110c7b98f6d23d6561ca884089806e3ddc7ba8f6f1c3a026476b80e1006a366c052814f06c218f47b64037806e00d46cd84431eda10fc7b984251eea38740448f6f2a22202c4188b0f013b2b7c77b4089806e00d46cd8089010e38747ba84431eda134c21f8f7307ae383c04c8ed7013a19dc522409d9c3a00440a890831ded022670e8f75006a366c01b84431eda134c01d843f1ee60f5c21280991dae03840528011007e02240a789030f42203c1c2860f18e60b5a01bc03700424e0a01bc09d1eda04bc23e8e1d0132))) (q (q (ReplayFast.packedGroup 6 0x15c40c740bb81da02ea0eac6031d01073e012899c8397067419141c18d1626520dcc689085d06de304865c83671bb43d341a18a4a1eca0cdc68b12f9065639a94a0831f1a3421a418b85c2483a0c4c8f31cad061e2fc837d227d0616396830110de092a0c0c1c5193105fe34585e682cb473445987770d560d249cd80eb28ae40c40b2417d818e118c4634171860251720b2c19108c609ec8454163a2fa48da0acc68d245501fe19d807e82970e2c93c4149a39a22b4428958d24a104d695a9223084e40d2099cc771a41044e962805928fa0e5a086cb2100ed042e331957281ff22543ed821e81d71aaca2c40e59b4e37c2060c0c101c9038635482fe80f701ec29a89bc81b714d41818afc81970e4c2c785310a6a390c33a8c950bb24c747cf9309288e3ec203dc5310196280428089eb25da22ac83188ad22661bf447588e9079e1a1403d946b0d52316c89589f508c6165413d80c719a21174200882d048a126421280da8197140437c80e10e2a22ac83180cb01d65074a6a89d928a2282a075c3990a02273c4f8858f0d3a5144ad489ee8197140407580cb11c227c437c87151156418c2ce88b30eee22b489988731da201ec6a6946b18b644ac0ff93fd242a125c0e783090b3e47fa065c5010df21c54455906301c214c429a941d019617644ec40cb8a021be438a88ab20c65134357941d115a214409282d9019627e2075c5010df21c54455906313da507450340e18a62140424885770d261be438a923b218e22b445988b50b2a2e442cd88270eee21ac66888e311c224bc200843702c211c206dc6f10a62274c4fe83992a3607bc3c493b51336502c4c540cd8e6e41fc0d540cb8a1a3f2c8f985970976122c24b8131235d03163619223112a1b2c88f40bfa986442a05dc2e3022d0296142949e8147518c31140a18c021a347808632813f3a84197409d8d52164c35082cc81332ac498e40978a1e166c968408b892a1292044c7030b3612dc28186f527ae339c45f88a5249646440c180c5108a119414495b309f901fe11382f31b1101ee34486a925e501de104800680db1a2402bc6911701015637d8fa70c6901268d6862f2a0e2062023c58b20fd00fe590800680771cb485e872e806b537c3ec4017a9de0ef4a4d40159f164134317903880232bb48858b728013460428d8358800f001c1f380070cee38747b680351ee208dc7b9842700123dd426983d7002255ec5c540119eda00d47b882371ee600247ba83d71c3a00ec2698f4d0a82109c0038e0f0f6a0bac5c740098b5e001e0048ef700fe3dbc0048ef7002239c400384f709e23ddc7ba8673029e4a3c04e8d9a800f3dbc01a8f7106ae119c7388007002e0efc00a80398c561ad200acf6f006a3dc41ab84671ce2001c00b83bf002a1e9492a928d08190066192942a802b00d47b88f6f1ce2001c00b9517079e0d5c2338e1d01be013c03280a50022564498292ab2b0a0b647bb8ed71ed60ecc7a38039002a1034410876b039e32cc7b34015802201a459280350029005e70e80df006a3dc41ab8467014a0044409881724aa42cc2069591260a4aacac282d91eee3b5c7b58069164a00566599296800f39c401a8f711ede10940038f73002e3db42168d9b1c3a037c01a8f7108ce002477b80a5007e323495c90a1029e3b5c7ba818707a613c448180150f31005e73883b9000f109470e80df006a3dc47b78357009e002477b8065014a004421584271b363db402392bd241a4ae40a78ed7030e005c0638f690f1a096c1328f751ece3d1c2788007039e28b200bc1871c3a037c7b780091dee00d47b880170f4a45548b18057026609d42a48f77033232bc2428f7b04fa0a0c7b4825b1ecd005e0c38e1d1ede002477b80a5286a13c43c68f748013002400b80ba8013002400b8f730b86031401a8f7108d238741e780191ede01247b6803b06aa109c24c883107d2202ca878f7480930bdc00cc3cf002e02846cd80091ee6170c0628185006a3dc4052801106ae00647b680cb1eea13b46e8881722de1f2c418807b145d006601a8f7106ae002400b8f730b8603142348427093220c402a916f1ba1005e00c83f9014a387401a8f71001206148878f6d002e16e40248d9b26760062024c42d25dd005e00c8017006a3dc470e800908d206140328011095212c421284751ede013c04491f90f0248cc99d8d9a803300d47b8910f1eda002470e8f7509a601b476b80190a8201dc02493970c9a022c1e98f6f0f6e3dd48878f6d006a3dc470e800900da3b5c03b8049003215049cb8f79034e4434647408b814a270203bc0351ee2443c7b680091c3a134c1aa80a5079e0f946a58f6e8033443c7b680091eea387426985c1014a01dc423808b079e0064295408b9eea01dc4238e1d006a3dc4004910f1eda01b476b846909a617041aa80a5002201240458d490a56216c1e992551ede102c23a90788117066c2ca8035197a13b48c18f6f08ea2a041e5836b23264f64834881480ef00d47b8910f1eda002423483550022204440288592752102c6a48f6f084a00648f0406d81c205442a4907b25f24e6200bc0090022005c00c80551c0e3dba02ac00909da0bc427b80771ee900661f283f91ede13b47ba4017806a3dc48878f6d06aa002470e80a5002e0f3c1f283f91ede1fbc7ba401780aa39c470e801701ba) (ReplayFast.packedGroup 6 0x4c60988665296904c698781310c0652d2098d37123b22852082c131020a140483b813e826304fc2809077203204fc0988501028a14545fe85712a922ee20a2c13f13ea15c4aa489d28263140438985270aee15b4291850d1672273c8679324820b041467b86a9183504162dd8b630a2a2e42081c1032a46476460d41038de21c6c456810308a2041419a923b0d1e497a082d441157d040e528859b0b320d7452a8c0281e3134c081852f01d3200c3d040e78602549412540e1854a2a7204ad52d035a0252024c287009103760fe82d081b314d40e24097875a3c2c743811d1c550226152805680e328144c68ba71349015e4c98d5f1421012e3798dfe806f06b45a44013866615e42cd87030b7200dc21286930922015c04486ab0d5a1abc04b92670da24644187889d114a4864873850f0a160cf442087f30f8620ac0d78cbf0096004c095831102a604c40738cdd096a12f420084110ad208b449587948027166c2bc80370d2612442dc87030666109402b80890d5a1abc04b926723224864873850f067a22743f988a5105606bc65f86ab0a161f0c02580d9061e210428185010da2053c182801319ba10ec0b4840106e604141aa95b309fe03a420884b5190a08b4272856912aa1e52009c59b0af200dc34984910b721c0c199842500ae022435686af012e499c8c8921921ce143c19e889d0fe6229441581af197e1aac28587c3009603641878841103e053c182807100e62b7400980dd01c2039c27580e9190a1edc77540e98f6e3ac2073c4ff06b61dba070c59b24ce142c35786ab0e061b5c15c84ff020a350444540dd897e0aec07440d98666053c18280d900e6054c7778c851d76004e948914d0fc6004c073822b063903662128c8d1bcd012e212814f060a47f402585b508fa120406c815308760dcc0828c8d03cd036606c80dd190a3bb48e88ee881bb3ad48e88eac81b313c48a68ee901ba0512025c333033e068c06c8e5d009656cc8a681690026039c0398caa81b305440988df4812f0ccc01b84250d26124404486af0d5a16e4381859b0af2015c04b85ad23fa150406c81ad035e06a4070864f0b6a33d40cf81a30676322c0988c7481c311f42408d0d1a02019402783571b0103662dc8097006e10948fe8491029e1f446504097866600dc21286930922022435786ad0d5616e4381859b0af2015c68c84a9079e025c65285cb01b2219423a847310a2341468894f306ae47ecaaa40978b7212a41e781af035212bc23a84731a0a34441ab8065130902262cd87032195015e354924b00ae47f47478d1c80af349ca138d18806f022401b83330af2166c38180570d121aa4a0e924b119e2354379885110d653cca1f89f680af022401b805717022dcc37986d081130ccc2bc859b0e060224379869105d6492c43286a9287e26ea044c037066602245c085790b361c0c34486a91bfe492a044c03706660bd40448c2f283a2354435943f1411022601b80890af247bc59e84950a1603845c0403781120ccc2bc860f0d3a025c1e7839528a2076c334864b0d6a1f5c37482f705f61aaca6a88cf11aa1fd441b886b287e03c44f286ab0b0a166c2dc8689280600dc27942fb8b0a19a43eb85f70dd2514435a83950d3a0ccc2bc859b0e0616e417d93f5119e2354435943f14161a24443886d006f10046939311006d0beea2882fc85ef025c0ed864b0112514419985790b361c0c17b82fb025a46e417ec6a91f510bee60f8be90d121aa4ad042f78b7216b4044809728a2076c35a864b079e183c19985790b361aaca6a8d27119e2354831889d0fea20dc428886b0d1253cc0788bea83b7022404b9451079e183c19982f5170e1aaca6a88cf11aa1fd441b886b01e2514419982f5170e535446a886b287e233c42894f313f6279c03d8938812f022417b833b06660bd42bc859b012e125428580e105fe171c432885129e62e2449e8fa916e6076c57a40978af226ac0d68097167d0bde2bc91bb11aa21aca1f82f7229212544d542f7a3760ccc46783190a02140c2858b3b12722cda044c089066615e45a582eb10ca50fc4d642f38a1622fa044c57901122cd424a850b01c22d3a044c2f3169a0bec199857905fa140c04482f710ca50fc46f42fd8c962d0a17dc33305ea15e44ed8bd7035a025a044c3330af2166c381850305ee2194467943f0b8e1d5c35f942d01110bde41b8d8b25ba1a1c8c742f58af20e82179d4d511a22354457886b112e50fc4ed83cf0d5615e4199957d29aa233c3fa883711aa21ac078943f139a053c32589d481e30ccc2bc859b0a0612dc07884d720aa1722154c50f154d05be3a5816e813f050404f4069a48a2212033c06900d6019c6fc82a912e90bc6386877885d71bcc46442e38cd237aa166c69d02250ac62bd8e4c85371624a3784e885131a5c439837d24b109ce0fa8272850b27a42b98986850707f48a8417d8d12473437c86a9148e49444599031069233dc13d857f0eee05f4361427d867652aa13bc75f0a66071439742758c9614cc3af8589248a08e473f86a3255909967218afd0c9a0b3c32341818c96060212dc5710976168499e938d119e21cc428854d0cbd091e3a38d75069d066e379819a847314c431842378d3a29e2011c0230cd9087e39a88ca84333b24a8a420b8b2255d20ffc1d1133d063e2c893e681db)) (q (ReplayFast.packedGroup 6 0x567c9fd9331034602dc20c81cf047d068e9ea805f083a0dc49e389370346249c10f8d4f1ac9087e02f84f71bb21d546e141a39b4a37bc3178dd481e34e749d8910680a7019402f80630e6e1cd463f8053189e087c62b405398fe1f4c39a8737010e1da40788019047e014c05b841e81e331fc893806500c631ac66988a924823362007c75f00ca017c031800f18fe46d46278cd30ed244ec92085f0801f003c2c69188819f16343af816b1e462e34067400f8b1a1d7c29b81a3001e534c07888c302d617d2078c58d02f606f4114400f90de068c13a89370a6e0f3c8df858d0b72053c02f8063298e05e4007918301e20bbc6da87df269a4f546d18ded0c5e374a177c05f00c60bbc6d68d570fbe047c6cf820911b50bbe269892081e3019402f8dcd1bba356c08f80f0834721bc87a858d0ebe4c2c250937f2a3e24d475b82ef251e05e422981a325050bbe35a806500be11042278ddb1bc61b046de421fa762087a16fd37318fd0b26032805f00c6337467d8d0285772b5ca7d422183e20882143c2bb050e0b240fe8b7f03de473445688731da22e12164cb670e060a1c8a889b9170e418465c8b7f141a2e12143c287057746fc5c34287953647645c24195857e45ca065c2bb0d32090438982c9050e0b7c8e688ad10e60bbc2c8860f057a1924912819503de32543f8861901060dcc32680cb0a7d0bbe16f91cd115a21cc15d82870b220b2434c82410c1e1c4c15e8649244a0654a3942df850e0aec1208713060614f206dc0db1cfd0a1e37c828727ba2902164c2870ee229a47798a4085770a1c12082bb06620b243b88b1b09665402164ca3b27c628d215dc13f05731a64928428783e20cd434c8a530af247344568873050b3b445bd4153aa3607bc0a98697050a0a1c19a8e8a850f054c51d951b03de1a5c9f68125057a15dc3678a53297e404ca0086f9239a1c449908d130da6529451c4285aa3607bc0a981250e261a5c9f68285143a288437c91cd0aee1b3c38891dd116a52fc4358d1300ae0d744cb85c8850b1a5ca8d81ef0afe294c7ff91cd116a21ac4c9943f29b5054e54c869b084a505c0a942718e6e338a121c02f28f255da0efcf4903be00ba116c2cb035508ae2fc919a84173ca4a6c890d288508060cc909c83bf077c0ee93d1218507ae1f5932682d305a454641e78d6655342f741db8cd242420e0d53f26b609b20d1c02b0b26105c94787f082d31204626866721450596292849505dd052619d92fc826340dc82481058c5e3e1a01ec03d0a021c4c5cb8149026204140f5928b197229a44cb868f138d04162808b97020a546c2c481f90402138c68a88dd20b50416098803d05be05247c881c1172e16240988105007a140409291cd115a21440b28853057a05a494084e3296e39fc5b784b5025633fc8358bc282d338fc034924503ea51ba0b2cb2926ea23cc11c4131972e29c4280948f038205240988399226e1314261951b02d214540b2416991da41f20b2c96b20f9052601e903f02d204140b28125007a1cec5b485150dfa12ec8e3871721fa052469889a882d317ec345952126cd04160828b9682a74dd49284131981e1454503403d972e00f4082c50120ed00f608281a302a615c40988501007a05a428a8bbd17c219320b4c9d9139e1bf40b491d6820b04c4280803d02d21404082803d0262068c42981c10a52144409288dd04160e3430787390e264abc4f7926d0e223f020e0c9ab0a2a2ce20d1c1310a02041401e81a310a64a2c4e441a38262140401e928b02a615c4797416986e619320a9c1530a021be438b88ad10e622ac098856b0de205940e08ed1056a478a0b2cc030a2a27e20a9c131007a136c5ff851513ed04c64ef8571228e04c4082871313c6147c0a2c69d072a19aa098cb95026213444e14131826205145d48bd8828b14548f689de826300f404e8131173e2ab2098c6fd0e2e22b4455887320c655e426e8aae807b00f40a2813102a6141c0b281530dfa1c5c45688731da217ec45987770e26292c2b58243277a1a849d6416597d615cc5314131828a00f4098851512fe14542b989f90ae61bf438b88ad2266144428a873d1986239c0be4131807a1cf409881650ae605a4294828482d325844b1817c82cb00f40828a670ae22934a9787b082a31a84a444145807a14040a2815302ca299c535857102a229320b2c1530afe15cc5db815117fd054e5898a5a828b051401e85010a2a14440a9857313be15cc39e816502a225bc4b8817c82cb15cc2bf89d082a726248138571130626340a8c38d122655bc2628270828b00f4098851513f215cc4c7413194da15cc601403d8a021c4c01e813120ee1412098c03d0a0204c437c91d706e6430428e4131807a147428090c10f6215fc3f6839f139100f628081450a2a1bf401e90c1219e0dcc1cc943323ae469a01ec1450dfa141c01e815102a62fbc3548125239a04c467b88b311f213b443e8601258104c6301856b0e2233dc2ca8f4f026200a400e82c90775054e28386fd02a20f3c39e815302ca256452f895702f905961e7945112b6298449b817c82a71ac430086fd239a33dc45984ed27dd05461e787390e7a2fdc987895d12be298c212945102ca2fe201ec145172a47344598777115a44cc43986fd0a0e0f3c2a0873923ae3b4401e86a91885051628090771cd1) (q (ReplayFast.packedGroup 6 0x2c5415f933722e63b1486883c3090a196a130d0230b823c9212ecb590d222ba497e9181057e01945ae41b799722d620d9c6011179000e30187110006546c0e0950b28a253843a182bd0c3a07e45e692e1231a06cc478406798ee51f431340038006180c38887132a36070415e8cb903f22fd433281cf0a76226472780671a460eec0db85ad005e413c5658b9102fb3b0456b8c148007000c19c86030e22070433281cf05ca4ffc32c40038e22070400187430431000e65c951b04ba07040e7945117ea07e415e86030e22000c0be9461077505f615e8713149649440be901284bb0704a288aaa80070af48c681c128a22fd40fc86030e2216349f58c6301e632241dd930d00064c220bed4cb23650036006817c84ab003422e4247801a217a11fc00d0ecd08a60068b2e843f00348fc420f801a4712001c6650c06000a0e7cc550c06199410783e907be199439881cf043e51449ea8fef07ca3fd432983c107861c44a5c8fe7084e01044a9938518ba0be210fc1cf0cca514430187110cb24d049ea821f07c20f6439894b928f60a3484a87df1b823e54569421f8cca3fd4301865928a24f541ef86651fde5144301947b0c423f9c3ef8747084e3e540e68bd6839f073c301951b0cca083e1b794bc839f199401e83e91ff10166889805883971c44a5e820f0cad070663b94ec836b487c02b80cb269106a60558058834716342f54157a6aa070209dd2a30c9d02fe05f942e825f16642d08b00825b08b4a534115854a2a52078c2612671033eab8815f0cdd026e6128209160d024e2a084c900f604b4199857317062dac2a7884f062d01ee1cc89e11a5e28a46958c1d0b5a487c0e193cd05563c32034c6f50e7d0196885887f10fa44cc469946680c701ec3d44061a6ca35cc3418777295d017e2bc81a90b3e172202ec37300d1014e344886c80330b84a65400d80ca018c00688ad2266014a006d1cd00ca018c00687e710c2014a006c00d003223dc19a805f00c61a54152825480330184032805d111a215c00c8555124d006600c892c801b00344774019803224ec48d800d11de15fc346893f05be019402f80631a061aa4164888d126220ac3af8581086e10e496f89270912123c4a389350e0617ac2fd95a4803324fc00682df00ca018c2c286a120fe24c449d8d031106234ca0e8926801f14c492e400d927e003c00681ab001a23dc483801900c2018c198831b0fee220c02ec06500c6014e681893a803348148df88fc801b024c029805d02ae017c03280631b62003400c8dc522264a1200cc06500ba017c02980190136378a00cc05300be019402e800d02ae024c06791291ab600646ef892709ee373c078805f00ca018c2a58db081e3017c032863f1bc1026e00c81148127033c006805300ba006402f8065016e055c8948d5b1bbe46a46e280930906073c6e7409380ca017c097405d801a033c04980b7016a11fc1a5805d0135024e00c800d019e014c049938101e2068c94d92070275068e031805f270244a46a88db70bd2073c61d413ba20e00ac846917b083503c605993b88137014c9c0805f00c6313c00680cf0136452c1a381cb25361c3c210409b80a6006409d4093801a033c9cf809319ca0176078801900a6018402f8d7d00ba35fa049c00d019e4e7200cc0cf0b5900360678053013600640498ed50019024e030805f00c6029c05a81391ad64324953934e801b014c04d8593001a05e202ec7551ae1003604d8e1300a6053c049800d00be018c02e8325253636dc6d4948b22621c9c6c18d51122236d202ec2cb00ba02a405b818880bb04f402980cf0136384c27a805d17e64dec123405d803213d421e953d22c9006627a805d00ca017c0318e091b62055c1198231027200648d886391b8a378c84481148277017c0318db91b6e1d546d5412f9bc604563aa8dde8137026c067c0531a3e033c02981150b0e05e208ac05d0e6a0f1ca40959f022a157c20b8fa10e3e34b48549122822b019402f8de30d5224ea067c1151261026e04d896d019e16844b2411580c2018c48d8907197e20943f991bf063e23f2029c931010e014a067c06112a225e42a8896c8137246c032805f19ba0b24412884f1295014e48d82c91275003e0a78093001a026c030806500c616e43af858d001e014cacf90f5027609a413181151dba05ac7118eff025e033c7ce85f5024606d43e483ef0f3a41ec7cc412f8a6e071416b411580a61d7cacf858d022a53fca7a85eb0a6e4b1208ac75f00a6567c9ea90f504c634d40308063215e068c097855d2a5216ac08a8e591db6018c0308ed9258a21bc29b924d0d6a3b7c77084f11f4a259c4a6896909a6133426c41a38ebe014c2c68269010201740d1816b1a7200b495841a38b1a1d7c2f785f10a6e562a09dc75f00a6567c2c68d3500be018c09d93810caa4f5461d81a30aba36dc6448d51039f13dc49341a38caa4f5461d875f00be018ca7f943929ea36b46d985eb07a214dc4a38942827704ec032805f00a643d41308d9704ba36f410d8da11a424cc209dc05321ea098412e858d00c2017c09d8d6d02ee359c0d19331043635a20d1c1bd0376014c87a82610b1a1d7c118899122ca17ac29b81c5216104ee02990f504c21d7cacf858d0276050419394ff29ea10842f5872305ad04ee078813b0aba3394644875f00a6) (ReplayFast.packedGroup 6 0x2dca045c6f3103e1ebc0d6851b01f204a2037d50d00ab0704125404783920e940e481fd00aa09a4037804726d240ac3348a6517da2e1c6188c230dea014c34492311126088c1c786c4808f07240fe920b00de08dc16881c1008e042c1814047839201bc04582cb008e07043378d86808f0724048869f008e28e45b681a11365022e0e0808a80df0b3410682cb03820bec045826903922d1c37a848f06ee0ac441482a100de47da17cc05516e9083617d820d05f10bee344869317890be602a80c517d908360e49369059a015413486f510da233c6f5866914ee2e1c602938d151227ca0e4c05504d208340e48977158a29dc03d82a514ca2fb437a9217170e51445fa8bc70fd607bca78838b2561072610682690cd2192c17c94510392519409f85ad05f61bd45f28d2485f70bec5b39217156d0bee43688cf05f63064a0e8c1e85f713cc90b8abe85f308343258269155628e40628b61151226ca166cd91175615fc52e420d841a2b9410682ab059609a408a8a95155628e45a3807318a10836106856b05990836165805504d22a545ba81150d2a083406286f5242e425c5b8849504ba2db2106cc7725e9015602a8269041a5194928420d841a015417d82ff05be514417c42ff841a28ac5f3952f05bd0bee1068055024a070417d80cb2a5e269a106cae5041a09a4928420d80aa09a439c86f91a0e1a54552405580aa1a4418a4055862a083402a8b70841b09a49288315239a22b4439820d2a3607bc7688a56841b049413492510ad60bfc4d381c109421a8422b8711057a14c414d9265220a0e4c10686e519f219f218accb916dd0bfe65c8b6f04d21a44a11925085f7548c759952f27590be6a3282f9054a47640758c1e84d30bec5b782ff04d22dd217fd1cd05fe1be45068b7284d30bfc0b882fb16de0bfc15f8aed16e61c14354826910ea0c4e768831183de3482180c2bf15da01945b942fb85f60bfe58c833314710bee5b982fb26de0bfc0858b7485ff4dbc17d873b16ea0afc1418b7100ca2bb217dc8f3057e1cec16f86f919721c5c45688ab106e44cc831946705f62f3417f91d914350bfe19a8aaf156e49fc4cc42fb95820cd453942f99586075c560415382a652a217bc1dd2a350bd603d81c0858f027441a422b87be127206dc0870d4212842438413194e468c93d8cd4812703e4874401381b6290c0498b7d00262daa049c0db148614c4049907716e9036e182894101b614c411c952f1cfd036e72185911282036c0fa81fb2b61036e5be82f516a215dc721859100f62e0c182900b153e036c64a822b28e20b1c5c342f596fa2dac2c8807b17061bcc18294090f5217648058a9f0a022dd434c84de85970b2ca8642ef916242e20e3c391038d0b9639b90f503550b2e0e282ca826b17ec09a42e1807a078216fc1c102490b2e0e0812516810b263548269911223449f48d4c8443088c918420f8ae621b2102d537204906e60e2950c836f19a4a9240bf817e03145af8cb901ff2d645a980c516be1bf407f8b43239a22cc3bb88ad22662d748eb85fb037103fe0628b5f239a22cc05f86a119722d6443d8b5c818b46fc04540bf818a2a4405f8b5b01160aac15283010382199c7d540c5818a2d645488b5f239a22cc3ee82a5044103160628b5f011602fc0018b5a818b02fc5ad8a910116198c15582a5075102fe35580bf16b2022c0628b5f050603fc3158a9116ba52148998893047503fe07f8a91054a06dc5ae40ff81160b1407f91f5119e44cc5ae86890c0a0a8405f8b590d3e1eac111826d0d3e4d0a07fcb5d036e09ec07f41b78d12022c162860481ff022c16c8305058a0ce45ae86890c020ca411186811106234c9c68191067e10248998893123e1b0c063c0c708c6083a062d1cd11661ddc062823b152103160db80bf817e1c0435591db23e902fe19c808b00aa2d7c05f8eaf22d102fe045870f040a0c042a340558d5617e4348805501d6086c9f6408b818a2cdc1468b5b04d22d7c05f8b590bf2022c3af82c90d5622ec5a1858b230a2e6c54840bf851a2d6c5748209017e2d0c1468b5b018a2cdc31d889511022ba438486ab0c6e2d4a05fc28d16b61aac05f8a9115d20a9411d820901fd02fe34e826916be2ba41468b5b018a2cdc048804716ba02fc5ab42c9851a2d6c5748149162909a63898268851b09a4164808b96ae2d745748705018a2cdc146808a85931d7c1648b5916ba2ba438280c5166e17ec35488bb1686162c16583a315210b2e34886a1230a46046f442c9818a2cdc12e8b57092a2ba43828b5d094a0a362cd8b5284bb1d7c0e281cc818b0b241468b5f04ba2d4c33480c50ebe2d5c3a38ae927ea234446988810eee0b7c5ad8d8d28a22d0c34984910d8e07f43bd40c5851a2d7c12e866915d22d4c385892305920b2c43785372a4a2d6c37086dd25fa1f5c19c918116861a4c17088d30eae16542d08b550b02512c92b85eb27c24dc424494bf01890b8643e82dfa2162d72165c2c9051a2d7c12e8b5315d204fc5ab859b27ea234c46a877710d60b2c28089730b9226bc5a181ad23d228d4a278b14859719a439586dd0fae563a164c6a916b90a3612e951b051a2d6c35594e903fa2a42146c25d26d20974332871305561dec1818faa84bb0974134c12516bd097612e8b5b10de2d5c3338ae9135e2d4c2cd91e9020e))))) (q (q (q (ReplayFast.packedGroup 6 0x2da42fd86a911760b2c0af80bf06fa32041d8959726261244008887104462d8c831905f10de2c5c5b3830926ed027e06680990e76018c5b4809f2696042c14182bf00cb2d9c0328aea813f2da40668083168a018c49480dd16c6049c04f8669014651a400840a3a15e1b249b8409f824e020c5a280dd16c612445b480cd01321cec03189290596028c5b38601285e1a9c9e788932722004489984010d02088c04f40a38d3e180c33181d525e24ba405180d7038e283c3b2412781062d1406e8b630922033434f806302160a0c17187bd038a055c5758347022e12a474840dd819a1a7c031875f21ea163488886e7036e071406e40cd8106026439d80631526536c1988b17057e2da40d582e52a8e1a8c354860503162d9a041c09900c605545b2869d01062a4ca6d83310b26033458b408382aa2d94093808282ab02640aa8b1726960cc4549809d16d1055604c8155106a536a0aac09903ce1cdc031834516c605542d693a123822d9c0e1952d1e2e3d0c33381c482ab1cdc031834516c61a845b4887b0f8220ec4348585146e1cf44d8952d02ca0b2c02280bf01f2146ca4b84d72202122425a8595214e059c2b14103808a04fa04cc099168a01dc5b28063020605549bf886f0b2a47045b3415581322d14081804500ee2d9434886f3027e207c411887502aa2a4cabc8b6882ab1a8443d8b68820706e4031409980ee2d94031809916c6040c165848f06f2145c5b3870d04ee02fc609857b10ed040e031875f0de621bc29b8b6721ee2e6c3558ab915d62a4c87f80bf1102057c5968a36813312442bb807716ca1a4437988230eee52cc5b4407796d2018c04c864b030207140e08a3702062d1434e807682070b2c247857f29fa0554677409980c62da43548689124a02fc37a8083168a15ec6b988830eee02645b3866302160614aa394cf16c5026602988cf0d521a243d583b7253a29bc8fa938d0502100c62584930322091a041c06316d21aa434e8083121a2a4c155954705ca2c5c04c8b6706ca08ea04cd4510cc607147d5407795d6018c97a839f25e201da031cb6b13621c4c03191cd115a21cc89981c916ca040c05f89dd0df2465c5a28099152605fc5b4409983e202620f3c2c716d1040e0e4810316c901de03b8b668393049465c8a9300062b1c5b341b59a5e0b7a081c06305be390c0f791cd115a026643981b481072da43548c17017e1bd47348a37053e2a4a031ca370e26020c05f89dd0e3622b40318cb91526536c6c5868f16d1018e51b87130106277438d88ad017e39a441b94e30df21c640088b6522060df45498b4521c61d8404186f900c5020e51b808302060492041ca37039202645b18527010507265b291cd115a21cca8d81ef036b3b445b441038afe2d1402281c08133162451b80990e3622cc3bb80830afe2d1434e839f024a2da40018ab516cd026629495a70595020e38d88af0de2020a031c7130de228dc05f8e6913ba1c6438d8011115a22cc45788370eee538c0318b65010732e48908a9280c71604881837d15262d1435093bd16d101168bc8045024a54bc08180451e4e34bc2c7839309ce131425a84e90a02018c0228099029e06d40e480110b5a079c8ad87f10106021c3228e4303ba049456781ed041a2c0c5868ae3150a1bcc19884de841b2b3c1068c1116562af437983310c3508362b6810723d233c42a291c3055237dc73c891508ca125c63041ed96362c2c3ba8c0c83cf049460e41b5839206d40f3839309ea163c61693bf010e06aa0f3c0451e4d06d6a978045024a040e0e485ad008a3074181921f03863c5a022c1b5008a31a48674045a37e083491281b50942070c0f681e709360e4c2c7804509d2139c28083e107ee1ba408181cb1fad07b60da83930b1e244c83881ec841b34bc0f381b509420e4c2c791bf1c86139c3b08c950dca384c598844d0fe107b61c98d0907ee55aa0f3c3930b1e1a8422c8ffa836b06d40e4c3931a5506d61c9858f036a0e4c9478453185a108a0dac0ab2282358a0d6ce211ced040e3898d2b263e16b40da81031e8501de9aa8076825316140084115a826253a062c0311e21004600881b90229004608a81290c962d84062801116da06b461589b2835b1aa45b94011822a04a432580c516c219a4008858d0ebe06dc29b870f15da26cc0f385090343041c7604129822a0684437853716e21d7c5b790f702522bb20d0c9b316c22db42d68b6f022a46fc287859b00220454576810723d22c6439b82bf266e3afc74a85350e4e1c8c0628eb7168e0ebc1be8eaa830b1c343af8184831721bc12e415f8a6a063c2628c06822b2dd408a8cb916de062c5b98b75239a22b44398ed103de004416f8e4302bd062e5ba86f9022a4734456913310e600440bf8b72822b2dd408a8a4716e5003eac1800e8183030412b415f96ea26cc05f8d0f168d052615083390912165466a409183fa22dc3de869f057e42c4048936902be08cc0f6818b02ad02460e082ae8117123c165404786f60b2a008c2f900de00448bc804705f20524037886f012209a451c813f0d220a345b6808b13650526048804715da2dc4094c69102920c0458c4091a37e0be2023c04716dd00460238b6f05f246fc048826915ca0c5c426801116e1024617c806f10de293c5a3806f05f21bcc134869710da224c4378b6d2076) (ReplayFast.packedGroup 6 0x3402e951b192a01b42ca954f033e051c68994150dee4ce438a8cc911560ce43be406d80020034022951b266a2aa402f91cd115a01b4a0a8cd1083a0216055805080db1bc40c0405f8002017400d9374801b000402e801b26ea2b3401e923b003600342be8ab323b22fda006c01b001729fc8ec8a1e800301748e688ad0002002c00d8a7f17ee20dc00d8cc48017000402e800b05be162400d897b0a62546c94081f52889002e00d8a7f281a309c09291cd1156418c37c859d116a21ac120801b05b200f4607805f289a48e468d83ab0d5e06bc0054001801a0c148e688ab20c622cc3bb86f9048251ac5238689296644ac15382a308c6064400083f1067d00068e688b30fba006c000400d80ba0b7c1e7801b1652006c51e89330019002e8e688b30fba22b400d86f1061e0cfc000c7fd24121f34114804d0002002c0f9821c80bb006c02e810f0036291c5c0405d810a1be48e688ab20c622cc3bb801b00da01745c04085a68e4734455906311661ddc4569133106e006c16f80850a8242bc0c786f903ee02645c08933169626dc07f8a47207652cc895946b054614842bd82a708c60cf490a821f048e0c2492a92dd25f6340a042c125057a4d1c8e688af00361bc400880c7284a207c8e680cb010a4e2404c830b1592020a065c01b16ed031e00882df268e09048e688ab20c622cc3bb88af0036053c378858d01960c14011818f175e207c5c08933066e51ac52394b30b460a8c06340cb80220b7c00d818b175e4d1c8e688ad00361bc404c8b81169603fc354830c8133006c58e4085915e006c3b68ca317761014607405da25652cc523814928d5012612f82d480374734456887300ba546c0f78ed1115e032c02484c10022131426186ed010a006c37884f903be524c725405d80ba07bc04c405d810a4734065801b115a21cc34b805d0c31026669d8049824a43e406580850d2e4734456887305be0264a8d81ef0c320dcc92681c30c2617f42ff85f722da0f3c15e88ab107e418c16c941f1a561394975874500221404377871105da05345b388a31df6516c02493e481331644a0f8e42810b049415e91cd115a21cc0428099169d032e042860f268e47344568873017e032ca9086128197032c04285fb169d032e8e688ad10e61c4c9a88164810b021416f801b070e532400d8125239a22b443982bd05be0114042809929da036c09f80f70195036e1c386a10183554c8a04099a3c63b42042c08502a2006a042c12501320b7c02282bd0036473445590630e26030404f80db01ee0214008810314c615bc3b68a6c82071be44dd871916b903de16f804500361c4c3b090e300222dec87d80be810b1614042802f286e342c9ed40db8e26006c09291cd115a0b7c04c80c1008a524c06587391482362c5ae40cb915a524c17540c1857a1a842c9808709f2030406580db290200bc85f8272819714e4011802e81831a843b182bd09f2030485f8d368183021c2c9817b162252b48ac929a8133006c8e688ad10e61a8461a81ef1da224f2046c5610021006e04c80cb003647344598777115a1fa44398153029e023438982df079e01144ee9275019616e434c82a501ee07c40b3932a8037026406585b90035026604c85b905be02343078acd0182040c928409985be0f3c04688f5152e473400d88b3115610943bb906301320454153817f25ce4c542d28499105a0a8c12a834882ff1aa40704115948e2a72060c08d01962a5c8e68a8f268a22b200dc11502fe049400d91cd11661ddc45687e910e604540a7808d05be0af41e780bf051226b454782a501ee148435681f124ea0304995401b8036183c16f818ba48a057a0bfc60f1599045608a8153811a0b7c0a980450a62546c0f7817f26d6473445688730de218641b990c10303083c008417f8de202348e688af115a21cc0a982df008a28449b58a3302fe49d20a9d1cd115a21cc0a98a112af229020a9d1cd115a006c05f857d02a6129c5434153811a0ae208ac0cb152d006e307808d00362b34928401b803606ac09f8181239a22b4439951b10f229f200dc2e102a6045400d4181808a0b7a08ac4c10b12049439b860f2a3607bc08a8711239a22b443982df050e1854926401b82a6183c00d82f727e105fe1b9837929ba0b2c0b8d3610021054e0a991cd02e202fc2be8a190dfa28345114171811a40fa0a9c0bf011a1a648e688ad1b16473437c8a0d148102360468125239a22b415e887305aa07bc76894cc811b023409291cd115a0af443982d503de3b44a4c408d811a1c4c4ee81e0811b1cec30782df008a05c48e688ad10e6054c72186490b22344c04680410405023600f8029296e06ac04641718df20b7c39d860f0a62006c0b88717218222b41b98e452a35006e16f85310536006c101951a82e30b7c39d860f003e1c5c456887304ca546c99c93f12025059e35680c082cb1a5c842415f8a62009a0abc377059505563a287430e6e4ecc3e98176824f07047e840dd8382079206cc0292065035e27c93de819b4b5c00840278c9a38fc6038e7f004e2bec5cc40a3825606c204fc1f52775020e5b4809f16ca0264051934b01062d1403185fb0d5222ec165806516c61244a348ccf1902092400881ef017e0dcc85880d9218101969a582bf0e76018c0b8886f00c9028e04f8b65019a020c5a2809900c6)) (q (ReplayFast.packedGroup 6 0xafc00782af019354ec98c4063839e0722008cfd1058a033c197822306560ce406480bf001e0044011805d029e0c14031873b0382059c0dc84b90ade183c04189dd0b421c0c86991c30eb646ac46787b90fd220dc428880b245a385c5ef93c501f60d5414181ef085a094a031c2c5019e0cac19c8011019202fc2b786f500ba1a549e18062819f004406480bf0ade008c09580cf0382052c0da88a10105033e09e82c511e6008c83e82d4819316444798023057e535c9da938f038e0e440fc8a74812306ec09c92a08047024400780228123003c04886a30021024606d8083019610142b880010bf61bcc0f193c5056a2154441815904461d4a02fc747001e017a043c2bf1e96319a02ec00f0181008e41a800080230504479800f00221ba437586dd24050046011805d0e6e08a43a68011025209542ef86ed02ee0cac19780c904dd0046011873704521d3404380110bbe05d2043c02300ba08a400786ed04660cbc4479429083a08d432890d5199a00040bb82590c4d017639b8229001e02d411d801102521bb4200847b08fe0cac86280cb036e50a419c9303009350440da40238356003e065800f0046017419c8141027202440008049234a4a6c12680db080a1aa489591350489012604880010bf6003c09e81410256033c479828d031e054435488bd01b5008e007813d0046063c7e8402981c21aa48dc4023801e050409580cf11e6024400082bf0652032c0a482230bf6008c1468ecb111a215c83580da804712e405f400fa69e033c47980910092008cab480870052090c016800f024d00a62c68029001e0362043c58d010e05e2011c0cf11e60a340118113031603ac065418b8122000408ac37d01b5044e048818b0002044c162832f0446032c2fd8ecb111221d495441138226008c0488001218a0ad4065824d02a2066a089c0cf03760d0c067858d02ee0afc197825f055d012637680cf065e01242c681788047033c479858d057e4d3c5708023065e090c118823304aa004412381a5199a410c8ea40cfa24a033c11481410ec24ab49a7809100020644067822902821cdc19c811304c60c840bb9477032e045465b8128822b032c2009411036a1c4495d924282270ce4065822902820cbc37686e10dd60b1412a801108024f5414788c128220a6433081b4819f044c14d80cb03ce033c0b1811483cf032c04880010bf61bcca3480e109761c0c0f388cf2266227c9fc9404853703fc2cc812b05361544065429b8ada1664095912501c2079c8e5854e831f063c0e0428f865e0cb40d282b282530504114825681471cdc3b090930252032c0518c170001028e15f83110d523b4480e8871044603fc051832e822723cc15f86a10b26021c5708d990a722fcc089849b0946062414d80b9233e0a3c94d429b827256b495390c88227164c089428d810e164c350802315c214e4017948d024d0496095825681d703ac0b1812481db03b444d820c85134f54138408d843a0232143c03d043a138a141c3cf070505161e7814485030f44165427787aa0b2a139c495059509a61da82ca84cb1504265425d8a82107a008c5630021095e2b2801084ab159c008424b8ad20042123c419002108ee2d48010846f155c0084143828600420a0c141002108ce26380108453161c008421d8b060042107c5810021078e38181e2804f4a2c013420d8d1252ca048c8f3012101ee325807a84171a246f441f78ada2e72002c6e7000907d61b8900082c710142d0816280c315ec03041f38382054a0f6d40522fe44aa0f3d41d019503de0f380f7008a55420f3c0db0afe026207bc0990afa03da0f2cfb31dc615247db41e19eaa086c7d741df86f20b2a0ebc48d0595075617982ca839305747d6400180022e0a0e3c00105e9004e000801280f7000403d41b9800226f20dbc001041506d60008b86836300047eb41af80024f220cfc001247906460009270831700045e941818002402a0bfc00125a9059e00093cc82bb0004618415380024aca0a8c001266505260008f28828f00044a04145800214ba092c00117c504560008c0c8207000459140ff80022df207bc00116bd03ae0008bb481c300045df40db80022d42067c001179d032e0008b88818f000457b40c180022a7a04cc001148501b6000837306fa2e0c0fe93690c0e22dc067405f800220d4a278b8280bb0c949d7403d8982004200dc737058a1bba006c6ab16fd002e1528a9a80070c0c7d140018016000400686870d3a000c928813f036a5062001c001001a1a7465c91cd11661ddc00580030356154ca66903b253d00360068001003615ac65c8aab24a2000400181b50002002c00d8cb9239a22d443580030356161c2a9929f0a3241040084003824a000465c8002803715ac65c82df239a22b437894510b265664a73886c801b000465c82df239a22b4389800b0de2003400d8045027e1d8495690132b3221b200dc00d000232e400587130ec22aac3a692ad0e6a404c5279250801b0004a8d8cb9001a531c56b817a801b0004a8d82df072a0302001c00329cd002e0008cb90002002c09280031815002e00580011556003409280e101d6000c568400d8002075c09280031535002e16f81450003006c02e800100160b7c02f800d00020174022951b266a01b401e815c80db006c0228aa92646494201ec03d0002) (q (ReplayFast.packedGroup 6 0xea02fcad728e90176000875f00de14dc89c40359bd606aa00bc0031562138a007c50f0a122d5a001c0010e92163c2c48591043a005c399872b0dbe1b8437b870d0e1e0a740e1800300ba003c312808f08f200d402f85a11e85017e5b386ab1e8900d601a808280bb00043a480170e561b7c3998591000616240e1821d0e1e1c3437b86e10b1e323415580550c964b6c02886bd0106380c01ac14d0d5600d202cc59913d500d62b59349029a015c37985f90d32168401a85a109760a7402c850f012a151202cc4bb169228ec5778073020e436c6b09337163500d6a75924a802f00043a4801721ee2cca00bc1d1002e029c8a09056802f074402c84e50002164402e94eb002e285c2c7864b242232340e8858903861d24178856b15b643dc82b935500e207bc01a405d987a074427286ed098a130c06b4059987a016437684c50986035c0008591002e0fac1fd858f191a07442c481c30c961d24178821d0556008c04b405983a21392011caa92a8e043c37980232952096ca0040238112008a029c50f0b2e3cf2011c2a5152e2a3c24881f6802f015400080170e921d2c39786dd00cd005e000874900aa084a001c3a50e96000c272858f0046005c644919d017600a408c809f0166029c90395c117b900a68df8000802f00043a4947d05e2162410e829d0386163c2b5874b06e6323488780510456074485f828b01521af488a81ef237e4d1c0d6801701362de451390ad01ca058476640238b1e13943a48029191a443c14582cf004500a600082f10389008e000821d0b120a7427281c30e8a506c3908013802e26d2007c0010c9612a2001c04309c900060018001074a000c000807b038e059c1558127060607cc8ae4001801e0174000800f01b61a5c00180830de600a401181030302014c07f857700260182029c0290046003c0a3800302be017a014c0c10002014c007c05900da003c0348003008a07cc014867101ba3f8a02cc06d001e000c022805880db000c022805502ce19c479a4069800601149228c011df901860eb81d480bf015429e405d801e000400180db0206004c0ef808b0492032a029c0990b9a036a014c1c10dce13e413c401b807a023200cc0b321d5004628490d91541000e06586a90006026400880db017e1bd407b80910032003c14f80c080331aa404c80f7035e040c02988232b02224c06381c10d8a220c15081670d4243b4000936903fa06d462f874e802302fc00c80cb0122000c35486f501ee040c04c800f0182067c04191210e0612dc41c8dfd00520ce4664822300210066065809100061aa437a80f7060a06bc0298893119e09f406381c10022089c02e80c0802335cc44186a90dea35343d58001036a4da4060816700c1000e05f801101b6024400d8d730eee15ec00c80c10dea000c0e080cb00bb1aa409a86c500020a849b4869f03fa09b411081b48037006406080030372070402e81030022036c05f81470106277406584b70af630a400093690f7a06d403686010ff60c1c82840198006021405f801101b615ec37a801b012205fc08180691ae621b43fc8883119e032c354822720e6335c34182250daa10042ca812506390046008800301220704065805f036a057435a807f02ce0aac0d88ceb003210049af407f921a0274000405f81960704a288001013a032c12880c08023004408140198d3a498c316401180be0042001c003017e040c00782bf055e223c00c8140800702441828153068e02fc06386f5056e01fc05c80db0146059c15580028147054c05192fd036a1c1416e875911a61ddc46788730f7e022c9b486c50002086c0b240b98e0a0c1400d809101720604350890d0002082c06540b98e0a37f4051c6a9019501fe1828153018e0adc05f86f5028e0d1c2bd80db019601fc35480c1078e0c0c7f240918d12032a03ec4b7030d01960de807c80c716845b34047a49e564c9a4400f801e024400080cb0bf6052402382c5038201140418703059221d4308837300c6083406d849102c605c407f406391262244899906303d9011e06580910292093404880010bf60afc90d82c903de4d8a007c0910172003c0518001057e032c2fd8149017e018c43a861100ca011a007c0b90122000406585fb02921bcc00780f7104622744419063057e09340f640b98172028e04880cb0002028c06792a910e6224c06d903b01fd033e08a80be817302e40488001019621cc18940b9858a024400080cb0bf60524379800f01ee233c05f80b91046220c0f68703010502e616281c100cb003c04c800103720194381927f10720b22048c2bf1a51018e03180c68033008c008869d0196036c00c8157011603b2042c0190381018e38282c88093405c0988b1e805302fc28f815709a9006e2c680ff0b2608a406d946901950066007801100be008c0d5809101961d2c34382bf11e6535c06781670556018c00c801b02824d3c2ea833906820ba466d8029017208ec094840127aa48d43308048805306f4950401b8046004400788f3019e059c155806300f60afca6b805f0e9600a49a785d528520ba466d802d04ca006a014c085004601ec0a888f3057e535c09e8cdb0256004400780cf0556059c02f873704ba021c014918d0e2219940e5836d04c900a606581b50d6a05740d98fd51f8a150c014408580460afca6b8084819f) (ReplayFast.packedGroup 6 0x2074c275000102b6056800081cb0d1400040e18526000206ed27d0001036e730800081b33c8c00040d7aa4a0002067d2610001032e4378000818f517c00040c5a7260002060d38b000102ee9788000817341fc00040b58ffe0002059d0a30001028e29b8000813b1cac000409b8e4a000204bc75f0001024e3918000811f1c7c000408d8e1a0002042c535000101fe331800080e7199c00040678cd20002024c7290001010e3938000807714cc0004019ab3e05ec3a6808104cd00562cd8e7a8013010c034803b002a002471b804900324012024c1d12035006626980be802b01bc0348029002a02340244015800201bc01d80290b7204fc003918106b2006439483e91cf630ac352806722be196c00a8b1e80cf00a403780191cf62ccc1f483590b72019c7de8e851c5213dc08e8fc905de3c2200cc00100520d64947806f0b72391c07c94c52b7a0bc400c85990eaa08a4824883d02f50066000802900de4a3c2dc83591c8e03e4a6295bd05e22c7c38085c710ce218c42190630eae41140148b1f1cf6006425b84fb042e0412033c00100520d640038729225a39ec2cd80930b8e53144328837054a56dc6f5916b2b72177457340098052002201dc0011a4202640348cc900520afc99b81330b722b5c8a080ab0076399c78f8ef905b63c5479d808f00ce0fd44d190d11c2900ee0008d21228202ac0548099199200a415f9337026616e4003807300fe0234047872907d2434401d904a80ff45040558ad7013200a415f93370b7214042e090d114f63e240448eba80e72b5c0398091011e146c05f40679cce021479b4043805201bc0218067012e01246908346809301fc024901a80ff0004014800700fe02660148194812f019c014808c80ff0d1c03f408d8002001c8a085e300ff405c394901a80cf00040378029000e0ce403382cf00fe023499b8cc9011e14dc4da8091800214dc003872915ae0fa48a080a90156396c01d8ebb1e720474724408f9f0e391c75c82db208e000433490ef1bca074c7e382a515ae36fa046c00100de019c00382cf005256d48c083590a6e345c72380f9298a43d40ec8bca80ff0004014911926aa21bcada406780020ce401480672a7e3324ada886f00eb085c10a80a90f75019e00083390052012482385371a4256d2024c0010052001c39486671ec63e1c10d8fc707d6034c9448d210091010e021806f005201d41a3807f011a019c2249180811b0d1c1ac8e3701be0234ae19004811b134c08080e9028901fe1a38085031a0d6478f8e3701be4a3c6e380bd00fd01d6280903d010a01d2045c1d3047901d669080752281022601482db1341021608f81211c2101fe019815b228501d60558063136901b607e879d0f060a9403a404380da40f4036806900521acc84c8e9d1bea010c8c084d31d5101b62808029251e01b415f93371cce37d46ae812302b626d4647897e80db00049478069005201b403995b517963c8c2f685e121ea56ac2ac94c480e700c478f406da51e0d6474e8f1f1c6e460c6bc817312fd01a601483470bc64504690406780ce426c74e4067823e38da031c0011e4617b4043820e8037000410e803d09c20e2417881692a62006a030c0010a6a01ba02fc001000e01140e2405d800612741e440559fd20664633405180021d7c29a80030c96011447992ad04721a8a01fc0010d3e1d7c003805503fa14dc0ed403b8d72196c00a807300c62d9c0838ebc807305041954007a1f2001c01c90b1068d00e602f8007800e00fc01c821700a24cfc7a840078072001c028805d137100e6000806f00a201a2003c06f0c5600fc028803900da001c35d92a3090a120c207400780da00e4028803b00ce001c09d83eb1fc5001e000862b007201b40339531007e014400391830d6e3b947ed8fe10a92092c12b86df24e5001e01c806d00ce18ac02880071fbe3a342778fe0800f00fc10b80072a6200ec951834d079a06741b5824b00c20fac7fe4067807e18ac10b800700a200eca7b86b70276019a036c085007200fc315805100da1aec05a848509060464a818fe080db00fc315807e807300e4036407fa5461aea036c07f00da02161fe894880db00fc3158217000e014401d813b00da53dc2408fe321720f8c86f407f8c56014401d807f07d201b404280891fee3ff42e283e31fe502262e085c31ff20f8c7f8408587d600fc0288fe31e32065c1a6407f807e18ac10b800700a200ec4a48feb00da53dc1fe80071ca617041a681971e2618bc78d4067800e394c7f584ef0cfd00fe033806f0002014401f80698cce3f8a01fc051007600647f094ad00d201cc038803e80e727fc2cd8b6680e308244d0406d96ce4bf458040598b420162033c0a900cd01a602880c480cf0d1c8a090b080c72d9c2cd8b0880c3018c104812e80a300a4000805128ba00ecada806f073a19a415595b700c22c8476782a515ae450472d80d51e050186000870d039a1d1c10c405180de517473d945d007656d41ac850f0002517403380610cce2c7c16b935505a61bb437386e1058601a40fd80010cce42f41f580510d7a394a034c2d728ba23ec99a90f280cf0004a2e80610cce043458f4061a8ba38c41ac82d705a60b0c08b8e97023a2b5c78c4035800204cc334803480bf178c8a0405d85a634cc02f403b80021d7c02e82d30dc2)))) (q (q (ReplayFast.packedGroup 6 0x3c01480090022041c7514011800604fc0088aee80370014014807480330064007800901f600a415f80991a424cdc0668027251e4504020931f02f605cc05580d50bc609fc00d822d193e00d410182410be60974701811d1cde354c7428e83009a029200cc00f001203e40149207015e008c00c89051a420b54a6282c3023646da011c2ab130230cc00386e100460b5200cc2ab240e49ec94780d3120a3a240aa801902e5009e9478ad7191d0096014808a804716340329140802f000c01680be802355b408e9152801f003c35a8e5505fa003e00b80230266032c0768029057e003c5bb80090a36020c5c086890021003e00180bf0d22008c09980cb00520afc007802501060046001813f1856166c8a28ce70d52035c8788339002200e492740258006008c09980cb057e04fc0418703245a20e41648b7a801f000c0078082804701bc014802300020094013802d8a12020a013c003068e460435a8fa5204900960118017000e1b6c072803f014600040148347203e000c1604023800602fc0118029004a020c61586a92379009600180bf228a020a011c029068e56d457792fd16f2001400dc0311e49005e1558e2d000601bc00b80a30ef6551c2848e4e802f000c1558029027e02fc71694c10106041425b8c2b01ae1b041544015854a56da004c0bf0007002400180b500dd000e037800300a20052001c0270006006c70080168037006c06a910f263a12aa00bc00318ee4b1401383cb004a005c00a87370012008c041814d0e0e00b41348f611bae3f0c1278057275609ac92789bf01fe088c35380a1006d008e00180270796008c00b8f3b1e6209dc1408f3f225a3cb2016c08304d2005c81c40278352000e0428002804b006c2c88025010a138a012c5912311008e00a873700461d2c2c8821d0bb601da011c01b257e021402a84e08037002400b86df00c2027200bc0490007000c03784e3098a002427483890736011403d8015255a23cc9ef86a2802b00a400d85b9002a018403780550c9a070a00ac06f003616e400a829d010a0a1a00ac06f010a000c00d8347002e005453d80232a72166401e4015802e005400d401780de0214143806f010a006c1a3802500de021401d80170036011473d850f00a63afc04a802d004d00ee037801b068e0d64042802594f602140018009004900b647f89088047098480f401b80de006cada802d004600ec0048043013a1b7c1f7924c8087006cada802d07f6008a016c01b2b6a00ec2c4806f00aa13a200dc0830012006c03780850006009627484e307da031a00dc01b004a00ec2c4800900de017c0748f5a804b006c1a38061000a040c012805500ba101c72d805a804b000c00284e1007a22c414e80fd080d006e011806100360a74143401b801201bc05a8061002e017c58d8347080e006c01680fd0162009c2d08111144e3e02011c0090b1200ec2fa40098e92010c274806f0736027c0218029002e0374022807b0e92026c04b828709c60a7437682d50406417401280090356009a004c2ab00460024041409f80de1d243a3804318f203841cd809f24b503863a4804309d103763a4804309d20f7c03740d78d522bd2062c4d3022a1dea035c06b000a1af414b854b107a080423c8fe9012e068a060c3592302146cada40bb852a44f202ac39b071201540e19065008a54d40cb812d004d015600184e30dbe0a1c022809701ae54140748054800f039c0034093826e001a047c093000d020604780068093012400340438086001a03bc1c300aa0372002c00500e601ba004c0ef14b2284c67940058052001403b85e5174a0f8445894ad015a084435c860b0181001605d80770a02069c00081c3010200142b585910b2608a40b6802902024d3c0628553253e124400440c5809602fc06284b916924c6c5bb40c5955216648d0400580520012056c08d25b1001600094ad000a1f5410840058002064c35980011162070ca568f930d720234002865901ea2aeca9381788103000445894ad03860234040802911e6065415f8ae128ee0ffc09e8c9c8103001c03b80011162070c04680290202010c07080c5010213e484c4081800e070ca56808d0dda0b3c83280ad274e260404040ad805202b445340c58dce031413840e1a2d65594acf40c583ea503a05dc077000252b4458806f0052180c04686b920ce031488b83db188102b61e0806e80ef00a4046809d012e52b403b809f042226040e195a30176040445887410e8e1ae432d80050cb213e41b682d50fc204b40b58ea680ef023404e809700ee070c3a484e301c202b402292c48177025c0e187491f3501de05f808d013a025c03b94ad21ba00a405d82a517a23f3a05dc1011162070c4c9851b017656dc80f4077811a027404b813f00522d5c0e18101116226d454b80770aa602ee068818880ef023404e80970d2a1bd43a3881f10ea20e403b8b7703e20a1203bc0bb1c4e01da070c0e109c6534c0b580ac822b000c27441138d562f52040c08103d1043605f82fd1855006693d82ab24a605bc00c410b8d42116a082d5470b365302016c215042e00b415641038006398a080c5e318d901fe046807f25a503fe1398a488137026c00340b387d60fa405940fd80060f3448084c309c103de0038f6500923d8a000c185000103b6085800081d70bc400040e781ce) (ReplayFast.packedGroup 5 0x1c1c03e4011800201244db95b9001a001a007c80101760c948bb400b8002003c00292bf2132002c0338a17003a043c355800115be2b5c1508049005201a46908c93002a001c0358dbb150647d421490fe801f01a4001800f00221dec50b85092a8d0046001800100de01cc00586ab0e02019c08783eb07ea0fec3bd80490052285c0098011192a450405386bd02363d04728811d1d85004e01481ef03e23484adb401184f600040248ef51c363d7407b8f5f0186060c566837f06ea133c027846126b22f0410f820701c608fa007ca170002012401881d11e42382c0628f1c800f4084752811f1c7900060148b33001e00a400080992a7e0d641a391e5251e0dbc13580068003003c014800100220d640128d208023003c0008029015e49ec947806f267e034c85f890505223a2401082d50166547410289b8800f285c7dc4001801e006401381331a4207bc0088339269e33241118023000e050c09e8c95001208c48a080ab01aa021c0098001015a26d402c804707d20f7c70a8f3c8027009c00883391a420afc003934f0286003c0118019228202ac04380d501e600ac39b860d005a023c0318058800f009c0088019001e004c37486dd000e00cc066829d005d00ce69083391992077447987370126001c01190ef044607bc15f8019001e450487992bb008e311432089ac8027009c69080110672332401190ef269e00640078013019a323c0bd827f005f0164016cf8d01123b12009c0271a42004419c8cc9004607749a788f3057e1cdc00c800f2282010405380ab01aa03c4017955704661bbc040808f2222018c11b80128047348415f80291bd60322008c069004e00440078d212282035405580a900824a3c6648133004602b499c83df05ce40a44d640278032003c0148359068e3c949478e3b1d46372c7dc80df0066056c05e806c804702340378c3d0052477ca28807f04320a241e1836d0e8e02ca00cc00f005201a456b8d2106b23caa008c00f0052144a007c069001e002407c8029002204cc15f8d21266e009400c8a25004628ec8a080a7015603542da80830b36231461540238146020c00b81a08033003c0088d21057e0094099809900524cdc6649141015648bc06a8ad7002e00648298e03012204747634011802200a4599800f0052002407c94c5004e008c00180291cf601bc01395b501824a3c1f983e9005a2b5c98f817302f62b9c0959171045100b601482d51882229cadc88e5163d008e0018029018200b4011809c805b1b840be82d4804f001c2c686e105760b52008c011000e023c3708017006207647904011802e0042011d28f2b7900460148b330106)) (q (ReplayFast.packedGroup 4 0x7c8e780b90d0e00442ca875d170900569478003000e009c005909900420014068801f05aa0b0c00d80690b1a162c107828b00f2174c6198fe9268e363c00a81e4801700a40378003001e001c9478027003a005c00f801b00d22ccc06780d9268e0a2c155800b002a042200fc00f003a000c8a08ad7014e02ac2f685b701b1006e00e8003001e34848a08ad70156018a00bc1eb0001003e117800080070074003800900de0064001802915de26d40418107096e2ccc00b870516ee003c5bc85f90412007c04c8e748033001c00c40138026034406c400d809200a45998209020e39d400d80da80070034037800100e600940018b66804b00243558c2b01050036037800100e600344dc91c10b36020a006c025000e00240418027001a30aa013c06f00e60002012c007136d008e003802915e100560038029163e56e4adb801518a5005e00b89b4803f56d458d82b70db2438200ec0490001001e003806e8007000c086400f801e03aa00cc0030095004e00781be802317ac007c09b0001001e0338000800b002c15080010092001456b92bf2b86426456f806707f6007c00e802104d6403ca84806b0216003c0148d2119260b549a39431056a02dc20e8011002600647028113000e3e1403889d6803307847be40138006460473d8b1f15ce) (q (ReplayFast.packedGroup 2 0x2dfa000c083001e00740018027005200540088595000247045794001804e00a400480010016069c00d8005163e0d64284800c800b4a3c0078001003a000c0048019004e1c2c00a8011002605e437f81ff003e473c05c868705aa0ad425b80050bf208240c381130f2d001600e800f0006009c00a800b000a) (ReplayFast.packedGroup 1 0x36000c0038001005256e2001c00525fa000a002c0010045000e0008027000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32224 : (runProg 6 (evenMask 217) (s32224,get4 s32224 0) p32224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h52 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3611,(R (R Z7768 u28 28) u52 52),(R u1 Z3 1)⟩,⟨(R u90 Z910 90),(R (R Z4885 u76 76) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1871,(R Z5791 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2518 57),(R Z7061 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z290,Z3787,Z290,Z290⟩,⟨(R u7 Z1143 7),(R Z5047 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6248,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2741 u61 61),Z7241,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z464 u26 26),Z4328,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1424 90),(R Z5474 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2242,Z6633,Z2242,Z2242⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7429,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4739 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1734,Z1734⟩,⟨(R u126 Z2377 126),Z6933,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z7602,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3665,Z7793,(R u65 Z23 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),Z4932,(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1922 u117 117),Z5830,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2607 u122 122),(R (R Z7105 u52 52) u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3837,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5249 u107 107),Z1182,Z1182⟩,⟨Z2067,Z6329,Z2067,Z2067⟩,⟨(R u126 Z2818 126),Z7262,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z553,(R (R Z4431 u32 32) u96 96),Z553,Z553⟩,⟨Z1484,(R (R (R Z5517 u32 32) u96 96) u117 117),Z1484,Z1484⟩,⟨Z2258,Z6692,Z2258,Z2258⟩,⟨Z3106,Z7457,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,Z5685,Z1756,Z1756⟩,⟨(R u63 Z2413 63),Z6965,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3420,(R Z7683 u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,(R Z7838 u52 52),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R (R (R Z4987 u32 32) u96 96) u117 117),Z1076,Z1076⟩,⟨Z1956,Z5942,Z1956,Z1956⟩,⟨Z2646,(R Z7155 u74 74),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5287,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2115 121),Z6424,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u56 Z2888 56),(R Z7288 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z635,(R (R Z4464 u32 32) u96 96),Z635,Z635⟩,⟨Z1590,(R (R Z5596 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2295,(R Z6894 u74 74),Z2295,Z2295⟩,⟨(R u126 Z3195 126),Z7485,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4839 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1794,Z5725,Z1794,Z1794⟩,⟨Z2461,(R (R Z6999 u28 28) u52 52),Z2461,Z2461⟩,⟨Z3455,Z7715,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,Z5016,Z1109,Z1109⟩,⟨(R u7 Z1984 7),(R Z6116 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2665,(R Z7192 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4013 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R Z5427 u117 117),Z1369,Z1369⟩,⟨(R Z2183 u122 122),Z6512,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2957 121),Z7342,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z666,(R Z4589 u107 107),Z666,Z666⟩,⟨(R u65 Z1689 65),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2342,Z6914,Z2342,Z2342⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7550 u52 52),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4861 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,(R (R Z5757 u107 107) u117 117),Z1849,Z1849⟩,⟨Z2495,(R Z7025 u52 52),Z2495,Z2495⟩,⟨Z3522,(R Z7738 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R Z7774 u52 52),(R u1 Z9 1)⟩,⟨(R u20 Z926 20),(R Z4892 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1888,(R Z5797 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2547 121),(R (R Z7072 u28 28) u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z3805,Z294,Z294⟩,⟨(R u7 Z1149 7),Z5224,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7245,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z514,(R (R Z4372 u32 32) u96 96),Z514,Z514⟩,⟨Z1449,Z5489,Z1449,Z1449⟩,⟨Z2246,(R Z6648 u52 52),Z2246,Z2246⟩,⟨(R u57 Z3033 57),Z7439,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4743 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1740,Z1740⟩,⟨(R u126 Z2386 126),Z6937,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,Z7624,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7801 u52 52),(R u65 Z31 65)⟩,⟨Z1044,(R (R Z4966 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1926,(R Z5843 u117 117),Z1926,Z1926⟩,⟨(R Z2612 u122 122),(R Z7123 u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5262,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2077 u120 120),Z6348,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7267,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R (R Z4436 u32 32) u96 96) u107 107),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1495 u94 94),(R Z5551 u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2262,Z6708,Z2262,Z2262⟩,⟨Z3117,Z7464,Z3117,Z3117⟩⟩,⟨⟨Z762,(R (R Z4822 u76 76) u117 117),Z762,Z762⟩,⟨Z1760,(R Z5708 u107 107),Z1760,Z1760⟩,⟨Z2429,(R Z6972 u28 28),Z2429,Z2429⟩,⟨Z3427,(R Z7694 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,Z7845,(R u65 Z71 65)⟩,⟨Z1081,Z4995,Z1081,Z1081⟩,⟨Z1962,Z6044,Z1962,Z1962⟩,⟨Z2651,(R Z7164 u74 74),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3879,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u121 Z1277 121),(R Z5294 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6448,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7294,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z649,(R Z4480 u107 107),Z649,Z649⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5601 u32 32) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2310,(R Z6898 u74 74),Z2310,Z2310⟩,⟨(R u126 Z3202 126),Z7503,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4843 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5732,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R Z2477 u64 64),Z7005,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,Z7724,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3761,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z5022 u107 107),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6176,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2706,Z7198,Z2706,Z2706⟩⟩,⟨⟨Z410,(R Z4021 u76 76),Z410,Z410⟩,⟨Z1374,(R (R Z5433 u32 32) u96 96),Z1374,Z1374⟩,⟨(R (R Z2188 u74 74) u122 122),Z6524,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z2961 121),Z7378,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z677,(R (R Z4607 u107 107) u117 117),Z677,Z677⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5621 u32 32) u96 96) u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2347,Z6919,Z2347,Z2347⟩,⟨Z3320,(R Z7578 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4868 u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1853 68),Z5763,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2500,(R Z7029 u52 52),Z2500,Z2500⟩,⟨Z3528,(R Z7750 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R Z7780 u52 52),(R u1 Z14 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4924 u32 32) u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1897,(R Z5805 u107 107),Z1897,Z1897⟩,⟨(R Z2581 u52 52),(R Z7077 u74 74),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z298,Z3826,Z298,Z298⟩,⟨(R u71 Z1165 71),(R (R Z5237 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2044 56),(R Z6288 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7252 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z519,(R Z4405 u117 117),Z519,Z519⟩,⟨Z1459,(R (R Z5509 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2250,Z6661,Z2250,Z2250⟩,⟨(R u121 Z3059 121),(R Z7444 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4749 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z5663 u107 107),Z1746,Z1746⟩,⟨(R u126 Z2393 126),Z6942,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z7634,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7813 u52 52),Z35⟩,⟨Z1051,(R (R Z4979 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1937,(R Z5864 u117 117),Z1937,Z1937⟩,⟨Z2633,(R (R (R Z7135 u28 28) u52 52) u74 74),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z326 71),Z3861,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5270,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2081 u120 120),Z6380,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 Z2836 63),Z7275,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z620,(R (R Z4443 u32 32) u96 96),Z620,Z620⟩,⟨(R u62 Z1509 62),(R Z5562 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2279,(R Z6886 u74 74),Z2279,Z2279⟩,⟨(R Z3121 u122 122),(R Z7472 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z776,(R (R (R (R Z4829 u32 32) u76 76) u96 96) u107 107),Z776,Z776⟩,⟨Z1764,Z5712,Z1764,Z1764⟩,⟨(R (R Z2450 u107 107) u127 127),Z6976,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3437,Z7698,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3735,Z7850,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1098,Z5005,Z1098,Z1098⟩,⟨Z1971,Z6057,Z1971,Z1971⟩,⟨Z2657,(R Z7169 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3883,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5303 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2147,Z6468,Z2147,Z2147⟩,⟨(R u57 Z2941 57),Z7300,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z653,Z4527,Z653,Z653⟩,⟨Z1659,(R (R Z5606 u32 32) u96 96),Z1659,Z1659⟩,⟨(R Z2319 u61 61),Z6905,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u63 Z3229 63),(R Z7522 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4851 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z5739 u117 117),Z1819,Z1819⟩,⟨Z2482,Z7017,Z2482,Z2482⟩,⟨Z3501,Z7729,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z265,Z3775,Z265,Z265⟩,⟨(R Z1127 u94 94),Z5030,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z6208,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7217 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4072 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R (R Z5437 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2198,Z6576,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7393 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z693,Z4627,Z693,Z693⟩,⟨(R u65 Z1704 65),(R (R Z5627 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2356 62),Z6923,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1858,Z5769,Z1858,Z1858⟩,⟨Z2504,(R Z7036 u52 52),Z2504,Z2504⟩,⟨Z3579,(R Z7759 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7788,(R u1 Z18 1)⟩,⟨(R Z969 u67 67),(R Z4928 u107 107),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1908,Z5818,Z1908,Z1908⟩,⟨(R Z2586 u52 52),(R Z7086 u74 74),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3830,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R (R Z5241 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z6308,Z2052,Z2052⟩,⟨(R u62 Z2790 62),Z7257,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z4425 u32 32) u96 96),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R Z1470 u61 61),(R (R Z5513 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2254,Z6677,Z2254,Z2254⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7451 u28 28) u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4776 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,(R Z5672 u107 107),Z1752,Z1752⟩,⟨(R u63 Z2404 63),Z6955,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3412,Z7661,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R Z7825 u52 52),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),(R (R Z4983 u32 32) u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1949,Z5906,Z1949,Z1949⟩,⟨Z2640,(R Z7141 u74 74),Z2640,Z2640⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3866,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1253 57),(R Z5278 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),Z6408,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7283,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z628,(R (R Z4452 u32 32) u96 96),Z628,Z628⟩,⟨Z1553,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1553,Z1553⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6890 u74 74),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u62 Z3191 62),Z7480,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1787,(R Z5718 u107 107),Z1787,Z1787⟩,⟨Z2454,Z6981,Z2454,Z2454⟩,⟨Z3445,(R Z7703 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3750,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1103,Z5010,Z1103,Z1103⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,⟨Z2661,Z7176,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z369 71),Z3898,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,(R Z5422 u107 107),Z1341,Z1341⟩,⟨Z2161,Z6484,Z2161,Z2161⟩,⟨(R (R u57 Z2948 57) u61 61),Z7335,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z657,Z4567,Z657,Z657⟩,⟨(R u1 Z1674 1),(R (R Z5611 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2332,Z6910,Z2332,Z2332⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7537 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4855 u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1845,(R Z5753 u107 107),Z1845,Z1845⟩,⟨Z2487,Z7021,Z2487,Z2487⟩,⟨Z3509,(R Z7734 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z270,Z3782,Z270,Z270⟩,⟨(R u7 Z1135 7),Z5036,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6232,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2731,Z7235,Z2731,Z2731⟩⟩,⟨⟨Z453,(R (R Z4204 u32 32) u96 96),Z453,Z453⟩,⟨Z1389,Z5454,Z1389,Z1389⟩,⟨Z2209,Z6592,Z2209,Z2209⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7418,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4659 u117 117),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1724,(R (R Z5633 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u62 Z2364 62),Z6927,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3337,(R (R Z7595 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4879 u76 76) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1862 68),(R Z5779 u117 117),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2509 57),(R Z7055 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R (R Z7764 u28 28) u52 52),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7769,(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z4887 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1874,(R (R Z5792 u107 107) u117 117),Z1874,Z1874⟩,⟨(R u121 Z2535 121),(R Z7063 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z291,Z3789,Z291,Z291⟩,⟨(R u7 Z1145 7),(R (R Z5209 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6252,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2743 u61 61),Z7242,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R Z466 u26 26),Z4340,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5479 u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2243,Z6636,Z2243,Z2243⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7434 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4740 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R (R Z5641 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u126 Z2380 126),Z6934,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R Z7603 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R Z7794 u52 52),(R u65 Z28 65)⟩,⟨Z1023,(R Z4933 u117 117),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R Z5833 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2608 u122 122),(R Z7112 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3839,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5258,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2069,Z6332,Z2069,Z2069⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7263 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z559,(R (R Z4432 u32 32) u96 96),Z559,Z559⟩,⟨Z1485,(R (R Z5519 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2259,(R Z6696 u52 52),Z2259,Z2259⟩,⟨Z3107,Z7458,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z749 71),(R Z4803 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,Z5696,Z1757,Z1757⟩,⟨(R u63 Z2417 63),Z6967,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3422,(R Z7688 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,Z7839,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1077,(R (R Z4989 u32 32) u96 96),Z1077,Z1077⟩,⟨Z1957,(R Z6029 u74 74),Z1957,Z1957⟩,⟨Z2647,(R (R Z7156 u52 52) u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z342 7),Z3876,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5288 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2117 121),Z6428,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7289,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z644,Z4471,Z644,Z644⟩,⟨Z1591,(R (R Z5598 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2297,(R Z6895 u74 74),Z2297,Z2297⟩,⟨(R u126 Z3197 126),(R Z7486 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4840 u76 76) u107 107),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1797,Z5726,Z1797,Z1797⟩,⟨Z2463,Z7002,Z2463,Z2463⟩,⟨Z3456,(R Z7716 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3758,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5017 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R Z6128 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2694,Z7193,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4015 u76 76) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1370,Z5429,Z1370,Z1370⟩,⟨(R (R Z2185 u74 74) u122 122),Z6513,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z2958 121),Z7344,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z669,(R Z4591 u107 107),Z669,Z669⟩,⟨(R u65 Z1692 65),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2344,(R Z6915 u52 52),Z2344,Z2344⟩,⟨Z3317,Z7557,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z849 65),(R Z4862 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,(R Z5759 u107 107),Z1850,Z1850⟩,⟨Z2497,Z7026,Z2497,Z2497⟩,⟨Z3524,(R (R Z7739 u28 28) u52 52),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,Z7777,(R u1 Z10 1)⟩,⟨Z943,(R (R Z4894 u76 76) u117 117),Z943,Z943⟩,⟨Z1893,(R (R Z5798 u107 107) u117 117),Z1893,Z1893⟩,⟨(R u121 Z2548 121),(R Z7073 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,Z3806,Z295,Z295⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2038 56),Z6273,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 Z2777 62),(R Z7246 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z515,Z4380,Z515,Z515⟩,⟨Z1450,Z5492,Z1450,Z1450⟩,⟨Z2247,Z6652,Z2247,Z2247⟩,⟨(R u57 Z3034 57),Z7440,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4744 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,Z5653,Z1741,Z1741⟩,⟨(R u126 Z2388 126),Z6938,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,(R Z7625 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z7809,(R u65 Z32 65)⟩,⟨Z1046,Z4968,Z1046,Z1046⟩,⟨Z1928,Z5845,Z1928,Z1928⟩,⟨Z2613,(R Z7124 u74 74),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3858,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5264 u117 117),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2078,Z6356,Z2078,Z2078⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7269,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z599,(R (R Z4437 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1496 u94 94),(R Z5557 u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2264,(R Z6712 u52 52),Z2264,Z2264⟩,⟨(R Z3118 u122 122),Z7465,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z765,(R (R (R Z4826 u32 32) u76 76) u96 96),Z765,Z765⟩,⟨Z1761,Z5709,Z1761,Z1761⟩,⟨Z2431,Z6973,Z2431,Z2431⟩,⟨Z3428,(R (R Z7695 u28 28) u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3729,(R Z7846 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5002,Z1082,Z1082⟩,⟨Z1963,Z6048,Z1963,Z1963⟩,⟨Z2652,(R (R Z7165 u52 52) u74 74),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z362 71),Z3880,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z5296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u107 107),Z6452,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2935 57),(R Z7297 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z650,Z4491,Z650,Z650⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5602 u32 32) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2313,(R (R Z6899 u52 52) u74 74),Z2313,Z2313⟩,⟨(R u126 Z3207 126),Z7508,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z811,(R Z4847 u76 76),Z811,Z811⟩,⟨(R (R Z1816 u67 67) u107 107),Z5733,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R Z2478 u64 64),(R Z7007 u52 52),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3472,(R Z7725 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3762,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5023 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z6188,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7200 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4023 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R (R (R Z5434 u32 32) u96 96) u107 107),Z1375,Z1375⟩,⟨Z2191,Z6532,Z2191,Z2191⟩,⟨(R u121 Z2962 121),Z7380,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z680,(R (R Z4608 u107 107) u117 117),Z680,Z680⟩,⟨(R u65 Z1700 65),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2348,Z6920,Z2348,Z2348⟩,⟨Z3321,(R Z7588 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4869 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1854 68),(R Z5764 u117 117),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2501,(R Z7032 u52 52),Z2501,Z2501⟩,⟨Z3531,(R Z7751 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7782,(R u1 Z15 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z4925,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1898,(R Z5809 u107 107),Z1898,Z1898⟩,⟨(R Z2582 u52 52),(R Z7078 u74 74),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3827,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2046 56),Z6292,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7253 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4408 u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1461,(R (R Z5510 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2251,Z6664,Z2251,Z2251⟩,⟨Z3071,(R Z7446 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,Z5665,Z1749,Z1749⟩,⟨(R u126 Z2394 126),(R Z6944 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z7639,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z7818,(R u1 Z40 1)⟩,⟨Z1054,(R (R Z4980 u32 32) u96 96),Z1054,Z1054⟩,⟨Z1943,Z5878,Z1943,Z1943⟩,⟨(R Z2634 u52 52),(R Z7137 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5271,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2082 u120 120),Z6384,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 Z2839 63),(R Z7276 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z621,(R (R Z4445 u32 32) u96 96),Z621,Z621⟩,⟨(R u62 Z1510 62),(R Z5577 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2280,(R Z6887 u74 74),Z2280,Z2280⟩,⟨(R Z3123 u122 122),Z7474,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4830 u32 32) u76 76) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1765,(R Z5713 u117 117),Z1765,Z1765⟩,⟨(R Z2451 u127 127),Z6977,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3439,Z7699,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3737,(R Z7851 u52 52),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1099,Z5006,Z1099,Z1099⟩,⟨Z1972,Z6060,Z1972,Z1972⟩,⟨Z2658,(R (R Z7170 u52 52) u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3884,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5308 u117 117),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2151,Z6472,Z2151,Z2151⟩,⟨(R u57 Z2945 57),Z7302,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z654,Z4548,Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2320 u61 61),Z6906,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 Z3230 63),(R (R Z7529 u28 28) u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4852 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,Z5741,Z1820,Z1820⟩,⟨Z2484,Z7018,Z2484,Z2484⟩,⟨Z3503,(R Z7730 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z267,Z3776,Z267,Z267⟩,⟨(R Z1128 u94 94),Z5031,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z6212,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2722,Z7218,Z2722,Z2722⟩⟩,⟨⟨(R u65 Z431 65),Z4197,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R (R Z5438 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2200,Z6580,Z2200,Z2200⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7394,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4635 u117 117),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1712,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1712,Z1712⟩,⟨(R u62 Z2358 62),Z6924,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,(R Z7592 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4874 u76 76) u107 107),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u68 Z1859 68),(R Z5770 u117 117),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2505,(R Z7044 u74 74),Z2505,Z2505⟩,⟨Z3589,(R Z7760 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7789 u52 52),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),Z4929,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,(R Z5819 u117 117),Z1919,Z1919⟩,⟨Z2590,(R Z7091 u74 74),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z308 7),Z3831,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R Z5242 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,Z6316,Z2057,Z2057⟩,⟨(R u62 Z2792 62),Z7258,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4427 u32 32) u96 96),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1471 u61 61),(R (R Z5514 u32 32) u96 96),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2255,Z6680,Z2255,Z2255⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7452 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4777 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z5673 u107 107),Z1753,Z1753⟩,⟨(R u63 Z2407 63),(R Z6961 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3413,(R Z7671 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R Z7828 u52 52),(R u1 Z44 1)⟩,⟨(R Z1073 u117 117),(R (R Z4984 u32 32) u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1950,Z5910,Z1950,Z1950⟩,⟨Z2643,(R (R Z7143 u52 52) u74 74),Z2643,Z2643⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R u57 Z1254 57),(R (R Z5281 u107 107) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2095 57),(R Z6409 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7284,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z629,(R (R (R Z4455 u32 32) u96 96) u117 117),Z629,Z629⟩,⟨(R u63 Z1566 63),(R (R Z5590 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6891 u28 28) u74 74),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 Z3192 62),(R Z7481 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z788,(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),Z788,Z788⟩,⟨Z1788,(R Z5719 u107 107),Z1788,Z1788⟩,⟨Z2455,Z6983,Z2455,Z2455⟩,⟨Z3446,Z7704,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3752,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1105,(R Z5012 u107 107),Z1105,Z1105⟩,⟨Z1976,Z6100,Z1976,Z1976⟩,⟨Z2662,Z7179,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z370 71),(R Z3991 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,Z5423,Z1358,Z1358⟩,⟨Z2162,Z6492,Z2162,Z2162⟩,⟨(R u121 Z2954 121),Z7336,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z663,Z4569,Z663,Z663⟩,⟨(R u1 Z1675 1),(R (R Z5612 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2334,Z6911,Z2334,Z2334⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7538,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4857 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,(R Z5754 u107 107),Z1846,Z1846⟩,⟨Z2488,Z7022,Z2488,Z2488⟩,⟨Z3510,(R Z7735 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z271,Z3783,Z271,Z271⟩,⟨(R u7 Z1137 7),Z5037,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6236,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2735,(R Z7238 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z455,Z4316,Z455,Z455⟩,⟨Z1391,Z5457,Z1391,Z1391⟩,⟨Z2210,(R Z6596 u52 52),Z2210,Z2210⟩,⟨(R u57 Z3020 57),Z7420,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4680 u117 117),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1726,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1726,Z1726⟩,⟨(R u62 Z2365 62),Z6928,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3339,(R Z7596 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u90 Z907 90),(R Z4881 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u68 Z1863 68),(R Z5784 u117 117),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2512 57),(R (R Z7058 u28 28) u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3603,(R Z7765 u28 28),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7771,(R u1 Z6 1)⟩,⟨Z917,(R Z4889 u76 76),Z917,Z917⟩,⟨Z1879,(R Z5794 u107 107),Z1879,Z1879⟩,⟨(R u121 Z2541 121),(R Z7064 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,Z3801,Z292,Z292⟩,⟨(R u7 Z1146 7),Z5220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z6260,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2744 u61 61),Z7243,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z493,(R Z4356 u117 117),Z493,Z493⟩,⟨Z1447,Z5483,Z1447,Z1447⟩,⟨Z2244,Z6641,Z2244,Z2244⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7436,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4741 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1738,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1738,Z1738⟩,⟨(R u126 Z2382 126),Z6935,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3376,Z7604,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,(R Z7796 u52 52),(R u65 Z29 65)⟩,⟨Z1027,(R (R Z4953 u32 32) u96 96),Z1027,Z1027⟩,⟨Z1924,Z5838,Z1924,Z1924⟩,⟨(R Z2610 u122 122),(R Z7119 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3840,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5260,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2071,Z6337,Z2071,Z2071⟩,⟨Z2825,Z7264,Z2825,Z2825⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R (R Z4433 u32 32) u96 96) u107 107),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1487,Z5534,Z1487,Z1487⟩,⟨Z2260,(R Z6701 u52 52),Z2260,Z2260⟩,⟨Z3115,(R Z7459 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z751 71),(R Z4807 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z5698 u117 117),Z1758,Z1758⟩,⟨(R u63 Z2418 63),Z6968,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3424,(R Z7692 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,Z7843,(R u65 Z67 65)⟩,⟨Z1078,Z4992,Z1078,Z1078⟩,⟨Z1959,(R Z6032 u74 74),Z1959,Z1959⟩,⟨Z2648,(R Z7158 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z343 7),Z3877,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z5290,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6432,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7290 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z646,Z4473,Z646,Z646⟩,⟨(R Z1600 u96 96),(R (R (R Z5599 u32 32) u96 96) u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2304,(R Z6896 u74 74),Z2304,Z2304⟩,⟨(R u126 Z3198 126),(R Z7488 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z808 u96 96),(R Z4841 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5728 u117 117),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2472,Z7003,Z2472,Z2472⟩,⟨Z3469,Z7722,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3759,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z6168 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2695,Z7195,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4016 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R (R Z5431 u32 32) u96 96),Z1372,Z1372⟩,⟨(R (R Z2186 u74 74) u122 122),Z6516,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2959 121),(R Z7353 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z670,(R Z4595 u107 107),Z670,Z670⟩,⟨(R u65 Z1694 65),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2345,Z6916,Z2345,Z2345⟩,⟨Z3318,(R Z7559 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4864 u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z5761,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2498,Z7027,Z2498,Z2498⟩,⟨Z3525,(R Z7740 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z7778,(R u1 Z12 1)⟩,⟨Z958,(R (R Z4899 u76 76) u117 117),Z958,Z958⟩,⟨Z1894,(R Z5800 u107 107),Z1894,Z1894⟩,⟨(R Z2556 u117 117),(R Z7074 u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z296,Z3808,Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z5231 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z6276,Z2041,Z2041⟩,⟨(R u62 Z2780 62),(R Z7248 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z517,Z4392,Z517,Z517⟩,⟨Z1455,Z5497,Z1455,Z1455⟩,⟨Z2248,Z6653,Z2248,Z2248⟩,⟨(R u121 Z3046 121),Z7441,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4745 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z5654 u107 107),Z1743,Z1743⟩,⟨(R u126 Z2390 126),Z6939,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,(R Z7630 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R Z7810 u52 52),(R u65 Z33 65)⟩,⟨Z1047,Z4971,Z1047,Z1047⟩,⟨Z1931,(R Z5848 u117 117),Z1931,Z1931⟩,⟨Z2629,(R (R Z7126 u52 52) u74 74),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z324 71),Z3859,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5268 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),Z6360,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7273,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z609,(R (R Z4439 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1497 u94 94),Z5559,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2267,(R Z6884 u74 74),Z2267,Z2267⟩,⟨(R Z3119 u122 122),(R Z7466 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z771,(R (R (R Z4827 u32 32) u76 76) u96 96),Z771,Z771⟩,⟨Z1762,Z5710,Z1762,Z1762⟩,⟨(R (R Z2448 u107 107) u127 127),Z6974,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3430,(R Z7696 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3732,(R Z7848 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1087,(R Z5003 u107 107),Z1087,Z1087⟩,⟨Z1966,Z6052,Z1966,Z1966⟩,⟨Z2655,(R Z7167 u74 74),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z363 71),Z3881,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5299 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z6460,Z2138,Z2138⟩,⟨(R u57 Z2939 57),Z7298,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z651,(R Z4519 u107 107),Z651,Z651⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5603 u32 32) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2316 u61 61),(R Z6900 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7513,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4849 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5734 u117 117),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R Z2480 u64 64),Z7010,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3491,Z7727,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3763,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5025 u107 107) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z6192,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7206,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4036 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R (R Z5435 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2194,(R Z6536 u28 28),Z2194,Z2194⟩,⟨(R u121 Z2963 121),Z7383,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z682,Z4623,Z682,Z682⟩,⟨(R u65 Z1701 65),(R (R Z5625 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2351 62),Z6921,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3322,(R Z7589 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z859,(R (R Z4870 u76 76) u107 107),Z859,Z859⟩,⟨Z1856,Z5766,Z1856,Z1856⟩,⟨Z2502,Z7033,Z2502,Z2502⟩,⟨Z3534,(R (R Z7752 u28 28) u52 52),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7783,(R u1 Z16 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z4926,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1899,(R (R Z5812 u107 107) u117 117),Z1899,Z1899⟩,⟨(R Z2584 u52 52),(R Z7079 u74 74),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3828,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5239 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2047 56),Z6300,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7254 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4413,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1464,(R (R Z5511 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2252,Z6672,Z2252,Z2252⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7448 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4773 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,(R Z5668 u117 117),Z1750,Z1750⟩,⟨Z2401,Z6950,Z2401,Z2401⟩,⟨Z3390,(R (R Z7650 u28 28) u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z7822,(R u1 Z41 1)⟩,⟨Z1060,(R (R Z4981 u32 32) u96 96),Z1060,Z1060⟩,⟨Z1945,Z5890,Z1945,Z1945⟩,⟨(R Z2635 u52 52),(R Z7138 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3863,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5273 u117 117),Z1235,Z1235⟩,⟨Z2083,Z6400,Z2083,Z2083⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7278,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z623,(R (R Z4447 u32 32) u96 96),Z623,Z623⟩,⟨(R u62 Z1520 62),(R (R Z5587 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2282,(R Z6888 u74 74),Z2282,Z2282⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7477 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z780,(R (R (R Z4831 u32 32) u76 76) u96 96),Z780,Z780⟩,⟨Z1773,Z5715,Z1773,Z1773⟩,⟨(R (R Z2452 u107 107) u127 127),Z6978,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3441,Z7701,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3738,(R Z7852 u52 52),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1100,Z5007,Z1100,Z1100⟩,⟨Z1973,Z6068,Z1973,Z1973⟩,⟨Z2659,(R (R Z7172 u52 52) u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3885,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5418 u32 32) u96 96),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2157,Z6476,Z2157,Z2157⟩,⟨(R u57 Z2946 57),Z7303,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z655,Z4557,Z655,Z655⟩,⟨(R u1 Z1666 1),(R (R Z5609 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2321 u61 61),Z6908,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u63 Z3231 63),Z7531,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4853 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1823,(R Z5743 u117 117),Z1823,Z1823⟩,⟨Z2485,Z7019,Z2485,Z2485⟩,⟨Z3505,Z7731,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z268,Z3778,Z268,Z268⟩,⟨Z1129,(R Z5032 u117 117),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z6213,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2723,Z7223,Z2723,Z2723⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4201 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1386,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1386,Z1386⟩,⟨Z2206,Z6581,Z2206,Z2206⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7407,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4636 u117 117),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1720,(R (R Z5630 u32 32) u96 96),Z1720,Z1720⟩,⟨(R u62 Z2360 62),Z6925,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,(R Z7593 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u90 Z895 90),(R Z4876 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1860 68),Z5772,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2506,(R Z7048 u74 74),Z2506,Z2506⟩,⟨Z3591,(R (R Z7761 u28 28) u52 52),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7791,(R u65 Z21 65)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),Z4930,(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1920 u117 117),Z5821,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2596,(R (R Z7097 u28 28) u74 74),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z309 7),Z3833,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z6324,Z2058,Z2058⟩,⟨(R u126 Z2815 126),Z7260,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z547,(R (R Z4428 u32 32) u96 96),Z547,Z547⟩,⟨(R Z1472 u61 61),(R (R Z5515 u32 32) u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2256,Z6685,Z2256,Z2256⟩,⟨Z3102,Z7453,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z745 71),(R Z4778 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R Z5674 u107 107),Z1754,Z1754⟩,⟨(R u63 Z2409 63),Z6962,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3415,Z7674,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7829,(R u1 Z45 1)⟩,⟨(R Z1074 u117 117),(R (R Z4985 u32 32) u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,Z5918,Z1951,Z1951⟩,⟨Z2644,(R Z7144 u74 74),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z336 7),Z3873,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5283 u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2097 57),(R Z6412 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7285 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z631,(R (R (R Z4456 u32 32) u96 96) u117 117),Z631,Z631⟩,⟨(R u63 Z1569 63),(R (R Z5592 u32 32) u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6892 u74 74),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u62 Z3193 62),Z7483,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z799,(R (R (R Z4836 u32 32) u76 76) u96 96),Z799,Z799⟩,⟨Z1790,(R (R Z5721 u107 107) u117 117),Z1790,Z1790⟩,⟨Z2456,Z6986,Z2456,Z2456⟩,⟨Z3447,Z7713,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z194,Z3753,Z194,Z194⟩,⟨Z1106,Z5013,Z1106,Z1106⟩,⟨Z1977,(R Z6108 u74 74),Z1977,Z1977⟩,⟨Z2663,Z7183,Z2663,Z2663⟩⟩,⟨⟨Z387,(R Z4004 u76 76),Z387,Z387⟩,⟨(R Z1363 u28 28),Z5424,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2163,Z6500,Z2163,Z2163⟩,⟨(R u121 Z2955 121),Z7337,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z664,(R Z4573 u117 117),Z664,Z664⟩,⟨(R u1 Z1677 1),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2336,Z6912,Z2336,Z2336⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7542,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4859 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,(R Z5755 u107 107),Z1847,Z1847⟩,⟨Z2489,Z7023,Z2489,Z2489⟩,⟨Z3512,(R Z7736 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z287,Z3784,Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z5038 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6240,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2738,Z7239,Z2738,Z2738⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4319 u32 32) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1392,Z5466,Z1392,Z1392⟩,⟨Z2212,Z6600,Z2212,Z2212⟩,⟨(R u57 Z3021 57),(R Z7421 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z705,(R Z4734 u76 76),Z705,Z705⟩,⟨Z1729,(R (R Z5636 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u62 Z2367 62),Z6929,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3341,Z7597,Z3341,Z3341⟩⟩,⟨⟨(R u90 Z908 90),(R Z4883 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u68 Z1864 68),(R Z5789 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2515 57),(R Z7059 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,(R (R Z7766 u28 28) u52 52),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7772,(R u1 Z7 1)⟩,⟨(R u20 Z921 20),(R (R Z4890 u76 76) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1885,(R Z5796 u107 107),Z1885,Z1885⟩,⟨(R u121 Z2542 121),(R Z7069 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z3803,Z293,Z293⟩,⟨(R u7 Z1148 7),(R (R Z5222 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,Z6268,Z2024,Z2024⟩,⟨Z2772,Z7244,Z2772,Z2772⟩⟩,⟨⟨Z503,(R (R Z4371 u32 32) u96 96),Z503,Z503⟩,⟨Z1448,Z5488,Z1448,Z1448⟩,⟨Z2245,Z6644,Z2245,Z2245⟩,⟨(R u57 Z3032 57),Z7437,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4742 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,(R (R Z5645 u32 32) u96 96),Z1739,Z1739⟩,⟨(R u126 Z2384 126),(R Z6936 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,Z7623,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,Z7798,(R u65 Z30 65)⟩,⟨Z1032,Z4959,Z1032,Z1032⟩,⟨Z1925,(R Z5839 u117 117),Z1925,Z1925⟩,⟨(R Z2611 u122 122),(R Z7121 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3841,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5261,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2074,Z6340,Z2074,Z2074⟩,⟨(R u56 Z2826 56),Z7266,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R (R Z4435 u32 32) u96 96) u107 107),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1490,Z5543,Z1490,Z1490⟩,⟨Z2261,Z6705,Z2261,Z2261⟩,⟨Z3116,Z7463,Z3116,Z3116⟩⟩,⟨⟨Z758,(R (R (R Z4813 u32 32) u76 76) u96 96),Z758,Z758⟩,⟨Z1759,(R Z5703 u117 117),Z1759,Z1759⟩,⟨Z2423,(R Z6969 u52 52),Z2423,Z2423⟩,⟨Z3425,(R Z7693 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R Z7844 u52 52),(R u65 Z68 65)⟩,⟨Z1079,(R Z4993 u107 107),Z1079,Z1079⟩,⟨Z1960,Z6040,Z1960,Z1960⟩,⟨Z2649,(R Z7163 u74 74),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z344 7),Z3878,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5293,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6440,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7292 u52 52),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z647,Z4475,Z647,Z647⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5600 u32 32) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2306,(R Z6897 u74 74),Z2306,Z2306⟩,⟨(R u126 Z3201 126),(R Z7491 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4842 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1814 u67 67),Z5730,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2475 u64 64),Z7004,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3470,Z7723,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3760,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R Z5021 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6172,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2700,Z7197,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z401 1),(R Z4017 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1373,(R (R Z5432 u32 32) u96 96),Z1373,Z1373⟩,⟨(R (R Z2187 u74 74) u122 122),Z6520,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z2960 121),(R Z7368 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z674,(R Z4599 u107 107),Z674,Z674⟩,⟨(R u65 Z1695 65),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2346,Z6918,Z2346,Z2346⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z853 65),(R Z4866 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1852,Z5762,Z1852,Z1852⟩,⟨Z2499,Z7028,Z2499,Z2499⟩,⟨Z3527,(R (R Z7746 u28 28) u52 52),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,Z7779,(R u1 Z13 1)⟩,⟨Z961,Z4923,Z961,Z961⟩,⟨Z1895,(R (R Z5803 u107 107) u117 117),Z1895,Z1895⟩,⟨Z2560,(R Z7075 u74 74),Z2560,Z2560⟩⟩,⟨⟨Z297,Z3823,Z297,Z297⟩,⟨(R u71 Z1163 71),(R (R Z5236 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2042 56),Z6284,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2781 62),(R Z7250 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z518,Z4393,Z518,Z518⟩,⟨Z1458,(R Z5499 u117 117),Z1458,Z1458⟩,⟨Z2249,Z6656,Z2249,Z2249⟩,⟨(R u121 Z3048 121),(R Z7442 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4747 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z5656,Z1744,Z1744⟩,⟨(R u126 Z2391 126),Z6941,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z7633 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3690,Z7812,(R (R u65 Z34 65) u67 67)⟩,⟨Z1049,(R Z4975 u117 117),Z1049,Z1049⟩,⟨Z1936,(R Z5858 u117 117),Z1936,Z1936⟩,⟨Z2632,(R (R Z7128 u28 28) u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),Z3860,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5269,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2080 u120 120),Z6368,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7274,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z615,(R (R Z4440 u32 32) u96 96),Z615,Z615⟩,⟨(R Z1498 u94 94),Z5561,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2268,(R Z6885 u74 74),Z2268,Z2268⟩,⟨(R Z3120 u122 122),Z7469,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z773,(R (R (R Z4828 u32 32) u76 76) u96 96),Z773,Z773⟩,⟨Z1763,Z5711,Z1763,Z1763⟩,⟨(R Z2449 u107 107),Z6975,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3434,Z7697,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R Z7849 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5004,Z1088,Z1088⟩,⟨Z1969,Z6056,Z1969,Z1969⟩,⟨Z2656,(R (R Z7168 u52 52) u74 74),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z364 71),Z3882,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1316 90),Z5301,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2145,Z6464,Z2145,Z2145⟩,⟨(R u57 Z2940 57),Z7299,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z652,Z4524,Z652,Z652⟩,⟨(R Z1605 u127 127),(R (R (R Z5604 u32 32) u96 96) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2318 u61 61),Z6904,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u63 Z3228 63),Z7518,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4850 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2481,Z7016,Z2481,Z2481⟩,⟨Z3500,(R Z7728 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R Z1126 u94 94),Z5029,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z6200,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7216,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4071 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R (R Z5436 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2196,(R Z6549 u28 28),Z2196,Z2196⟩,⟨(R (R u121 Z2964 121) u122 122),Z7389,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z687,Z4625,Z687,Z687⟩,⟨(R u65 Z1703 65),(R (R Z5626 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2354 62),(R Z6922 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3323,(R Z7590 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z864,(R (R Z4871 u76 76) u107 107),Z864,Z864⟩,⟨(R u68 Z1857 68),Z5768,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2503,Z7035,Z2503,Z2503⟩,⟨Z3575,(R (R Z7757 u28 28) u52 52),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,Z7787,(R u1 Z17 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z4927,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1902,Z5817,Z1902,Z1902⟩,⟨Z2585,(R (R Z7080 u52 52) u74 74),Z2585,Z2585⟩⟩,⟨⟨(R u7 Z305 7),Z3829,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z5240 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2050 56),Z6304,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 Z2789 62),(R (R Z7255 u28 28) u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z4423 u32 32) u96 96),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R Z1469 u61 61),(R (R (R Z5512 u32 32) u96 96) u107 107),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2253,Z6676,Z2253,Z2253⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7450 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4775 u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1751,Z5670,Z1751,Z1751⟩,⟨Z2402,Z6953,Z2402,Z2402⟩,⟨Z3405,Z7656,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7823,(R u1 Z42 1)⟩,⟨Z1070,(R (R (R Z4982 u32 32) u96 96) u107 107),Z1070,Z1070⟩,⟨Z1948,Z5898,Z1948,Z1948⟩,⟨(R Z2638 u52 52),(R Z7140 u74 74),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3864,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5277 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6404,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7281 u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z625,(R (R Z4451 u32 32) u96 96),Z625,Z625⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5588 u32 32) u96 96),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2285,(R Z6889 u74 74),Z2285,Z2285⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7479,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z782 u32 32),(R (R (R Z4832 u32 32) u76 76) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1779,(R Z5717 u107 107),Z1779,Z1779⟩,⟨(R (R Z2453 u107 107) u127 127),Z6979,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3443,Z7702,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3739,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1102,(R Z5008 u117 117),Z1102,Z1102⟩,⟨Z1974,Z6080,Z1974,Z1974⟩,⟨Z2660,Z7173,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z368 71),Z3886,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5420,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2159,Z6480,Z2159,Z2159⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z656,Z4565,Z656,Z656⟩,⟨(R u1 Z1672 1),(R (R Z5610 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2325,Z6909,Z2325,Z2325⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7535,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4854 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1829,(R Z5748 u117 117),Z1829,Z1829⟩,⟨Z2486,(R Z7020 u52 52),Z2486,Z2486⟩,⟨Z3508,(R Z7732 u52 52),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z269,Z3780,Z269,Z269⟩,⟨(R u7 Z1132 7),Z5034,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z6224,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2729,(R Z7225 u52 52),Z2729,Z2729⟩⟩,⟨⟨Z444,(R (R Z4203 u32 32) u96 96),Z444,Z444⟩,⟨Z1388,(R (R Z5441 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2207,Z6584,Z2207,Z2207⟩,⟨Z3018,(R Z7413 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z702 u94 94),Z4644,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1723,(R (R Z5632 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u62 Z2362 62),Z6926,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3335,(R Z7594 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z897,(R Z4877 u76 76),Z897,Z897⟩,⟨Z1861,(R Z5775 u117 117),Z1861,Z1861⟩,⟨Z2507,(R Z7050 u74 74),Z2507,Z2507⟩,⟨Z3594,(R Z7763 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R Z7792 u52 52),(R u65 Z22 65)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),Z4931,(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R Z5828 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2602,(R Z7098 u74 74),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z312 7),Z3835,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1177,(R (R Z5245 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2061,Z6328,Z2061,Z2061⟩,⟨(R u126 Z2816 126),Z7261,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z550,(R (R Z4429 u32 32) u96 96),Z550,Z550⟩,⟨(R Z1473 u61 61),(R (R Z5516 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2257,Z6688,Z2257,Z2257⟩,⟨Z3104,Z7456,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z746 71),(R Z4782 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R (R Z5676 u107 107) u117 117),Z1755,Z1755⟩,⟨(R u63 Z2411 63),Z6963,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3417,(R Z7680 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3716,(R Z7832 u52 52),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1075 u117 117),(R (R Z4986 u32 32) u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1954,Z5930,Z1954,Z1954⟩,⟨Z2645,(R Z7153 u74 74),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z337 7),Z3874,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5285,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2099 57),Z6416,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u56 Z2881 56),Z7287,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z632,(R (R Z4463 u32 32) u96 96),Z632,Z632⟩,⟨(R Z1574 u32 32),(R (R (R Z5594 u32 32) u96 96) u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6893 u74 74),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7484 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4838 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1791,(R Z5723 u107 107),Z1791,Z1791⟩,⟨Z2459,Z6988,Z2459,Z2459⟩,⟨Z3449,Z7714,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5015,Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z6112 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2664,Z7185,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z389 1),(R Z4007 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),Z5426,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2164,Z6504,Z2164,Z2164⟩,⟨(R u121 Z2956 121),Z7339,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z665,(R Z4575 u117 117),Z665,Z665⟩,⟨(R u1 Z1678 1),(R (R Z5615 u32 32) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2339,Z6913,Z2339,Z2339⟩,⟨(R u126 Z3302 126),Z7548,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4860 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R Z5756 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2490,Z7024,Z2490,Z2490⟩,⟨Z3519,(R Z7737 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z288,Z3786,Z288,Z288⟩,⟨(R u7 Z1141 7),(R Z5043 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6244,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2740 u61 61),Z7240,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z462,(R (R Z4320 u32 32) u96 96),Z462,Z462⟩,⟨Z1393,(R Z5473 u107 107),Z1393,Z1393⟩,⟨Z2215,Z6632,Z2215,Z2215⟩,⟨(R u57 Z3022 57),Z7428,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,(R (R Z5638 u32 32) u96 96),Z1732,Z1732⟩,⟨(R u62 Z2368 62),Z6931,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z7601,Z3372,Z3372⟩⟩,⟨⟨Z909,(R Z4884 u76 76),Z909,Z909⟩,⟨Z1865,(R Z5790 u107 107),Z1865,Z1865⟩,⟨(R u57 Z2516 57),(R Z7060 u74 74),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,(R Z7767 u28 28),Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32224 ok32224)
