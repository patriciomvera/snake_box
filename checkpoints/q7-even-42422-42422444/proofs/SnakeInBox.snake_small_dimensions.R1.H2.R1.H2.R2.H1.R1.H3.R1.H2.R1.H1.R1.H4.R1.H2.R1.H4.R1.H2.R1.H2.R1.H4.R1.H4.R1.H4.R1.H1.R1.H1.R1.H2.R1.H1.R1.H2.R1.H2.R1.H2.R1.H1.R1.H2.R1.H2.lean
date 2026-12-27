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
private def s18786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138000118136864) (lf 57349) (lf 57349)) (node (lf 15638143173) (lf 8191327250706466537534) (lf 15638143173) (lf 15638143173)) (lf 7986798679) (lf 16643981336)) (node (node (lf 119857237680274) (lf 111058056986636) (lf 119857237680274) (lf 119857237680274)) (lf 14295916741) (lf 3227927) (lf 8412670146501176623132)) (node (node (lf 102266125508770) (lf 91264834125856) (lf 102266125508770) (lf 102266125508770)) (lf 6510338135) (lf 3375457) (lf 12214681654)) (node (node (lf 34638710399019) (lf 118759604551728) (lf 34638710399019) (lf 34638710399019)) (lf 16712016103) (lf 12214255627) (lf 1026932871938097228))) (node (node (node (lf 581639) (lf 122053643190352) (lf 581639) (lf 581639)) (node (lf 44535388921925) (lf 118754638495824) (lf 44535388921925) (lf 44535388921925)) (lf 141303956185305) (lf 125351037157400)) (node (node (lf 6375596055) (lf 747680008897871894) (lf 6375596055) (lf 6375596055)) (lf 53332287332377) (lf 3457325) (lf 1026906484061798428)) (node (node (lf 129753983303844) (lf 972881979022753824) (lf 129753983303844) (lf 129753983303844)) (lf 53332690018385) (lf 3391851) (lf 12483117114)) (node (node (lf 1423171021246398492) (lf 127556905418800) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 7315693645) (lf 1026937269984591883) (lf 1026937269984608340))) (node (node (node (lf 1728659) (lf 855768595756695564) (lf 1728659) (lf 1728659)) (lf 5436465223) (lf 2056429) (lf 7527046286976412385308)) (node (node (lf 15235080355) (lf 855766397941694486) (lf 15235080355) (lf 15235080355)) (lf 122610379350171) (lf 3227973) (lf 7822338316140471222316)) (node (node (lf 12550856883) (lf 127555698196516) (lf 12550856883) (lf 12550856883)) (lf 7181492323) (lf 3375481) (lf 126458065109076)) (node (node (lf 15235326147) (lf 891820490707484740) (lf 15235326147) (lf 15235326147)) (lf 7449747505) (lf 954848888546885656) (lf 1026940568519524438))) (node (node (node (lf 12215050386) (lf 12348424204) (lf 12215050386) (lf 12215050386)) (lf 5839151123) (lf 3449251) (lf 119857237147676)) (node (node (lf 127005875298467) (lf 1044957169407737878) (lf 127005875298467) (lf 127005875298467)) (lf 6241820749) (lf 3375445) (lf 981879283881033772)) (node (node (lf 135802505339063) (lf 7231979452087373643814) (lf 135802505339063) (lf 135802505339063)) (lf 1044961022799544484) (lf 3359103) (lf 15033253984)) (node (node (lf 125907840311491) (lf 15570763856) (lf 125907840311491) (lf 125907840311491)) (lf 2056371) (lf 1116987273641295896) (lf 1026943867457142880)))) (node (node (node (node (lf 286739) (lf 1130514568553513002) (lf 286739) (lf 286739)) (node (lf 127557845958852) (lf 972885279034245188) (lf 127557845958852) (lf 127557845958852)) (lf 16712130743) (lf 1008918473160097816)) (node (node (lf 1286173) (lf 1044919786011836438) (lf 1286173) (lf 1286173)) (lf 52232775720983) (lf 3490073) (lf 981870486714236956)) (node (node (lf 33538393350187) (lf 108856349163552) (lf 33538393350187) (lf 33538393350187)) (lf 6376087583) (lf 3514795) (lf 8486421108292781178934)) (node (node (lf 34638576050203) (lf 909831583300042800) (lf 34638576050203) (lf 34638576050203)) (lf 13355938164705535475786) (lf 704519) (lf 8486484170782192386124))) (node (node (node (lf 614411) (lf 127558247948382) (lf 614411) (lf 614411)) (node (lf 42336231399437) (lf 127558247891038) (lf 42336231399437) (lf 42336231399437)) (lf 1153058410315186392) (lf 1008926169741606936)) (node (node (lf 53328528777241) (lf 891795194289455126) (lf 53328528777241) (lf 53328528777241)) (lf 136904298930389) (lf 3522871) (lf 102266124582956)) (node (node (lf 3288719403) (lf 108857020432416) (lf 3288719403) (lf 3288719403)) (lf 12986944728738600517712) (lf 3285391) (lf 116561923440716)) (node (node (lf 11732412989545260630046) (lf 999917870841004080) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15906676909) (lf 119852807929863) (lf 8265123246295321624660))) (node (node (node (lf 1745043) (lf 3221487628) (lf 1745043) (lf 1745043)) (lf 6375989323) (lf 1941725) (lf 8264916049926136627228)) (node (node (lf 1351717) (lf 7453367393773962166294) (lf 1351717) (lf 1351717)) (lf 9224371956933029675162) (lf 3260743) (lf 918828889097732140)) (node (node (lf 12550824083) (lf 7969849213937586257956) (lf 12550824083) (lf 12550824083)) (lf 15504007363) (lf 3473785) (lf 15033172054)) (node (node (lf 14161633475) (lf 127556503666756) (lf 14161633475) (lf 14161633475)) (lf 202317387923504) (lf 1026906483658555416) (lf 123152416637014))) (node (node (node (lf 12215050386) (lf 111063023042572) (lf 12215050386) (lf 12215050386)) (lf 14698569923) (lf 3383707) (lf 10469851164)) (node (node (lf 15436529831) (lf 855768595756875802) (lf 15436529831) (lf 15436529831)) (lf 14832853205) (lf 3490133) (lf 9150593961442522431532)) (node (node (lf 105015642742935) (lf 1044939578295173158) (lf 105015642742935) (lf 105015642742935)) (lf 61029808136231) (lf 3473791) (lf 136354743648356)) (node (node (lf 15369674949) (lf 118759604731992) (lf 15369674949) (lf 15369674949)) (lf 1126035161941164210) (lf 1008908577555300376) (lf 1117018059967381604)))) (node (node (node (node (lf 1597587) (lf 7852638256) (lf 1597587) (lf 1597587)) (node (lf 99739700883462732043010058) (lf 972886377069412422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 206716307161204) (lf 116554004594712)) (node (node (lf 14765236378) (lf 999881586956828694) (lf 14765236378) (lf 14765236378)) (lf 1777753) (lf 3178785) (lf 8265123215508996046876)) (node (node (lf 33538393350181) (lf 104465953177632) (lf 33538393350181) (lf 33538393350181)) (lf 15034212570) (lf 3457381) (lf 1116992771199778870)) (node (node (lf 11584834533905444192282) (lf 127556100014128) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1941613) (lf 15033171979) (lf 8486511192379956658252))) (node (node (node (lf 9887797121271134789642) (lf 101165136265228) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 100344827939109294114947084) (lf 1153058409375531192) (lf 1026943867054456856)) (node (node (lf 2886000675) (lf 127553415544854) (lf 2886000675) (lf 2886000675)) (lf 52233044189259) (lf 3309885) (lf 116559775957036)) (node (node (lf 401455) (lf 999917870841004064) (lf 401455) (lf 401455)) (lf 1153045214564942040) (lf 3457393) (lf 125358016593996)) (node (node (lf 1597507) (lf 15570157616) (lf 1597507) (lf 1597507)) (lf 909419) (lf 1008926169741606923) (lf 9150566961834990714964))) (node (node (node (lf 30238247673875) (lf 90165322481676) (lf 30238247673875) (lf 30238247673875)) (lf 6510223439) (lf 210014640652350) (lf 9150359765465805717532)) (node (node (lf 10773348923200854310916) (lf 7969885235038023893014) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1810525) (lf 3342667) (lf 8265096202707324796972)) (node (node (lf 12349489316) (lf 8191327236412815376420) (lf 12349489316) (lf 12349489316)) (lf 13134604257418382426180) (lf 3219847) (lf 16643981398)) (node (node (lf 55531042086981) (lf 127556637884486) (lf 55531042086981) (lf 55531042086981)) (lf 811059) (lf 918828887084204056) (lf 136347495776342))) (node (node (node (lf 1269787) (lf 15570763788) (lf 1269787) (lf 1269787)) (lf 51132995625029) (lf 3326221) (lf 8043699236229295472668)) (node (node (lf 1400875) (lf 1044943975536443418) (lf 1400875) (lf 1400875)) (lf 15101305037) (lf 3490135) (lf 102266795671606)) (node (node (lf 9076653869361651925142) (lf 1044957170481479718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 128108608413863) (lf 5771558919) (lf 8043735291414593568844)) (node (node (lf 12027736546106338197510) (lf 7969876249829001691198) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023543) (lf 13690830872) (lf 138003608223756)))) (node (node (node (node (lf 4630618117) (lf 138004280098878) (lf 4630618117) (lf 4630618117)) (node (lf 14631403723) (lf 8191327257303536304202) (lf 14631403723) (lf 14631403723)) (lf 141303956299993) (lf 116555346771992)) (node (node (lf 6375612447) (lf 7010510428015306260502) (lf 6375612447) (lf 6375612447)) (lf 66526963769431) (lf 3260715) (lf 8412724189696705167388)) (node (node (lf 90673421238059478307651596) (lf 118759604551712) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1827034) (lf 3408231) (lf 119859250413626)) (node (node (lf 1126002723126591642) (lf 972886377069330480) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7315742765) (lf 868363) (lf 1035940071595622476))) (node (node (node (lf 3422740499) (lf 82468740972556) (lf 3422740499) (lf 3422740499)) (lf 129757137707210) (lf 892989) (lf 1117018059967332376)) (node (node (lf 12013838499) (lf 127555698081814) (lf 12013838499) (lf 12013838499)) (lf 12765570287955625000986) (lf 3350935) (lf 125355869110316)) (node (node (lf 1499315) (lf 765702101975515172) (lf 1499315) (lf 1499315)) (lf 140752589652184) (lf 3424627) (lf 14227783764)) (node (node (lf 5033746499) (lf 972881985465417790) (lf 5033746499) (lf 5033746499)) (lf 909391) (lf 123152416636939) (lf 9150593983432754987092))) (node (node (node (lf 84022336846697872777953286) (lf 891806189405683724) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5839167571) (lf 17249009888) (lf 9150422815860589019164)) (node (node (lf 15369347237) (lf 999881586957221910) (lf 15369347237) (lf 15369347237)) (lf 6241869853) (lf 3178833) (lf 1008900880974135340)) (node (node (lf 11437512784544503578646) (lf 101166210482214) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 13134604257418382180388) (lf 3441021) (lf 14630600794)) (node (node (lf 13758931139) (lf 127556906319946) (lf 13758931139) (lf 13758931139)) (lf 2023635) (lf 1008900880973791256) (lf 9150593986731289870426))) (node (node (node (lf 120407060603027) (lf 127556100014092) (lf 120407060603027) (lf 120407060603027)) (lf 12544308438262509879364) (lf 3260687) (lf 918820093004709916)) (node (node (lf 90068884478223274941366282) (lf 1044953871141240858) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14832738461) (lf 3473755) (lf 119858981978166)) (node (node (lf 16711622839) (lf 104465953177648) (lf 16711622839) (lf 16711622839)) (lf 9076843046387410583718) (lf 123151744958475) (lf 954875278302806092)) (node (node (lf 15436669122) (lf 1044943977952362558) (lf 15436669122) (lf 15436669122)) (lf 8121147447) (lf 15033171992) (lf 1130512368456482842))))) (node (node (node (node (node (lf 286727) (lf 7852130336) (lf 286727) (lf 286727)) (node (lf 1777861) (lf 1044953873557159998) (lf 1777861) (lf 1777861)) (lf 7986798647) (lf 954875276826345496)) (node (node (lf 119859250954395) (lf 122052099571724) (lf 119859250954395) (lf 119859250954395)) (lf 14832804037) (lf 3277079) (lf 8486457122796149047324)) (node (node (lf 12483649698) (lf 127554489204768) (lf 12483649698) (lf 12483649698)) (lf 6510338127) (lf 3408225) (lf 136351656640566)) (node (node (lf 34638710399003) (lf 122058139484208) (lf 34638710399003) (lf 34638710399003)) (lf 16712016101) (lf 12482723851) (lf 1117004865827684428))) (node (node (node (lf 106507) (lf 16846225488) (lf 106507) (lf 106507)) (node (lf 51132727140427) (lf 122053173428304) (lf 51132727140427) (lf 51132727140427)) (lf 141303956185273) (lf 126450683002904)) (node (node (lf 6375858207) (lf 101165136478230) (lf 6375858207) (lf 6375858207)) (lf 66526426865689) (lf 3522861) (lf 1035913683316555804)) (node (node (lf 15839109290) (lf 999903577189629984) (lf 15839109290) (lf 15839109290)) (lf 53332690018337) (lf 3441003) (lf 136351925076026)) (node (node (lf 1564735) (lf 111058056986672) (lf 1564735) (lf 1564735)) (lf 7315693613) (lf 1035944469373550599) (lf 1035944469373567060))) (node (node (node (lf 10403111059) (lf 891797393312530444) (lf 10403111059) (lf 10403111059)) (lf 6376005711) (lf 2056413) (lf 7822194192156302082076)) (node (node (lf 12013887651) (lf 7969849206241004863510) (lf 12013887651) (lf 12013887651)) (lf 122610245001371) (lf 3162439) (lf 8043699245025388494892)) (node (node (lf 12282388643) (lf 7231979450987862016036) (lf 12282388643) (lf 12282388643)) (lf 15504023779) (lf 3408249) (lf 14227947604)) (node (node (lf 13624729795) (lf 909834889216999492) (lf 13624729795) (lf 13624729795)) (lf 202317522370640) (lf 85767678558232) (lf 119853881704534))) (node (node (node (lf 1237138) (lf 118753161773068) (lf 1237138) (lf 1237138)) (lf 14698586323) (lf 3482023) (lf 123155772080156)) (node (node (lf 12215181474) (lf 127553416052758) (lf 12215181474) (lf 12215181474)) (lf 6241820701) (lf 3391829) (lf 9150566939844758159404)) (node (node (lf 101717107859607) (lf 7305766428382346068006) (lf 101717107859607) (lf 101717107859607)) (lf 1062975421309026468) (lf 3383707) (lf 136354475212896)) (node (node (lf 125908377182403) (lf 12348932176) (lf 125908377182403) (lf 125908377182403)) (lf 1859795) (lf 12214255640) (lf 1035951066711900256)))) (node (node (node (node (lf 548883) (lf 1130525563669954602) (lf 548883) (lf 548883)) (node (lf 1663051) (lf 909835981749305414) (lf 1663051) (lf 1663051)) (lf 16577781943) (lf 1026932871938015256)) (node (node (lf 18143888236557) (lf 101165136347158) (lf 18143888236557) (lf 18143888236557)) (lf 48934106488855) (lf 3522841) (lf 1008892084881113116)) (node (node (lf 26941055131661) (lf 5369102368) (lf 26941055131661) (lf 26941055131661)) (lf 6376054863) (lf 3375461) (lf 8265096208204882935862)) (node (node (lf 11584834534455804051498) (lf 104458973855792) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 13355938164705535475754) (lf 704523) (lf 981896876067078220))) (node (node (node (lf 42334217805837) (lf 122053643321438) (lf 42334217805837) (lf 42334217805837)) (lf 51132727140421) (lf 1153058410315186360) (lf 1026940568519524376)) (node (node (lf 1297054836638056472) (lf 82468741185558) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 16711885013) (lf 3359035) (lf 837764094462738476)) (node (node (lf 4228259887) (lf 127556636950560) (lf 4228259887) (lf 4228259887)) (lf 12986944728738600517664) (lf 3375473) (lf 13690912844)) (node (node (lf 12819316918) (lf 127557845057584) (lf 12819316918) (lf 12819316918)) (lf 15906480301) (lf 119852807929867) (lf 8412697198885266473044))) (node (node (node (lf 1745053) (lf 12348293132) (lf 1745053) (lf 1745053)) (lf 7449731147) (lf 140754267504860) (lf 8412490002516081475612)) (node (node (lf 6778298403) (lf 882787995705966614) (lf 6778298403) (lf 6778298403)) (lf 9224371956933029609626) (lf 3342663) (lf 9150503889449974857772)) (node (node (lf 1515699) (lf 1044939578160955428) (lf 1515699) (lf 1515699)) (lf 15504007331) (lf 3506553) (lf 15301640278)) (node (node (lf 15235375299) (lf 107764488454212) (lf 15235375299) (lf 15235375299)) (lf 974947) (lf 85769020735512) (lf 1117015860944044118))) (node (node (node (lf 48930482233367) (lf 12348686348) (lf 48930482233367) (lf 48930482233367)) (lf 14698569875) (lf 3178765) (lf 136349911810076)) (node (node (lf 3288653861) (lf 972862187813339162) (lf 3288653861) (lf 3288653861)) (lf 14832853197) (lf 3539285) (lf 1026915280154820652)) (node (node (lf 135801968320663) (lf 972868784883367974) (lf 135801968320663) (lf 135801968320663)) (lf 13208400242012121219142) (lf 3506559) (lf 15435907174)) (node (node (lf 125908377247941) (lf 127558248497246) (lf 125908377247941) (lf 125908377247941)) (lf 991349) (lf 1026922976333217816) (lf 1117019159479009382)))) (node (node (node (node (lf 1597603) (lf 16845226032) (lf 1597603) (lf 1597603)) (node (lf 120410282221763) (lf 127556637032518) (lf 120410282221763) (lf 120410282221763)) (lf 1693419988264583256) (lf 981901273039798296)) (node (node (lf 2214846491) (lf 127553415413782) (lf 2214846491) (lf 2214846491)) (lf 53332287348821) (lf 3244321) (lf 8412697168098940895260)) (node (node (lf 26941055082509) (lf 107764488110112) (lf 26941055082509) (lf 26941055082509)) (lf 15034212570) (lf 3506533) (lf 112162668904506)) (node (node (lf 105015911211163) (lf 972885277557686320) (lf 105015911211163) (lf 105015911211163)) (lf 893035) (lf 15301640199) (lf 1008918473831350348))) (node (node (node (lf 9961593105864873558022) (lf 855766396733407244) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 1062970472097464516) (lf 2056411) (lf 123152416636952)) (node (node (lf 3422904355) (lf 855785094336987158) (lf 3422904355) (lf 3422904355)) (lf 52232909905995) (lf 3244351) (lf 11543429164)) (node (node (lf 401453) (lf 127557845057568) (lf 401453) (lf 401453)) (lf 123709958095064) (lf 3482023) (lf 126457528238156)) (node (node (lf 4765294659) (lf 891817192172601406) (lf 4765294659) (lf 4765294659)) (lf 7449960527) (lf 1026940568519524359) (lf 8412724220483030745172))) (node (node (node (lf 30238650343447) (lf 127554354970636) (lf 30238650343447) (lf 30238650343447)) (lf 6510223437) (lf 210014640521278) (lf 100066027552796)) (node (node (lf 11611185315) (lf 1044943975268007958) (lf 11611185315) (lf 11611185315)) (lf 6510321755) (lf 3375437) (lf 8412670155297269645356)) (node (node (lf 1499191) (lf 1044957170347261988) (lf 1499191) (lf 1499191)) (lf 13134604257418382426148) (lf 3375485) (lf 123159932829786)) (node (node (lf 11953868503918561476612) (lf 108864000081990) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13651122103079349665842) (lf 954857684640038936) (lf 8412724223781565628506))) (node (node (node (lf 50031738724379) (lf 12348932108) (lf 50031738724379) (lf 50031738724379)) (lf 102762974726248130400632900) (lf 3162383) (lf 8265060165114212745244)) (node (node (lf 58827026571307) (lf 7969903251635556663322) (lf 58827026571307) (lf 58827026571307)) (lf 15101304989) (lf 3359067) (lf 112162400469046)) (node (node (lf 9076626847213796245654) (lf 101166478655530) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 127008828350631) (lf 5771558923) (lf 8265096220299510841420)) (node (node (lf 12027736550504854511622) (lf 1044942878440718398) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 991351) (lf 14227767320) (lf 1130494776270176282)))) (node (node (node (node (lf 4630814725) (lf 138001460871230) (lf 4630814725) (lf 4630814725)) (node (lf 119860459299010) (lf 1044953874362466378) (lf 119860459299010) (lf 119860459299010)) (lf 141303956299961) (lf 1117009263874179096)) (node (node (lf 2080595991) (lf 747680006884605974) (lf 2080595991) (lf 2080595991)) (lf 53332287348761) (lf 3309867) (lf 8486511165991677591580)) (node (node (lf 90673421238059478307602444) (lf 122058139484192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1843297) (lf 3424615) (lf 123157785346106)) (node (node (lf 4094124077) (lf 999907975236206640) (lf 4094124077) (lf 4094124077)) (lf 893029) (lf 16643981323) (lf 1117004865827848268))) (node (node (node (lf 1237139) (lf 999881586956746764) (lf 1237139) (lf 1237139)) (lf 1062970472097464516) (lf 761917) (lf 126450951569432)) (node (node (lf 15235063971) (lf 101165136986134) (lf 15235063971) (lf 15235063971)) (lf 12765570287955624935450) (lf 3547567) (lf 126455380754476)) (node (node (lf 1532083) (lf 1044928583044513828) (lf 1532083) (lf 1532083)) (lf 1859683) (lf 3506547) (lf 119860995244116)) (node (node (lf 13356277955) (lf 999903583229689918) (lf 13356277955) (lf 13356277955)) (lf 909359) (lf 774704900767711256) (lf 1026937270387376212))) (node (node (node (lf 84023517438318590189256710) (lf 909820588183601164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 6107603027) (lf 3162371) (lf 112160655638556)) (node (node (lf 125355869642914) (lf 127553415806998) (lf 125355869642914) (lf 125355869642914)) (lf 6510321749) (lf 3211601) (lf 1116987273641639980)) (node (node (lf 11437512780695877238806) (lf 972878685722574886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 128108474179749) (lf 3473789) (lf 136354072559706)) (node (node (lf 14295802051) (lf 111063023337546) (lf 14295802051) (lf 14295802051)) (lf 2023603) (lf 1026915279751708696) (lf 1035947768177016922))) (node (node (node (lf 120409073885339) (lf 108857020432396) (lf 120409073885339) (lf 120409073885339)) (lf 12544308438262711230532) (lf 3293455) (lf 9150503880653881835548)) (node (node (lf 102815948431523) (lf 972862189290061850) (lf 102815948431523) (lf 102815948431523)) (lf 1826911) (lf 3490139) (lf 123157516910646)) (node (node (lf 16644513974) (lf 107764488110128) (lf 16644513974) (lf 16644513974)) (lf 1108012517094375590) (lf 10469212171) (lf 9150539935839179931724)) (node (node (lf 1630405) (lf 972881979022901310) (lf 1630405) (lf 1630405)) (lf 974951) (lf 15301640216) (lf 1130514567479771162))))) (node (node (node (node (node (lf 155659) (lf 16844718112) (lf 155659) (lf 155659)) (node (lf 1908933) (lf 127556100407358) (lf 1908933) (lf 1908933)) (lf 7986667575) (lf 112155958018072)) (node (node (lf 981886983818403986) (lf 15569911820) (lf 981886983818403986) (lf 981886983818403986)) (lf 990910679573217476) (lf 3326231) (lf 954848890023739420)) (node (node (lf 1417261) (lf 12348424224) (lf 1417261) (lf 1417261)) (lf 6510338079) (lf 3440993) (lf 7822338321638029361206)) (node (node (lf 33539064422427) (lf 15570763824) (lf 33539064422427) (lf 33539064422427)) (lf 136355080093924) (lf 13690830859) (lf 8265123241897275113548))) (node (node (node (lf 221195) (lf 7852638288) (lf 221195) (lf 221195)) (node (lf 44535388921869) (lf 999917871914795096) (lf 44535388921869) (lf 44535388921869)) (lf 141303956054201) (lf 7114244120)) (node (node (lf 53328528793629) (lf 855766396733620246) (lf 53328528793629) (lf 53328528793629)) (lf 66526963769369) (lf 3359031) (lf 1116978477548781596)) (node (node (lf 129753983303844) (lf 127556100014112) (lf 129753983303844) (lf 129753983303844)) (lf 53332689952801) (lf 3457387) (lf 8486421110491804434490)) (node (node (lf 4228341815) (lf 118753162035248) (lf 4228341815) (lf 4228341815)) (lf 7315497005) (lf 116555346771975) (lf 116555346788436))) (node (node (node (lf 14161207443) (lf 999883785980035084) (lf 14161207443) (lf 14161207443)) (lf 7449747535) (lf 2105581) (lf 774704903586414620)) (node (node (lf 15235113123) (lf 8191210135125922136086) (lf 15235113123) (lf 15235113123)) (lf 120410684874907) (lf 3211591) (lf 8265060173910305767468)) (node (node (lf 12282388627) (lf 7305766427282834440228) (lf 12282388627) (lf 12282388627)) (lf 15369789635) (lf 3424633) (lf 136353669906516)) (node (node (lf 14161600707) (lf 107764488208452) (lf 14161600707) (lf 14161600707)) (lf 202317522370608) (lf 981870486713761816) (lf 1117012562409111638))) (node (node (node (lf 12215050386) (lf 15569649676) (lf 12215050386) (lf 12215050386)) (lf 14295916739) (lf 3514795) (lf 125354795368476)) (node (node (lf 15436406946) (lf 999883785980084250) (lf 15436406946) (lf 15436406946)) (lf 6241755165) (lf 3424597) (lf 8486511174787770613804)) (node (node (lf 105015642841255) (lf 855775194034716710) (lf 105015642841255) (lf 105015642841255)) (lf 1062977070777794724) (lf 3408255) (lf 126459138850916)) (node (node (lf 14295867589) (lf 999917876880851032) (lf 14295867589) (lf 14295867589)) (lf 1859763) (lf 12482723864) (lf 9150621011627589025888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138001460478000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58829174317131) (lf 7969903275824812474438) (lf 58829174317131) (lf 58829174317131)) (lf 2039929) (lf 112157300195352)) (node (node (lf 33537319477261) (lf 891795194289324054) (lf 33537319477261) (lf 33537319477261)) (lf 52232641372183) (lf 3195163) (lf 1026906483659030556)) (node (node (lf 33538124898341) (lf 15569649696) (lf 33538124898341) (lf 33538124898341)) (lf 6376054815) (lf 3391845) (lf 8486457137089800208438)) (node (node (lf 11584834534455803985946) (lf 972881979022753840) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 13355938164705535279146) (lf 14630469639) (lf 9150566957436944203852))) (node (node (node (lf 9887797112474035109892) (lf 765694402843820044) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 59928820162629) (lf 1153058410315055288) (lf 119853881704472)) (node (node (lf 10625756950164884652056) (lf 972859988790083606) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 16711950553) (lf 3473723) (lf 9150422824656682041388)) (node (node (lf 7449485359) (lf 127556905418784) (lf 7449485359) (lf 7449485359)) (lf 12986944728738600452128) (lf 3408241) (lf 119860458373196)) (node (node (lf 1564858) (lf 127558247759920) (lf 1564858) (lf 1564858)) (lf 130307430383788) (lf 123151745466379) (lf 8486484175180238897236))) (node (node (node (lf 14228357266) (lf 15569518604) (lf 14228357266) (lf 14228357266)) (lf 7449731143) (lf 7449862207) (lf 8486276978811053899804)) (node (node (lf 6778363941) (lf 8191237156723686408214) (lf 6778363941) (lf 6778363941)) (lf 9224362949183415074970) (lf 3195211) (lf 954857684774584364)) (node (node (lf 1466533) (lf 972867685371740196) (lf 1466533) (lf 1466533)) (lf 1035953273856082082) (lf 3539321) (lf 15435874390)) (node (node (lf 8338874188302428700867) (lf 972886383511928902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 974931) (lf 837764092583575576) (lf 125351439925334))) (node (node (node (lf 153937533673494) (lf 118759604551692) (lf 153937533673494) (lf 153937533673494)) (lf 981901281160872082) (lf 3195149) (lf 7822338307344378200092)) (node (node (lf 19864535076) (lf 855785094605422618) (lf 19864535076) (lf 19864535076)) (lf 14832853149) (lf 3359063) (lf 1035922479409578028)) (node (node (lf 7010591510958326464662) (lf 127554489548838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13208400242012121219110) (lf 3539327) (lf 136354877866086)) (node (node (lf 1026937276964839618) (lf 122058139615326) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 958565) (lf 102261695397912) (lf 138000118136844)))) (node (node (node (node (lf 13020446866) (lf 122058139672670) (lf 13020446866) (lf 13020446866)) (node (lf 119860459299010) (lf 1044953874094030918) (lf 119860459299010) (lf 119860459299010)) (lf 206716307144792) (lf 1008922871206674456)) (node (node (lf 2214846487) (lf 7010501420816051503126) (lf 2214846487) (lf 2214846487)) (lf 66526426882133) (lf 3227941) (lf 981870487788011548)) (node (node (lf 33538124849165) (lf 108863999754272) (lf 33538124849165) (lf 33538124849165)) (lf 15034212570) (lf 3539301) (lf 116560715481146)) (node (node (lf 1126004372998078634) (lf 909835981346619440) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7315742821) (lf 15301640203) (lf 9150593979034708475980))) (node (node (node (lf 1204243) (lf 882787994900283404) (lf 1204243) (lf 1204243)) (lf 120960038027460) (lf 2056379) (lf 1117015860944044056)) (node (node (lf 11208532131) (lf 972878684648833046) (lf 11208532131) (lf 11208532131)) (lf 52232909840411) (lf 3277119) (lf 119858310889516)) (node (node (lf 1466419) (lf 127558247759904) (lf 1466419) (lf 1466419)) (lf 140752589668572) (lf 3359091) (lf 13691076684)) (node (node (lf 5033730115) (lf 909831590682116158) (lf 5033730115) (lf 5033730115)) (lf 7449960495) (lf 1026940568519524363) (lf 8486511196778003169364))) (node (node (node (lf 47830836387863) (lf 855775192826560524) (lf 47830836387863) (lf 47830836387863)) (lf 1513262256791076940) (lf 210014103650366) (lf 102265050841116)) (node (node (lf 125905692565667) (lf 909809593470238742) (lf 125905692565667) (lf 125905692565667)) (lf 6241869909) (lf 3391821) (lf 954857686116761644)) (node (node (lf 34638307581975) (lf 999889284612472868) (lf 34638307581975) (lf 34638307581975)) (lf 13134604253569890156580) (lf 3391869) (lf 125358956118106)) (node (node (lf 11953940561512599404548) (lf 111063023091786) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2056439) (lf 94563771711512) (lf 8486511200076538052698))) (node (node (node (lf 85231410240267290920763402) (lf 909831583300042764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12544308438262711230546) (lf 3211535) (lf 8412634117704157593628)) (node (node (lf 58827831877675) (lf 999883785980477466) (lf 58827831877675) (lf 58827831877675)) (lf 14832804045) (lf 3391835) (lf 116560447045686)) (node (node (lf 9076653869361651826838) (lf 127554757722154) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1108013067185963206) (lf 119852807421959) (lf 8412670172889455689804)) (node (node (lf 98531217821735768159698950) (lf 7969885257028256448574) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147495) (lf 704536) (lf 1130496975293464602)))) (node (node (node (node (lf 188423) (lf 138004280164422) (lf 188423) (lf 188423)) (node (lf 14631395522) (lf 999910175333400650) (lf 14631395522) (lf 14631395522)) (lf 136905775456441) (lf 119852807929880)) (node (node (lf 6375596059) (lf 7969741119849947774998) (lf 6375596059) (lf 6375596059)) (lf 66526426882073) (lf 3375405) (lf 1008892085552283676)) (node (node (lf 130303739125925) (lf 15570763808) (lf 130303739125925) (lf 130303739125925)) (lf 53332690051161) (lf 3457383) (lf 125356808634426)) (node (node (lf 4094124061) (lf 127556636950576) (lf 4094124061) (lf 4094124061)) (lf 893005) (lf 1008918473160097803) (lf 981901273039814740))) (node (node (node (lf 1269907) (lf 127553415331852) (lf 1269907) (lf 1269907)) (lf 129757137707204) (lf 1711431637323710524) (lf 136347495776280)) (node (node (lf 11476983971) (lf 7231979443291280621590) (lf 11476983971) (lf 11476983971)) (lf 12765561280206010400794) (lf 3178821) (lf 11543593004)) (node (node (lf 1466531) (lf 90165322580004) (lf 1466531) (lf 1466531)) (lf 6913040483) (lf 3539315) (lf 123159530176596)) (node (node (lf 13624713411) (lf 127556101013566) (lf 13624713411) (lf 13624713411)) (lf 7449960551) (lf 10469212184) (lf 1035944469642133588))) (node (node (node (lf 84023517546408279848181766) (lf 999892582073188364) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 5704933395) (lf 3195139) (lf 116558702215196)) (node (node (lf 1368103) (lf 8191327228716233981974) (lf 1368103) (lf 1368103)) (lf 6510321741) (lf 3244369) (lf 8265123224305089069100)) (node (node (lf 101717107957927) (lf 127555698212902) (lf 101717107957927) (lf 101717107957927)) (lf 1062977070778040516) (lf 3506557) (lf 125359358771296)) (node (node (lf 15369543875) (lf 118759604551760) (lf 15369543875) (lf 15369543875)) (lf 2056419) (lf 1035922479140667416) (lf 9150621008329054142554))) (node (node (node (lf 120409073868947) (lf 127556636950540) (lf 120409073868947) (lf 120409073868947)) (lf 14564368595) (lf 3326223) (lf 954848888681562140)) (node (node (lf 11544125602) (lf 90165322481696) (lf 11544125602) (lf 11544125602)) (lf 53332690034775) (lf 3277151) (lf 125356540198966)) (node (node (lf 1531963) (lf 108863999754288) (lf 1531963) (lf 1531963)) (lf 136904835916005) (lf 11543085063) (lf 981896874993303628)) (node (node (lf 1777863) (lf 999903577189777470) (lf 1777863) (lf 1777863)) (lf 974935) (lf 15435874328) (lf 137999044706330))))) (node (node (node (node (node (lf 548875) (lf 16846225440) (lf 548875) (lf 548875)) (node (lf 1908953) (lf 972885277557784644) (lf 1908953) (lf 1908953)) (lf 16712130791) (lf 981896874993221656)) (node (node (lf 119859250946194) (lf 122053173428236) (lf 119859250946194) (lf 119859250946194)) (lf 52232775721031) (lf 3424537) (lf 9150539909450900865052)) (node (node (lf 26941055131685) (lf 107756703318048) (lf 26941055131685) (lf 26941055131685)) (lf 6376087639) (lf 3490145) (lf 8265060179407863906358)) (node (node (lf 34638576115755) (lf 12348932144) (lf 34638576115755) (lf 34638576115755)) (lf 61030076604459) (lf 14227767303) (lf 8412697194487219961932))) (node (node (node (lf 352267) (lf 138004280311896) (lf 352267) (lf 352267)) (node (lf 51132458688581) (lf 127557845237848) (lf 51132458688581) (lf 51132458688581)) (lf 136904835801273) (lf 136347495612440)) (node (node (lf 53328528793625) (lf 882787994900496406) (lf 53328528793625) (lf 53328528793625)) (lf 15101272277) (lf 3424567) (lf 100067101294636)) (node (node (lf 15839109284) (lf 127556502716448) (lf 15839109284) (lf 15839109284)) (lf 53332287299617) (lf 3506539) (lf 1008908577555529786)) (node (node (lf 4228341791) (lf 15569911856) (lf 4228341791) (lf 4228341791)) (lf 15906676941) (lf 116555346771979) (lf 1117009263874195540))) (node (node (node (lf 1286291) (lf 84669777526796) (lf 1286291) (lf 1286291)) (lf 5302214727) (lf 2105565) (lf 8043555121041219354652)) (node (node (lf 8338730055520019054755) (lf 1044939577221431318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9224371956933029675210) (lf 3227975) (lf 8412634126500250615852)) (node (node (lf 12550824099) (lf 855774094523088932) (lf 12550824099) (lf 12550824099)) (lf 15369789603) (lf 3449251) (lf 14630469718)) (node (node (lf 15235342531) (lf 999906881764573252) (lf 15235342531) (lf 15235342531)) (lf 1657385143260282928) (lf 1008892084880637976) (lf 1026943867054456918))) (node (node (node (lf 1491095) (lf 107764488110092) (lf 1491095) (lf 1491095)) (lf 14295916691) (lf 3547567) (lf 126454307012636)) (node (node (lf 126456052375714) (lf 127553683849242) (lf 126456052375714) (lf 126456052375714)) (lf 15101305051) (lf 3473749) (lf 1008900881645305900)) (node (node (lf 100617327796375) (lf 7969849215037097885734) (lf 100617327796375) (lf 100617327796375)) (lf 1892455) (lf 3441023) (lf 15301689444)) (node (node (lf 15369609413) (lf 127557845844056) (lf 15369609413) (lf 15369609413)) (lf 1728691) (lf 102260353220632) (lf 1117015860944126048)))) (node (node (node (node (lf 1335443) (lf 138003608223792) (lf 1335443) (lf 1335443)) (node (lf 58829979623499) (lf 909835983762571334) (lf 58829979623499) (lf 58829979623499)) (lf 1693419988264583256) (lf 1117004865827602456)) (node (node (lf 14832345243) (lf 972859988789952534) (lf 14832345243) (lf 14832345243)) (lf 103367511432038939215151126) (lf 3244315) (lf 85769021210652)) (node (node (lf 24741897609229) (lf 7382368288) (lf 24741897609229) (lf 24741897609229)) (lf 105784551419033653416149022) (lf 3424613) (lf 1008906378532274230)) (node (node (lf 11584825526706189451290) (lf 999903577189630000) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 13355929156955920744490) (lf 14630469643) (lf 8412724216084984234060))) (node (node (node (lf 9887797121270128132100) (lf 82466593488908) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 44535388872717) (lf 1121531562716496056) (lf 1117012562409111576)) (node (node (lf 2885984291) (lf 999881586956959766) (lf 2885984291) (lf 2885984291)) (lf 1794139) (lf 3522875) (lf 112161729380396)) (node (node (lf 4228243499) (lf 15569911840) (lf 4228243499) (lf 4228243499)) (lf 12986944727638820388896) (lf 3441009) (lf 123158993305676)) (node (node (lf 1564854) (lf 122053173428272) (lf 1564854) (lf 1564854)) (lf 7449960551) (lf 7114244107) (lf 981901274113589332))) (node (node (node (lf 1237015) (lf 855774093314916364) (lf 1237015) (lf 1237015)) (lf 7449862223) (lf 210014640652382) (lf 774704904928591900)) (node (node (lf 6778298373) (lf 1044942875756363798) (lf 6778298373) (lf 6778298373)) (lf 9224371956382669815962) (lf 3244363) (lf 8043735273822407524396)) (node (node (lf 1515685) (lf 127554355331108) (lf 1515685) (lf 1515685)) (lf 1876069) (lf 3187075) (lf 868438)) (node (node (lf 1613893) (lf 999907981276201030) (lf 1613893) (lf 1613893)) (lf 811091) (lf 11543085080) (lf 126450951569494))) (node (node (node (lf 153937533730841) (lf 122058139484172) (lf 153937533730841) (lf 153937533730841)) (lf 1744981) (lf 3244301) (lf 918820091662532636)) (node (node (lf 19864616996) (lf 127555698114586) (lf 19864616996) (lf 19864616996)) (lf 15101305045) (lf 3424599) (lf 1116987273641803820)) (node (node (lf 9076653869361651925158) (lf 8191327237512327004198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 128108608643239) (lf 102258473893895) (lf 16643981418)) (node (node (lf 12027664488512300269574) (lf 15570763886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 958549) (lf 1116994970222805016) (lf 16844718092)))) (node (node (node (node (lf 2483134469) (lf 138001460625470) (lf 2483134469) (lf 2483134469)) (node (lf 13691871426) (lf 972886378545872966) (lf 13691871426) (lf 13691871426)) (lf 141303956300009) (lf 1035944469373550616)) (node (node (lf 4228128799) (lf 738672807629848598) (lf 4228128799) (lf 4228128799)) (lf 48934106603545) (lf 3457321) (lf 9150566931048665137180)) (node (node (lf 90673421238059478307651620) (lf 12348686368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1835231) (lf 3359079) (lf 12482953274)) (node (node (lf 1126004372998078618) (lf 108857020432432) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315742797) (lf 15435874315) (lf 1026932872340865100))) (node (node (node (lf 1812127763) (lf 909809593067159564) (lf 1812127763) (lf 1812127763)) (lf 129756131049668) (lf 893021) (lf 125351439925272)) (node (node (lf 11476967587) (lf 999900282413105174) (lf 11476967587) (lf 11476967587)) (lf 12765570287955625001034) (lf 3309887) (lf 123156845821996)) (node (node (lf 3959873587) (lf 15570157600) (lf 3959873587) (lf 3959873587)) (lf 140752589668568) (lf 3391859) (lf 136353133035596)) (node (node (lf 5570601027) (lf 104465953325118) (lf 5570601027) (lf 5570601027)) (lf 909415) (lf 119853881704459) (lf 1008922871877861460))) (node (node (node (lf 47832447000599) (lf 101166478606348) (lf 47832447000599) (lf 47832447000599)) (lf 1728595) (lf 17249018081) (lf 8043618171436002656284)) (node (node (lf 15369281699) (lf 972859988790345750) (lf 15369281699) (lf 15369281699)) (lf 6241869901) (lf 3490125) (lf 981879282807259180)) (node (node (lf 11437512784544503578662) (lf 101166210220070) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 107598678076771388835266596) (lf 3416479) (lf 126458467762266)) (node (node (lf 11953940565910645915652) (lf 972888582535184458) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023651) (lf 981879282806915096) (lf 1008926170412744794))) (node (node (node (lf 102814874558611) (lf 972881979022753804) (lf 102814874558611) (lf 102814874558611)) (lf 12544308436063486623812) (lf 3244303) (lf 8486421093999130017820)) (node (node (lf 90067113590792198824411146) (lf 127553684242458) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14832803997) (lf 3440987) (lf 12214517814)) (node (node (lf 9076653868811560468630) (lf 127555698245674) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108013067185963174) (lf 123151744958471) (lf 8486457149184428113996)) (node (node (lf 15503777987) (lf 8191246185913173721150) (lf 15503777987) (lf 15503777987)) (lf 8121147479) (lf 14630469656) (lf 137999044444186)))) (node (node (node (node (lf 319495) (lf 138002266177610) (lf 319495) (lf 319495)) (node (lf 1679437) (lf 127557845057616) (lf 1679437) (lf 1679437)) (lf 136905775325369) (lf 123151745466392)) (node (node (lf 4228112407) (lf 1044926383081701398) (lf 4228112407) (lf 4228112407)) (lf 66526963769429) (lf 3391789) (lf 9150593952646429409308)) (node (node (lf 11611226276) (lf 104458973855776) (lf 11611226276) (lf 11611226276)) (lf 53332690051153) (lf 3359083) (lf 126456320278586)) (node (node (lf 4094009373) (lf 972888576092618800) (lf 4094009373) (lf 4094009373)) (lf 892973) (lf 1026937269984591879) (lf 1008922871206690900))) (node (node (node (lf 1466515) (lf 765696601867108364) (lf 1466515) (lf 1466515)) (lf 5436465227) (lf 2105595) (lf 94568469331996)) (node (node (lf 12013854883) (lf 7305766419586253045782) (lf 12013854883) (lf 12013854883)) (lf 12765570287405265141786) (lf 3195205) (lf 136350985551916)) (node (node (lf 1466515) (lf 127554355068964) (lf 1466515) (lf 1466515)) (lf 7181475939) (lf 3252619) (lf 125358553464916)) (node (node (lf 14161584323) (lf 104465953570878) (lf 14161584323) (lf 14161584323)) (lf 7449976913) (lf 918820090991050776) (lf 1117009263874359380))) (node (node (node (lf 84023517546408279781031942) (lf 127554757672972) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 6107619411) (lf 3326211) (lf 10469687324)) (node (node (lf 6912663591) (lf 1044953870872805398) (lf 6912663591) (lf 6912663591)) (lf 6510321693) (lf 3342673) (lf 8486484153190006341676)) (node (node (lf 105015777091751) (lf 101166210727974) (lf 105015777091751) (lf 105015777091751)) (lf 1062977070778040484) (lf 3539325) (lf 126458870415456)) (node (node (lf 117111747289283) (lf 122058139484240) (lf 117111747289283) (lf 117111747289283)) (lf 2056403) (lf 94565113888792) (lf 1117012562409242714))) (node (node (node (lf 102265051635858) (lf 999910174259494924) (lf 102265051635858) (lf 102265051635858)) (lf 14832804051) (lf 3211543) (lf 8043735265026314502172)) (node (node (lf 12483657899) (lf 127554354970656) (lf 12483657899) (lf 12483657899)) (lf 6510338139) (lf 3318163) (lf 126456051843126)) (node (node (lf 34638710399027) (lf 12348686384) (lf 34638710399027) (lf 34638710399027)) (lf 15638257893) (lf 11543085067) (lf 1008918473160179788)) (node (node (lf 1908935) (lf 127556100161598) (lf 1908935) (lf 1908935)) (lf 974903) (lf 868376) (lf 137999044952090))))))
set_option maxRecDepth 524288 in
private def p18786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fc26d4ab78a86103a54ec25304630e741184a93868e0d1400a4a8989fe14f252cc29f04e9294e13182c6903f00a4013839307190af616a82bc90372adc207481782760652405c0290046202a407c029004e158a406c5450a45202e1298230901315142074563867e0e3a0c8c137034a064215ec25b0579157e17582cc8abb11b426241f5803a0a340fa8a5900bd156e095847b096e06a22acc229003200ba2abc229003211aa19bc04300fd0cce19b84470665154e00c822f005d071e1578318838b071c0e283e88a37146c27b82b68aa304e40a8454f85ea112a2a3c04d007e054229fc32704a914e60d981ee887b0b8421e402d845e00b2299ca5301b506ee0dd81f88a5304ec0cc4525836607c228fc39b09a90f4e26c8254838303041e941bf838206fc1f441758aaa141c194416d82da0f6c0ba4499893212d40d4446b804611aa0fac24903e90d561f6835486af0fb41ab4075804a01d2017c023005d03e601380f883e300840f841ef804207ba0f9c02103e5017e00e805e80b7007402d405d803a017202cc01d00b108460148210805b008c0164031804600c213bc3ef04ed09ee1f7827a84f30fbc13c427587de09d2208c3eb082110561f5841484e70fbc139435987da0d621a8c3ed06a10d4e1f683528a37151c29c450f8a8e146a277c54709dd129e2a384a6890f151c24345098a8e143a26ac5570aa512ee2ab84d4893f155c24f44958a7e1252239c54f08e5116e2a7845a895f12ec25744a38976128a245c4bb0915141e284850689f7142427d44e98a1213a226bc50909ad147629985248a2f14cc28e45118a66144222fc56308bd13fe2b1851e89bf158c28b44b98972137a0d0c4ff034113f629484fc897f154425f443d8abe10f22aac55d0879154e2aa843c8a7b154c21e453b8ab610f229ac55908790f4e29e83d2896314ec1e9445f8a6a0f4a0d0c4b10341003622f800c88b7116c0064805806e007454e4801880e2a220cbc435032d0b2621982c8859710cc16542cd88660b32163c433058d065621a8194859f10cc16747f788b2112a3f8c3ab02411fbe1d58232896f13fc25b47ed86021b5a268c4b909a111e654684788caf02d406d44798fee11e440d880d0782205a23cc4790cae207c21a880903120ec4390447988f2195e2208435152603fa23cc65708660c62019c4790065195e2218441086a048c04887ed0312195c3f782b515821fc23f7c433086a1c6232bc433086a20143f7880f01160ad432b47ed88661fb4400880b01160ad43304acd8076018a565c28d0ef911ae235802e9593296c1bd4ac78fae0c043e14a3587d628d2266c55109992a8e0198aa300b52b16219821c8a4314842ab8ac38aca113a40dca9b10352b060858ac088fb11f4019447388e600ca560c1890d5114de2ab853707a512d629484b4892306942c1445d801a00cc248845c893713fc24d44c18a7e1302265c4b9099511ae235803288eb11d40194a49806609545248472953f02d454f4abf85a6097c17e82b881ef009c07b4ab587d62ad23fec43515751fde3fb87fd07821ffa55ec4df097211c255dc0bd02052ae62088ab7887a150c2ab8554892f14cc24b441387d6096c15182d50825119623284e8956b0fcc2084ab38aca13d62ab84f4956318b418386248a8b151c2a2447b88f600ca278c4f10a1215aa271c55709c52abe39081a50e012ab61fe830108a52a3601e8a8c955700740198aa300bd12ae2b184aa88db15442364a4388a6158621e8a430ac12aa6518850a88d711cc2a7846a88ef11dc0194aa7806607c423b84c78a7e131a0fac1b9051a07d2552c03715432a8401944818a7e1202551c4810a7e11da550c4790906016254fc15f01c52a7604d8058891b15442464a93824e02dc08144c38a9e130a248c55108e902ae055803315261242030c03b00c12a6e21a81ac9533159454bc5570a412a5602180869527153c2394a91816a038a547c0b501c914c62b483c508c7118c2984a3387e61144519840e951b10d42198086946b0fcc51a44a983ca119e17a82848183119c25440bf817e03041f44a8b81ba055a544c2ab150f0e04214441384ea13a4209846588ca152a542c2df01520caa541c54108d311a42b08a7d87e6114a196c43d065a29f42aa4a81881205e42164a7f94a60052282c32b07de096428284e504e912962b184a494fb155c2814a7b85d6112a53cc05702b114e629c83d289cb151c272448988ca122253bc4e109e7158c279446188c2129c0ac4a7585720f4c27b85470a7129ce27084ed8ac613b2538c2f9012129be202829b14db015c1474a6b889e0f0c2b085630a5529a62078a67865229962a285470a09298e1ae8449050902e605c80b7033129860cc8a5f816e03f252ec1c30429296e0e1821c833310d40cc4a598992120e294848294af04ec0a84a55887a143c2a3855894a702e405d83e8885f101c2174a5180760132527c2f104792936156843094970eac2254a498a9e1362523c0d7002921de419806b10ed291617c844a9487158c2a94a41872e083c1c64a3f87d610441a98a3d8a8614362ab850c894310f425085330ab528ee1d582f1089528e616b820f057928de16982b8946b10442288a338a8228c62b18560945f0fac1fb829d082528b61328267002928ae16982fd04be0ada207c3eb081d) (ReplayFast.packedGroup 6 0x7245c14c118a7614745b746c7872a1b1a3cbc79707460e8436447978dd60e943cb46c787320e5c3634c0f84ae09d23bdc68705ca1dea606c72905ca1972605cba9181328f420a44e989d209ea603c26b00fa0b22602c1c3042d300e19f8395180329541a94b81867e0e545c04bff860e0ada5a6cb4d0cc92ff618387c897f70c043e04bf98a4614245ba481b87ee206a5fbc00f02052fd614f8a590829158e1ca856297e713fc2954bf18396087252cc54309c629625acc34107ea14dc5ac4bef84f213a42894bed818a02dc1af4beb87ea2efc3fd4be997ba2b7e56f856697cf079c4654be5876e28ca58fcb1f04e92f8e0e78278973b0df45ce4be1952e2f7e29683c297bb0fec1db844e97b72ca41e280eb06d911ae010846a97b30edc3b54a77876e1ef24c1c97f120a0c944c142bd85fe0c043ce427384b60af453b8272959f2b3c13d4a6594ca10525ebc3b100b52f56156833097a7079c1b14bd1876228ca5e7c51d0ad211425cdc3b716592ba626a8ae896e32bcc1a94b5b87e628fa5a6c0a90bf52c461fd80df02ad184614c8610960f0e6c3f4481b8532206a267c3fb173506d60da84ce83eb02840fa402f802e00ba582c2d516992b4e1d88b70949b0e4c58842bf84be0afa405c39d101528ae1778b5a8fff08fc582445d85f211721abc39506ad010e02180628ff70e4c5b747f985b62c1a3fac45714991fce012843300521fec52d87f9004e1fd43fe87f30ffe0f741ea8a2a810710cc21a80828203086410b801303922b4c0804bcd80f60b241f3819894570da41bd85968b6f094c19445af805216bc51585b69797128408c42a9855210b25e4c50906a52f1e1538bc6978b2f145b74bc784c62c025e2ca970a5a0f125e1c0cd07462c225e0c0b501cd2efe406840e96430f245908414977b04ec0cb4bbb833a197a5dac2d517690e1e4ec89ef070e25da5dcc393073a0e6c3cb4bb7873e1b525dac2e305c219c22e0c61305b217025d9c39b16520d4c19f87989763102c1a183748a5f14bc1e24baf816e036a5d6c24508d52eae1a5801480b70fcc02d4b05836a088410844a7817a03f20abc3b708a2159c253850f02ae0f441b644db867a2ca41db8b04897f08bc00c82410366136c29c84c5098e12fc26e81d30542095226dc22f00320a5c14d81d309b609523dcc29705360a743dc40558366090411780190aa611ac2378055098e07ba5d4c3a106a12dee1fa833d16f610425d3c3a1147d2e9616a825b04e52e8e1cd83c297430abc1884b2f81ee126c5974b9f882a2c841e1402f822600ba5cec34306b92e6e1db836a88cb119420a4b8987ee103a541ca8315692c2e03d8b8888ef0b545a5405b881e2c2c2a040058992131c2418477000a016a5ccc33f072a0d4a5cbc34306bd2e5619e835090730fcc227445d875608f2029c3a310710146029805108b92e4e1d4844a972309641394501961614025c6cb8d14dd2bbe1d480d915de05425c7c34306f12e36276850097170f8c1f380c6971305040cb4b8785ee0a12267c23f044208440e984c1099d2e1604d803700bd2e0e0e583e8970314ec28e838896ff147427c4b7d80c605da5bdc5430a1a0d4253ac2d9026e01cc53a4b79886a112a5bbc2ab09512dd619f835096e70bcc19a4b7187260bfc5b883cf079a1486290838896e30bfc1c98b1116e12c0e16d8b0291970d0c4654af587360ec419f8af507112dc616982ff056d2dbe1d7834107112db61d5812296d7077400a452f8a1214ba5b4c97710e2042c4c24b6789da0a3a5b2c2e31691232e1bf835c907303341ac4835919620e411088349197089411488ca82eb094c0ba4b1b96360caa258c4b116c713a41394b6185f208e25afc2d915712d761f98ab896b70a9c1424b598a8610425abc29510352d561fc8ab987d62ae25a9c53516a3151420a4b4f841e0ada5a6c2a11697096c13a4a79880a29e25a4c259052e09d25a3c20f071d2d16224809096870cfc1a94b418a76118c1e14b3f8a3a12b22b0c53b0a220d422a6ca89071511862b0845081830fe4060415988c2159a060c159081e03042a64b3d85fe0ae259dc46504e92ce6231853a966f2b0429a4aed95da09ca59ac3eb10352cce05e80e4818710fc06180c507d12cc61f480c503312cbe013812908f52cb61fd84509657004458c8a2d00992ca61cd8b08964f0cfc51f4b25947a10421abc33f06ad2c8e1e28b2188c6152258fc4e50a452c7655982b880eb026c01b80749637141c2aa4aa3803a2a8a58cc349162f102c1f44069808601a258ac38b1627068c0788194962313ec2b584f90a3a0ec41c48b0f8796113a586c3b707892c2e518844e8a0b10ec149850496130cf41a94b0784b20a4c13a4b0586da137c2854b0384b20a4c556827509ca159a580c2ef05092bfe01e807e95fb0ec42284afb850a0f8c1ae4af984c612a257bc26305092bd61a88af38a12148a578c42907ae0d7a577c3e506c52bb6274855495d7115c2254ae98a862ad2407c395101d14a603d852895cf138c2868351079e09ca15fc307057d2b761c98adc871b0e6429e84ff07192b962a1841495c70bec53e4ae183d60d8a56fc54515692b761d8838c95b7068c0cb4ad985da2b4a56bc4ff09a52b56281832895a701ec1644a6383d2298a568c34700292b3e274854b081d2b06272827489b7)) (q (ReplayFast.packedGroup 6 0xd5e1d8844e814f2b4c05380f30ee6012c39c40f387fa097c55f84f709f613bc2b58aad089e068c1d88b7d0e0229bc2ff40a795a616343a387590bee163c1fe829b067e0ec422785650ad6143454b850715a20e241958329021a03cc053825106ae11d426687fe8fdb0bfc3f640c582760312598c2ff06021872569c2ff18bd031607e8199018a2b4c61a8c8895ab2f3c5684ad393fa03f4009800f009609b2568c33f07152b0621a8b3101f927f603d87e5028229840bc8a568fcb01ec09d8c888fc7015c45847bf8682100c1d7879781be0db23b9c77304b628dc56084f68ee70a8414985f484e7083c0e88ba504e6139c038851d18460662363c6c70f2d1b9e06686b4820307445b1405b80b601ec09d8a6114ae040462a89fd08461162080c05b027601ec0cc831705da040416546e596061d4231ec2d504b62f8c1b14455971a0ca2228c1a301e2205a02dc451074e2f9c0f3805b08aa18f437387e30d8b0e7c3df463d80960ec41c9863d18fe1b4231ec3a705f231fc2ec86e5054614c631e8bea88a3016c362845508a21f5c63e86dc88a3016c025845507e611443db84130c651146228805b8a620e9c5f3845500961dcc02d86e10fb631943dfc3b718fd016e17f88090f7a18641db82a500b51dce1d38be70ee631943df8c7d0d9d1efe632813b053e10541d885430a92150454b84631462319c64f86de8ee70e9c0f382f915a618f610582328a63115402585310d921dcc370878b0c7a18b23b9c6c910121b543bc863d0c3114c602584550d9214c41d887730d9e1dc431e86128ee70a7c63f86c304a62e7a298c04b0a62115231ec2a5193514c617f880915a6083c5eb82a50c05115622a876108aa18f40f383a717ce305c3f586ef0fbe0bfc6278133076e14c45ee463d88aa1dcc3ef82ff00961efc3cd8c4d04a618f415087dd992a2b523b9c75900961d0c59e82a10526189222ac7730ea61dcc22a81e7074e2f9c60b86e318d61f7222ac77308aa094c39644558d6a0ec409d8c6102660f1c62f84548ee72d2c3b983a717ce2b4437487e518d704ec1cc83bd026631461e2852d192614aa568c3a703ce0e0c1ae834515a11dce5a584518d8a012c09d8c510da21dcc107845098a31cbc12d804b184e083c62883070e912d2e5a581e718aa0e9c22c8c178706305c1ae836500ee0d145234b4b96962b4c10787369697012c5a58c690e512d2e59e82a1052631c45694b3d82760b4c6358071167a13dc2728b4a98d731ac6444c9f82660f1264ec3010f89326e1298b2182662c8264cc3b118b531f61d88c7e88a30ec40998451078927f609d83a718fa01dc4fe835d06be0784523480985fe0b6c1f9829f101213dc2b38b3d14fa01c40d18bbc992f082c0e78232992b096c271827499272a5c5f6ca3118cd2b461d38bed0276066403b8a4715a1324627982b8991f0c045ee4c8d84a60f1a645cb6b06b9057e0af8194991306bc0cb4c6b8282102407e801318d52c5609986b688ab14b42958a971462113c22a83cb16291146296852b152e28c456e8b1308a12b0e26a8ac2990f0d0c1b04c2581e230925abc3f716ad320611283c6984f309c6404c8584b628e2641c3b10785320664082dd05a61dc2640c77305ae1ea263ecc7d14c20d7a58bc343162d3186630839707321b0a59ec25b16791b16640839707321b12640c793074a1b9a4fec347068a27f25dbc393176d31fe0998c5a82af0ffc0ab446588ca09da63ec3e5068e03f263dc2db05aa1d4a139c2d504e52fb65f689fc98d7003c1368c6a829305240ca416d80c605b263cc341075e0e2a63bc44506b931d60a481968bc3178414d86da93fb052400a807701f9248e63a89fd064e248a63ac3230642247a490c92113f60c945004149828e052400a4c73868e031a638c20f0c0905d616e817498df06f410b4c6d876220e2635c435028e0d1c1f44c69841e2b4a364c3930d912a9600e8aa498cf0d041de8b15165931961c9839f0dc1313e1c98c4e98c7318c1cb83990d95318e37783a50f35318637083a50f15317e1808746982f0d7460b836498bb095c1424c5b96462ad262cc3b70785315e1d38be698ab0e9c6164c5386020a6402d4c51949a0ada5ffc25f17fd2df62048141032a065c253807716f911461d8838907961142627c39f0ddd313616d82d30f5d312e1808a8498930b7c16e86788d930e741cf86c88dd70e7c1cd86ea988f0b7c169869497f70bfc5fd4c4588160d2c1f44c43860e0bfc3e5469f98861f6416c869e98870b4c16f869681fb03f40cc4c418cc20b4c3314c3f947a103a34dc2dd0d352d4e1f58b52987b03ec0924c3b987619ec16e869e98770b9416f8794986f30dc16e82df0ce930e661c872f05ca198a61cc2dd05be196a61bc78f05ca1a6256dca7d00e22b6a3d6c7ad05ae1dda54cca99165930d621a814108120fa2533ca6708292c961ca8b2516e930ce1d184d496c72dd4289cb630a2530c612d82590f8930be16a82e10f0d2bb61d081d115d930b621a8a44985707445734c29819a28fa613c2d505c20b6c3c24c25826a0662611c0f10ac513a6274851298430c042274c1f85c214ea406c80d0711307626f85409837145c1b54c19867a0fd451f4ad195a20d7a60bc3e514c13056205817295db0fbc5764bbf977e158a609cb1308a12f361768bcc9707) (ReplayFast.packedGroup 6 0x15a4286850f08c62f6a058c3b707ea0e4c3fd83410716316c124836d016204a2621c133073e316a5eac2f117a9136e1fd84da946f0e5451b4a7d85da29f2568c39515a12dd61ca8b7495c30e9c570480b85ba202a595c3a918852bde1748af69543004c5954055803a0152028c01d00a1156e0a38194846f00745504097812e156a002c01d000908d611b8449046930ce1f68c3299470b5c29a4ca181920d6264ec16107d1123e03a828d091e12045c24c9b88160de2621c34701aa0d7a3eccc43193a1f6264ac01500ee31d25d6c01917592b6e17f8ada963304e458c411781ea045a2f0c5e10dd1324e35882db0d6d324616d82dd0e5131fe2258a8d012131f60a789e6805b00640164c71837a0052562cac508f131ae031817298bf0bb462f4c619372279422689e898bf09ac03c8c5d842e0b32626c047148d30d62058c0307d101160b9804507d1278e4f189de98530d7c611c345068e305e0238014981304f409f80149807050c0a280148f531c8c0d28702857b0af43d449e393c611344db4bd78c3a2f5a5fdc0d9024d1ea63cf83070f512cc65988629060e187a5fcc715034a1bd25f5c2f315d500fe01f804107d11c461f9871097cf0be43f74bdf873a2ae256fcadf107118765ef829517be0a8c2fa46138c260a54151861c979f0ec45354bab860e2d42536c3f316491b3602d80f305222eac0798a6d0f4a1b32536c0c500b61b341d883f305e62ad45928543039e2a5c53646cd979e1b3407947a58f4a0a54151862497bf1ce414e85f28c27184c14e879c8d9b0a4402d86cd17af1d143a882970c011b3622b8a808ba7174c14a82a30ba9174e366829d0ba51e963d2829d0c312f3e07982910276016c1998c8900f60c625d5c2f303ca2d2c222823c96970bcc19c4ac1860e31b21c7c0f1071d29f603d82cc871f082c1c74a6d946e082c11a4a37867e0e22079c04b01e51b9618386e49467015c45a40f3827603ca406c2d505c21e2a139c40b06ed03ce06280f304e6203451b82d50eb20ec451984150346150c5a58194946f28dc3ac841504b62b6c183874e946f2cf435a83f304b628da51ec0c917c528e612d82590e8d20363a1833f147228f43678bd707621054158880c947b0fcc51e4a6187622c8c20a4a39967a1ac2372c25f14d909ce0798a3904e629f437286ef85c21cd2139ca7d0e8503ce09d80f2821314345ef40f382121b1c377874501e61d6c39b82730edd03ce3b7807b19121d140cc80f1032e068c530815102c22b0412b83b101e62b5417083fd0f051bbe02d82f3086a0eb45754109979e042236dcc910a790a3e1fe828f089d04263b786ef0e8a28e43ad82d5076204241fe8baa8213042436d4be382f60542388c3fd07fe1c425dfc407177d2f3e02d8b7f85e62dfa5dfc457055a2a1a5d5c307163a113c03885651696066258ec3fd060e097c58e844e96ff115c1568338947301ec53847c784b6097c3d346d18c620a743e344fd96fe28e202dc6d100b613f25d2c39918f9029e14c80a680b704ec02d40a7854a188202dc04b0da2016c0538b8d85b61cfa053c05b0da2029c5c6873f10121d525c6c0a70da2016c3a582990dca1cfa40dc3eb10351b4609d86d096fb0d245d546d5988a0052368c04b0daa1b443b04b6380f6065a368c0a707e61b545b18b430da20a8c2ec4b63814e1b545b183f3081e150c2718a3d08ee1b425b1c0a714fa0fcc36a8b6296e30c1c36c4b67860e2b6a5b1ca3d0db929f61f9807b05da065c0cc81a301e229f2278c1cf18b9029e02580a6851f13c41474b5195be31b256dc5430a8213d45188adb05712d2e0788a9715a128f61ca80cd14792d0e19f839518512cee6048352964f2ab45a8856694fb103c2a18541152e28c42b18a7d04160bec165477396ce150236ac04b014e1dcc36a49fd872a28f23b9c2db053e1b941f987728dcb0fcc03d81970346103c2a1854109c628c413a8b3b14f91b563a186e50daa029c4fe82a50ba60fcc0668b2693fb1cec17f8bd68dcb029c3a1807b033203c40cb81a307e61b9417d8a828dcb0bb403d82cb13fa082c5df40a780b6029c3b480a70dca1d8a59ec3b102111b9659e80a70d7e029c372876f014e1d6c05386ef1696139c28880cd16851b96053807b177a068c37246ef87460e543774b4b960a180259ec0a70e892cee17d825715b12af655e8254965f03242c640f38276066407880f2821b2cec20a410987460fb408484d50a7a300c29684ff078a041c5684109821214b42868a97168604345684b1f97f22b42094c129165d1b561d183950da928f62078a3d16852c3e15182950c3d28de59d840e93fb0a94308477385b60a7c207854309c61fe413a825b0e8d16360bd8a5689fb016c3ae44f783461632053c0a709ee1d82187c03309fa0c3a375c179070210ba2c6c3fd04be0c1c58e84528a030c1c3bf44f7809627f405387530e921cf42fc82d507fa0c1c1d8844f06af15942718b4882232c3c1c540a780b603140534109867e0f14084811116e22b42079cb1f15a103161c986ea814f029c02d89fd018a01c45fd874b01e61d52053c0c500e227f4053835689df0ff41d8850106550d5e3f686b301e61ad2053c0c500e227f405382db05a6012c39d40a795a60fb405384d50a7a159427984ef01e628dc3a783cd06ad13be3a3875907fa))) (q (q (ReplayFast.packedGroup 6 0x34aa0b3ca911256059c4638a9f1171059e0b4803b02ce05ac40c82c092572a440d1892b0076059c0b58ac5058124ae0a788b8909b102c547480783f624ac4978241040624cc40380b5152224340a9884d151e008c2058d2b006a00ec01e889311ce0a2c04d8937025a2aaa695c14d19ad24f62058bb10686071403141078822150c54b8b23020e0e2a49cc37f1761214629c855d8aba154a085c93910a2042c49e422d845a08841c4489f803a007c44f477b8ef60b8c170867a9a53098c135804c993b300c64e4859804e008c42c44e985c2074427488529a4f0a1c14488be9a4b22441f18ae09a470fb41cd80f69a430dfc5cb4c8b9656322a32ac655034a194a4dfc3c1137d31d663a82e305b6198a68fc39b072618da68eca850ec1346e03f82cc815b024c0564c2b874230aa02ec06b00b930861fe8c208abf084c2af4cb9872632e208bc399022d2d3e16b8b4e996b0e6c65a46cd869e1b32079c34f01e514e6120853894f70eac53d4bd588ae2f52529c2e914a520fe011883e96af0fbc5ab44b187de12c256ac39515a904061ca81008dcb0ff43724b21873e2c8254ec2dd15392c7e1ca8b1e988b050c622409f803a027c23d4d19832600f4043400b807a023c0054d1785e208ce1d381e704653456102845c950b17fc054866881c70b740e8829f01c529961528a6515090cbe16e832e985b016c1d58c2c9a270d3c1c24d1186020694521415980ae0562687c3f7053e0b6c207854309c6333a686c2ab15f105660d2813702b1217e1ce885e818f03840634d0b876e2f6c5ee4a79826e29e259bc3ef166d3426286833b06a11dce3b9840e8db70b6403986da96472c8c2084c2b85c230aa374c3ef0dd1341e0e788ca9a0b0eac5bc4403867a100a681c19f073e14d2519c29d1465340621982630a6529861c98a608fd70ec41db87ea99ff0edc31d4cfd85d60e9c10981e1047512860cf802b05ca128408d452f826614ba084c39b076204245ba42bb85ae0aea537c30114dd33ee05e8cf9835e205a67bc1790aa133d60a883db085913f610784fd071133ce09b853699e30a645c44cb783ce32da677c63f03361952676c19f0d6d1ab60cf819d0d5933ae41a88c899d3003c0264ce7808e2df2672c23d05d6338e10e823495a30ec45684ce181ea31e259fc38b167e062a66fc1390dab2c6436a4cdd9526036461e4b0f807a0202493c84d0452249a4d6c00f01b514be1cf83b70a5e2f0a432ca9306c1217e12983c290a707445d447b9888e08f23d3c2e5073a14d20c4c9bd12ee062447746e985c62cda365c6e904a61b2a3cfc7b90f4e0a8c152879e821f043c4328853020e217a3d3c7b90f961ee415087a68c6b0f044d64615876e2c72308c6110c6a186c14986268c23184458786148c230a7c3084cdb8c06182414f860e99b3010c0b842bb841e293415d4c79872631e261ec3a906c52d9e082805a96c3097c5b344f78332065403884f68183069409b8057053a0302522c45914892b2e0698c3c92eb0eac5b044738486028c239493b8bc606942f24525856a2b2a087c52512ea043c49f45258226042c49d42c1816a335a005c2c101010016120809500d60a2c0028007001500160358095051600120f7c2410a49001600281ee837306e40f84cd7837e005266ac6fd034a1c72669c6a7034a1aa2551c6fb034a1c6a02ec09505160172005caa3000a002c0f74cd185c60b943bb432f84a60cba667c259052a09d25c0c3ed170133361d58a448573097c15c40ad811602b2665c3a706b933261cb82e509a9157e008826900fe157a63ac73d05be197261fcc3f16e92bd611e8239039e082c57a4c4198820b7c16c8752988f311c0a4c0fb0291311e00a807d18e91f5e623869d05b21f5a663c393166933160cf82df09a9330e0e88b748f2f0e6c1e2418383060ae2261c4c30979100e201879692bb257445c8155137933060668b9880c700fc00a404582e6011403141658192295a08bc19b022d038e5738ab6817f0fa41bd80bf02ca038a65fc13d02a132f61d480d9172d32ee1d4835e91230bd40f58284813b026c049809d112129a61fb82fd14d12b1656281bd08f12d3e12f8b4e99730ec41c54cb7874e0d9265ac3b707f629aa659c213039932c638f81a50dfd25064a0898501d62572657c3ef05c61352637c2af0101091e0dc824703e120fe0138025107d2d661d4835c9247115c19c49219246248205ec0bd01c52ca60e181f8964f17d4054865e9637072c1668c6f06c1093e12782450651056e00e801f02b52ba61e187ff146d0c0e1dc8303089d2aa615182e31669207e16f8b1a89330a64593447d85c609ea086c259052a04320e5c3e3059a072c10b436b87622c9451b8221078505be09c816e85670bd411e4249945a0a12111c1a301ba05ba108cb9b15522ca207bc19d09a902c61d883f307d60d0455a8a3515be316c62185430a92028c0988a970a2e118c40f87fb07160dac1b68c59049200840dc80df08fa02c405984d103022d6457482b304460842059c1870166126407b4ca5867e144428e8ca506a529ee2198a7a97c32f841c44cad88ae0ab42144aad92b605544dc415987fa05645564cab80f60f9c0cb4ca985ba13524d9c9bf06d226ca2dbc2dd0b6d329e0398abe94ab29545d44ca595a20324078812097b70cf41cd85650ace) (ReplayFast.packedGroup 6 0x199416a81c90ea90d9606c8364807f00fc02647778eee1e4417087b490f70ea45fd4345868a21ea442c3a9191521f635a819f0cc121ee1a3881c8cef0b8433b4873872e083c608486b8d72066c38e477785b60b743bb48698d76066c38f481f8152067c40f486783462b8a430c3a11951216e677819d033e1aa2428c01301b52136172877490870b843d9483d84c60ba468d803d059920de16b867e906b10cc13183e890632ff4563482786922072411c14119b2065a250c3a50941207602480148dd30964374481985c60b5434941778282065c0218176900f0b7416d8774900b024c66f47fd95fa1d9a3cfc03b02e511462a08a310a862a5c568845115f919b601e804c8ca328b40ef46358762217a308c459185915860cf8c328abb0bfc2db4559876212322abc39b16b9154e1f685608a4b0b7c55c45158892049a289c9d110e227ac4f088b908fe2722114c2290a26089411088668a27270c1178868845321ac4ea82291389132e17e832c89930b4c53444c5952e1462251c0a91265124e68286cc836b06d41e143cd81922e62071c2e103a2038c1e583cd0a262ea2247cc2b156d120e1518482806300c45cc448d87363292018c0310a2912160648cf6809f083c027448398562b92240ccab14f9119e5e68ad901f6024a0efc1df08cd11fe146885084e70384139446d8366074a235c259166d0da64e6895b06d227a21d7c3a119450ade11082b68623143465042c1852e2e4210ac2af04290a2e02b888e849b08fc4624247839e2bda116c3ab024d038e1d080e283eb0e8419e8a5483e72ab445a41c982762d8a0b4c2ef0661059e16c80f6822f08fc46140b585be2cd2056c19b033a1942050c1e7199501d61c181e9055610a4222844715f5017e1d7805d845a0f0a02cc3d707b20aac531404f96ea2bcc51b40358d220c1c34540318946045a010c55d03dd001e0128aa4800b053c5488a8f0816054c01a8007009e001405a805903fe0e041bf836f0cae05340b881b9006202fc0318a2d039206c4550808900420c64199402186ce0c44145805d023a0b044ee898100420f045124021814227a401089cc80bb08d40918abb02fa064c02e805f015a00a403a8a21142200860968020815b283450c848f11e501d603a8247048901d6262848d00ea0f0447d405f9332264c4d4899f134a23ac110852480b300d4003804f000a02b41044035816a00145488a8f040e05340a781fd08160164003846b0cae04141b38035013a017c1ba8349042e059c1e0816908e225ec2a9886082d3132c4ce82471341059e00e897f025a245c4ea89c508fe21aa02fc0b5000a081c547814f1522102c01a814d03fa01642358657013a04141b383750692085c4ed89d3048e131423689cb0ab221ca01ac00515222a3c103814f03fa102c003836702a6059c02f89d306ea0d245be803502d2339410b4169862e276c0fa89ec80bf02d40028a91151e081c0a6814f03fa102c02c800708d6195c0b3810506ce054c1ba834916fa05a46728217006a017c18b81f3138212041e0897c83e70a3431a89de80bf09340f984c909062e1402f809511cd09364e08481049a11c42428553170a210a240c01d132e21ec5058929025a11fe12580950aad093612682af062a017402f847f08da154c43e424d89a21ffc1e0899482cf02d45488a8f040e05340a781fd08160164003804f02e211ac32b811d02ce06640d641f3849a07ca235c207127910be493892c86e71d44183875a8583009c011802910b50a2e3cf861084d70a2c144899a848b284450b83c1133108fe11f828d051227d211fc9f705162802010c021049a2a9a0f8c25f0e7506e621983e9012709ac1348014800f2b345488a8f081600140038381027205e40b8842f08562a6c0fe81ad088a232c32b81050246064c1ba8349012505ae1fb8ab8800f053c003403188821ff4091400795222a3c2058367000a02d40188167040e07fc1bf836f0cae041409c8171007a2a3405f8015145a06c455082690392022468a8d1902461114418831916e6001a0b3ca9102722a44547840b02e2059c0b4c03d16f9059e54d8a91151e102c05a806303ee0dd2018c0ad15222a3c2058367000a24e432b8105027205c454d809303620d2458c8aa106ea09940e4808908ba024410382f31062001e003883519d608bc46a4007806205a446b800702cd05a63cf8cda82cf11bc23884c7097207c412a88d1064e2232049ca91151e102c05a806306de233c46d88b1107a224c44488e311a6059c00c8093048a04b42354167843e20d410b88c9045e20da056ca91151e102c05a837303ee300c0b88a9b00c502761d58a4e800b0814002405d809e025404e80a111c901661ee8374806f19b433d866f176a2d5a003c241048a08fc5074005840607ec4038167006e001c0028a1f14260a2c01e88f7110a022c02385c2800f01ac63e4005806e00f401a880702ce02545488153040607ec02c84810926001450a88f1064e02b443e4005806a02540a98059090a132c01e80b5048203941b381f303e20a2c0038005144e04b44d5403782ce2a440a98807040607ec05a8c7100ba10d4219882710462074043806b048203941b3803680bb05a45484037806e1324241805d100a23e201bc1f303720a2c50d4005812a09040028237006e23e20b4c0b5109a)) (q (ReplayFast.packedGroup 6 0x293c064876106a60f3c4e8400d819600345d286a68197032c006840d02f60fac32984150726150c286815b14ae05444ce86f116a633240b386f30df2157c44688c882b7032406c8b990df9032e006840d02f6105406585430dfa138c0258aef138a1bd40e781e111b609ea065c33f072a105459d85430192143454b804b16ea1bd40e784e90f6d0036065800d02b5059606c8344819700341fc840f0a9612245d286b300ae01b2032c0a90d6d0036032800d081a05ec06580d90a8d032e06c8aef03c60542032c0650196056e5d285ce819f07ac57b4065801a0fe420785490a2e10340bd80cb0f7e01941bf8067130a22e409980570d6501963a686bb00ae271409980651145032e006840d02f62bbc0ee89c480a304cc359400d801a033c02883f9081e150c27186650e7e0b8c4734051819e032c02840cf819e0fe420785430a1a2e64064800d081a05ec2a340cf819e0fe42078543067e1514206817b07d61792067c05107f2103c2a1850d16ea073c5cc80c9067e10340bd83eb14ae033c206817b11e21c5a067c0b519e5003602883f9081e1504518800d0bf60e4c06580cf03921a52067c3f9081e150c271843b11cd032e2fd840d02f623c43a5400d87f2103c2a1850d0a8210340bd83eb072a2e6406480cb0096054400685f3026a09c426a40cb87f2103c2a1850d173203241ca8541081a05ec1f5804b0b1a054409a800d09aa09c438a80c10e7100361fc840f0a8614345cc80c9081a05ec025858d02a204d42a485170f7e032c09e83e507b60f9c1fc840f0a860fac19f85370a8212940ad850d17322dd400d81cf152e003438a8741182e07dc0e6820b0ac60604545837a816b095c515405187f2103c2a1850d081a05ec12d80511a3e16f42fd80b5173205944cd4051881a05ec12d805113ee2474103891880a310340bd825b07f2103c2a1850d173203242a3840d02f6096c1fc840f0a8614345cc80cf01962a5c4078b75067e0144206817b0a1a2e640648a57072a0fac26a8c391882157c4468be280a309bc0648a5707f2103c2a584890a8212942a484630a860fac4cb8151026a056c29b81b700a2074c25e899504c2116a028c85f076a0ecc028806c84b710340bd83f900960974062805b04b6210c435425b80960fe420785490a2e150c28683eb067e2e645a180c9091e1ac435488d50f7e33cc35d825b04d21b9a12ec04b07f2103c12e875d0e7e27342688730939b1d7420689cd04b6284c3aa44d187f2103c2a484630c690976206804b07f2103c2a084a50a862a5c28683eb067e2e6406589fd0192033c5f1813502b614dc0068a170e79003620785430a1a2dd40db8a97101e152423184e308ee097400684d10762274a50bc54908c618d43944a1588ba31c44ba448f819a1ac424786ae8f6f0e3c37947798ef20b743db4a1388b229ea508c6b10e82338438a486b90d62ae2507c6af03361c4a05ac0b50bf127f61ca89fc941b0ea461448f395de073c47949fd93fa0cfc61f8a0b8192073c1c745e5809616f42868b99072a2dd406481cf14ae266c2f2853519e60b7c12b8a2b0bf128261cc8cc4940f28b407d8b8a909b1b241a2c34515c119c642686709403012466e49f7969a1d72071c29f01c5124e17c849293d30fec68544c985321322058c393016109ce1a5827293b70e6c5ca4059870601624eac01118bd274e1cd8ae893a30b6c5fa49cd85b629624e5c39317c113f61cb84fc8a7f090429f40b3825e02ca080c2e10201271662688d4871f1fc41c78be693871ac40cd87149383267c14e89a18b7a067c2e7499f8d66067c32f499d8de20674329499b8b7a06742f249978cc6067438d499597761c5a4bfc7610cd217fc3a7830114c925f635e819b0e4125ee358819f0cb9256e32d819f0d5d24f635e819f0cd124e6389819d0cb524b6390819d0cd124ae0ec8a4e9253013401e8c88924f183417285ca922f281c4c983c11411245610b883c92272ad42ac854891f723dc515427187d60cfc592827108bd1e762288ab48cfb19f416c879c91f30b642eb469385a60b7c349488b91161f820e4cbd10346072439f47fd85c6197a0f8c1f10e711a5666a87fc8cf323e434a82d70cf123e616c82e50f151a76624869d05ca1e4a47bc1db103923ce21d8ace91e30a9c0308a328da31b4438e48eb981e0fa2473c74b199e1cfa435c05b10d51b460ce8664814f029c36848c587623082445c2df0d410d2634682e50f0109a61a481f703b209a465948898092099452340658022019236dc25f060e1b6a3c3c88905ca1e1a01bcbb5006e0b9416c8770909b0b4c339467791ce334433b4837906e1a141708678906f0b8c1728778806f10ec5da8837006d212e2e482e50c1511fe48d89171096244c48a847f11151dd6617877505ae1eaa421cb8d0eb9201e462884c8f1f201c421878e909b213434048e799a21a0a3c8c7910cc92396333819f0d75238e0cd871a91b70b84379470b91b61c1c170870a91b70b7416d870491af066c2e748d598120542469cd0f0e2d2346378819b0d4d233e60682e305c2196a464c65305c61bd2462c2e305c219d2393cd0f0cbd17a6393829d0bd11a76624869c916b1cc417286648d370b9434d454f8756153a0f1c1e3111b04f440e48898d260b5c33a4791833e1ae23c3c2d90f0d07261f98aa916a6) (q (ReplayFast.packedGroup 6 0x178423284150a86138c0ee820104f611dc13b82e104ae096464e8b0b0ef9080601f805b05e610542a08a311846012c34383f3089e0bec19a8333088a08041af446582b6017e02f899d03ce11942e982950546073c006813900be34842208b1704ae2ad42a184e304f20b8430245d3807e012c23286cf0ba511960e7803f001a04e4025805f0fee119412b8b17088234823fbc6b10d9f2e943a1405f807e012c367861d00bd1b3e61185e080bf1b3c02f82e10d5e1f261f987c9174a2f6202fc6c9082a15242318543152e138c13d827516a60f3c4be8a0f00be21a23c4c78901622032367c4150a862a5c367403f8fee0d0c006840b109a00fc69047f78fee21340068ce9027219b407e415f9666057a3fbc84d0c3a272c42689c5074e1fdc20a8543152e216c5ae82d10d9e0b8c46d86668fef21344e589c5082a150c271840d0bc20f745db84770fee31924e5c84d0c3a21340f389c590b625d43648b528fef0e4436482eb149e1fda426c1e9109a26761bf8c86909b21344cbc8e5016224f2426c34503d221345ae829f04c628ac61c403f888200fa4c0c29b189525d633b80b1106d1dce1fb877292532a4c0dc45e1874e2f4a2eac5d50bc107b60df81ec8f930e7c3e449198276078a0c2c4f5152e13546428185148123e609986be8ff71fec34b82d70cf51fee17282d90f191b661bf8cbc8bd31b642f4468b8f9a2d9431b44c58ff613143df40e781ce2f0465f425d84ba0a9434541f583a207d236cc2a50532179a345c29d0d15175636c82a50532175236cc5d9053a1b623e4c13316451a4e3e4829d0c650dee349837a91e719ac0ce872291e30e4c583423b970608ea475cc3104f1238e1f7873e8ca3194440e47ad840a0a12111c2110446136a3c4c7ad05aa0b843c4477987961de246dc5310cd11b3e50887428c87190c17182d90d9d190e32182d50c8d232638d82db0e29228e1d083a30d5d1ede3db86be911b2c3c07e47ab8c021eac33542b383ca0aca429c1d117de214a444c0691911002e0058c8890d70b84576481994be33e23fec2d505c61a223f3c6f3034a1c4a3e9c19b0e451a1e1d88a768ba31bdc0d2871686ab0cf41aa44bd8ba21ec416c868685870b0c25e47d1888e10b23dbc19f0cd51eae05487628f2728b447d478580d622ca3bfc2df0f091de61f68c008e431f9c18087d08ddf1fac4f645c18b820b8c16a85c485930c5c16446e78fd61f6451446ad853a0a943bf4691934e25b4075894e8cb323540698c1688f3110c219844108f22b1434840ad815a1ab432c46db833e2d72360c0cd0941189e31383070c5d1a664f089c9045e21c218cc2e706311a560ce86da8d2308f410c467380220132337c14b11d517961d88a208bb7289c4d583c1143d00c6066803085830ff457e856509c60b022e8c2e305aa1a5a2e1c3b713dd16ee18089e88ac73074208455f8efa0b64337454785ba0b5c172869089e3190c17286c089a3134417282d70c8d134632082d90d850a7e14f872d05b2196a25ec65d05b21cea252c7fd0e71123e2868a9716ea325c51b445f90321eac16c868088b7098c05a81bd05990fe616c82d70ce50f961168b6d08ba25d405b81bd18e232545fb43c98e5e074439e43b58762272a127c77905c20b6c3c940ab8a1a138c1a883cf04f10266129839d10be0cbc2db83c9049e04b404c80aa85870b8c16143b3867e2c945058b98853f0b9416b866083c3270c14f81b6806f10dc01b413f87ca04fc09e836303c200521bdc7d305b21a62161c2d50cc1098606c8aef02a2077460441f1947207c212dc33f06a213c422f4147828e03ec0f1cb0f0331074e1618318836f238c35b40cb96d630f205ac26318b9003605a85ff001a0a743a780b5816a032c2f1416787262d72065c00d053a1bdc05ac0b502cd03066928889112102d602580cb018202d41fc800d0b9e16f44d08399052207a457b8b5f0bed032e00680b50182012c4e083f90822150c286829101960e645aa81b703a603245cc85fa83a7003414884a907ce10345f141b7882215142a183eb10962c940e78af7036e332416c8606836f171465185be81970fe4208854307d616ec2ed8cc9072a17445aa8af911f10306060800d053a02d414883f907d61acc0f48af70e8e10442a2804b0cbe0b6468140b5836e074c05a81e307f210342de85f301960b8c4cd83931571013e0e8804e83c706dc0e980b507f217cc2fd83950b7a0b8c2088ab908a2266a05ac40d03c6074c2fd833f072a096c1fc840d0169096e0e9825b001909762e382990b85096e2fc82990be9074e0e9816683c7036450081e317c502d605a8a3f026a28f20e9c1c90183074c006829d07f21d2c1ca80b5026e103438b80c10e95074e00682a5053a1d220e4c1e9140106de02581678c3a00320adc40d0b19032e06c858c81830cfc5978a3e816b10442a183eb067e2c9429b81cf016900360068701001a17fc00680c1019604ec494800d019610340bd874f11e225fa065c00d01961af4206817b026626041038984819700341fc840f0a86138c206817b0196056c0258aef138a1d0c0e781e10dde09ea0adc7670736012c3a18b5d05aa1d643f280c18e4203043a740cb87f20034206817b01961d9c02588f30e85032e21d8439001a0fe420785430a1a012c3a18c2b15ce1cd40e783ab045a) (ReplayFast.packedGroup 6 0x27cc43c89ff0f7220144a587b512d2044c0fe816313f2231c098805484071ee4102820307c60de44a580eb0f692016075894a8f6b1ed44b447b9829e0de21f1c7b9159a0f8a3dcc20713211e1622287b889d3058c42a447986f200840bd43e3931a01ac452437987c60de2010c02108f20de6566837888f300841f1c20713790de63c289b8804313a41b38407100a00141c08479101a07f44fc8b8f06f200841f181050a652036501806b159a231a402c4e9070213a41b388791296264408980eb12d21ed401081fd13f11ed650187b500d6058c463402190f2080c4ff802113e51fde4b4894b01d6264225fc947128a213c4a184bf12911f760bc806289d305e42748427029e252c4c880eb01d225a2333c66701521d7a274c7dd02f2053c03080e90f6a07fc10284e9131a2524075896689d301ac274824501d622623eec17907021ed6501806b00c2231a3d9c05b01fd1e8e0e881088f430b5c4394693833e1a4a30bcc210aca138c3fc45e585b60d5c610451187de307a274c06b00c2225211fc23f135109ae09985ce847f09ac45782871151018e213842307060e040a5814f00c607fc102823e883b04cc3584245883a22a4455882f097e229a11fc0e9191219b403d8b4b062630b411f8b310bea14442fd85f9052627a430b423f984e0c4c274823f0a220af45a484eb091601b414682448a2325444d480eb12dd08fe14d82970f6a08fc3d944e98e9213a4395441d80d61072274c4e90542245c0e882530bca1f32274c7a30f4208fe15e89e880c7018c030842708460e0c1c081ab03fe08145a58317047e24ec3ee423f835608fc6588cd50ba22fe4551833d05261fe427484e709d614442458bc300da334c02b8ccd0de508fe4908749047e22fc4618833118212fc45e424d9a4e09323d6ccb119aa2fe419e87ac883b242c4248907097e2422031cce90ce610741c18381069a018a3eec9210bf11eb627487e68017002c199479f88ae28ea3cec2070f591bbe18987d90ddd10ae1be842a8f3324bc49b83c112191e2606c85508f0304e420480e5009219042a840c781f6031a115c2ff04550d1e1d4834701aa0d8a3bfc2ff0fb91de640d8c5305320efc53346e981e231e2367c40908ae10aa154c40905511b061d381e7149d1a8e1a0854c8d3729cc23b452185f6148233ac39f076e19d2349c39f0ceb2ce464f467187260e7c35e466f870a23e4337403b881600ea337c7eb1361195e1f688608553115c154464799ce0f9e06981b8808b038402240e582720f9c07280d30aa1177e42f872887cf04e42ef83e68c832a3c63545df82721544023865718d50f9e67480e581ca0b263cf8c6a82e32b340b8404588120f8c1f380448087010c16441f587da0b840fa455b87da0e6c20045478e8a0b6c3b1440188020edc2a344b184b21004258454786022b0a164c2e905910fe62a383f88593098c164445b82822d821fcc45b07f21dfa01dcc15007631aa261cc7b0bbd11b63a182db0ec10dc6261846c86df10cc40240bf81f6156a020c40b027201345288041182a05c41b8836f153602fa0b9ca8f02e5123e1d8848e8c170b8439e45e184461dda2efc73b05a61cf22e9c3b115fa123c2b242f185e20dae1538338820f0fcc1d8810686ab0d5416982d90c910d5636e82df0c8d091e0e7835484570c043444227807e089c398816b82d600fc113839d08761b441f984110a8228c42a18a9709c6003409d84350e961d9c4738b6118ce01243aa87651a52337a0b5c03f044e0e7445a816b0e95089e1158227076a24e2115c22b12fe19041b5422b86d6089c006813904560a9c1778793048e03ec09084450671091e21d89a1127a27044cf8a2f067e2d84605824710f90dae11384391336265451783f70a86152454b846306d624b2115c227081a10e45eb84150456150c2a4833f0a1a2a5c231831f16e908ae3a184830bfd089e113839b18722d72113c22b044e0ed61f98ab508a21cd2115c39b04562d74337829e845708ac01f8bb88457233c5ae42278c16003409c83a10456174c2a383f3156a10cc1318543152e1a745928049044e1b545b7869a8457003430581390ba6177c33c85e1067e073c113822b0769177e17283a104c6177c0e78a2a8cdf0a9c0a1464187e61e72305c8cf0ba5178653686788bbf2dec53686a3156a102c2a18d0910690ed61538af7076a19e22eec2e504f5174e1d08b5c89e304cc360446589e20b84171864088b7151c338434b85d2116a05ac2e90169031e1a580c687f30b4c1fc41df81b2283203ac26503bd016602c8074820f0e640834175873a05d2224c3fd1a210d8614b86e881370d2c41340078136001a1afc13309410cd63498299054a18920dac1b5146d0c7e1d8805c84f71de455c42778c1619d44c0878084e710cc1318c3480fb0ba403e845a837b0e4c64c4143907a2bdc0de8914818f050c063420183d226720adc31f0785017e5998120807f21ec01f8c2302b60d841bf803f0096017c611815b06c6111422483a704e608041518277174a33fc62142778bba02c42ef427394ae04ec2068be3082a150c271820104e60b843c48b0b03462f945e8879884e711dc21a866f199e058458587468403016c3438adf05f60cd20adc05f007e0804023837f16d609cc0ad4201807e012c30e81cf007e017c52b8c23086a))))) (q (q (q (ReplayFast.packedGroup 6 0xec44628ac30aca15ac1f684f50a0e329c4c0862a84ef080c06783e10ece1d641f686948407067416f830107fa080c1f6839b09722b0c28183b1130217fa101c0cf033a080c3b382df06020ff41c983b111c62b0a101c0cf033a080c13b87e9118a15ac28389810c7109de6868276819f09dc0ce82df019e01641df83b7191e15ac28389810c2e18641db830106360e4c2368400877f315c0ce82df06020c6c1df8c210aca15ac28389810c760e4c26a846d862e20aa1dfcc5706530ec45ec40cf84ee315c0ce82030eda0edc30b8c57033a080c3b68c8f0ad6141c4c0856509ea329c317861b000e033a13bc277033a0b7c39884b90a0626042f8427784ee1ccc1df832900b21ca21dfc19d04060b7c307879b015211c2194c19d05be0c041fe8293097e140c2b28329089e0efc23644bf89c632bc5c883911a0d080e16f820284ef323c2b3856b0a8a141c67889810c1e0edc16f819d0ab6323c2b585070c2e2604301808900b209da22ac29b08a912ee2038a8689730fb428f44a98706077a186c2ef025323dc12440af897217ac2548541146215242318543152e14342f385ef0ade17b419f83b118da2e64568879706160c3408380af025112e62f784b90bda12a42a484630762075225cc1130b9912a655a85ee81570e8417081d10155050e13184a90285110606c8cf681cb0e4c55a83f3076206f45ae85490a4a28d456f812b05ca118c07283c287bf05e41ef42b785ae097c1838cb517ba159428684f5056e276a1fac1790f010c7e62b8218827f0e9c09f425b872a096a0afc393063d05760ae815e87a70b8442943b3872a0eca1afc51d17d90aa655a854908c60edc51a8be901323164292835e81cb090c1e9404182f20aa4367804101c90d7e051824302562922197ca4d169d0a661cb8b4683bb07744654183956a150c27a818316b909a65c08b410442154a118c1e50f0a0bc20b5c0e707e9055e1be8cbc81330edc62d4007800e0aac300408d843e05aa003c2a7000e18cc148861f171215045188543152e0fdc2bc85771582110463683b114c22bf4314824305f604ac52984730416136451b8255043e0a62003c29107e6023420785411462001c04c88c5191e183462b863a813307a414886050c4a0bd41d38c570a62188a003c2910132001c2b8862507e6103c2a08a31060615242318543152e14345cc8ad118da298457e8157167a331c0578181060a04a2003c29107e6103c2a08a31011a231464780070866098c306863b001a09a4622881c800f0a441f9840f0a8228c462983bb118a150c27a800d02a6001c316409985220fcc2078541146218844628636811b0a9c148825305ba0e741f9840f16a6299c2a185490a960bec59883010976118c2838a530ae615c4197820b0462023404c429987d60a9c304863103d200fc0648a01009617641af85c684a310d4575805a800f0a642648abf05fa097c12880070ee512063528697041e19ea0f7c8ef03de247223cc2f907562bd2238c29b060213ba236c29308d5119e3c9801301a62352220c39307622e7a1fac0df02b50f861cd876686db0fd42b1836c87bf1e243c08551027200ee002803a87bb1ea448843cb8df21efc3ac43c997f20a8449d437182a600321b7c539003208bc1b842db845e2af401641cb80ae194a0adc95f12b20f044ab40ff87da0e6c29e409381261f9203ccc7500f2041402d88c901fe04dc63a8079020a016c23683dd02b503fe0e58c7500f2041402d88c918ea01e4082805b026611b407a81bd01fe151a127c179130903fe0bc80ff12e5062e5f98ce0808b10240bc8139008a15420adc0f5076210dc21d818b167e12bc1e5815a806304cc018415b8ada2bf20abc4370762056c63640939616068c54182fb08cd01e604980791926130c21983ab148a31d203cc079192501163208179027210cc36a804506dd01e6261887b1086093c63a807902ae1f941d582d107ba0ffc2e9846c849f31d403c815703971bd416d86fa82af011c219840919ee04e40bc80d319ae19641098be681273244305872e80f331d41e4878f075201e43858093173a1ddc06f815703460f74240824f04161312049c3c90f1e072c5b589d518e901e61e4878f05a231d409c84090396024c03c892883970e0c59540938812024c06a81cb0371024e1c18b2b01262c6a1e4c3c9081231d467b813902f20f7c06485e087bf102467b81390c8d0f263858c750fca0f741ff83df0aca1434648824f07922dd21efcafd049d0f760d288c886b7291c01f40e5881205e4072423d8cce17f20f3c3dd03ce036465d41e788860ea40f3835b0479079e1f083dd07aa0f7c0f3824c824b0ea406c812487a711cc1e941b394e200f40d98b6c88570fb427843e387262f3a126c36308820fa208bc24d022d0de621b843904070c043bc41ef811621c20eac39f193d06ce07d8a1482ef097c183851a82c7101c215411381b200fa02ac14102be05da017c3a3193d008609986b8802f01541018379040e07fc00b814f097d005e1f180eb00aa07fc103820307c611e41bc8021036607540178113045e005a089c96513f6058c03588c0805f27c44b0806b02c622f200bc017005e11c408984b90a7e27c20eac4e910ed06ce4b189f502c601ac45f411388de130426381b303de07541b38d1280ab080c1f1847906f2) (ReplayFast.packedGroup 6 0x1142bf8583010e0094013819b031a12b428e814d8052009c05fcadd0b31021e04384910b02008c013817910ad021e3d98045808a008c01480bf010e06b443a408780520114011888102ce060a022c167017e01140438b6d004e008c41f8a95105a217452e814d10b1021e05f8045035a021c0b38025004621140c8884682cf011418940bf82ce02fc5384191889a210205fc167017e064c5b640bf817e01dc50a81668307113443f416782ce0116176804502e701ec0484045808a29c42198047199a05cc16282130cb2106c53f822c82e700a4011888107621662022c0450b21059e0b385b102e60c1c2d64045804a009c2c285831016134c255804503221602022c047008905ce012859d0b720aec2d841678b0a00a40118a9d028a134c27985ae829b0a342c5408797ee021a041c0830fe505160148023004e2a7456b8adc81df0334077412d825a051406c814d07ea1db20a6c12d028a03643b280c9156a150c2868b990ed505163a683fd025a33dc2fe876d145e044c3b284510ed504b609c812d0eda05e467b8409159a05ca096c6bb174a1daa04ac095009604b204ac3f3012a2d0c334412d812a0414096819b028a2d9c38d88d31385051633187270cb904b603c80e387462d7204ac0cd033e0e8c13d82df156a150c2868b990ec1023604680c9012a0e8409680e3033e1772071c0950cc6023406483a11832003409c82dd01c609ec4bd885b11ca0fcc55a840b174e34041e78adb0cc104b604680c9012a003420683a1183204b4324864d07e62ad416e80e308162ae42a5897b0a0e340403287ed0baa0caa096c3a1011a0324172827b19da2ad42a585070b9e26044cf40958d720e9410f8c37028900764f788b910e2261448e89c90d32278400e8095025a2eb2083c17b123a00343d540b383560f72040c0810029029e478887b189d020604080b880fb0e0c5784075817a048202ec1a5162100de009830d0ce5006e00d840d0c3a00dc02e8075014e012c089825d0baa0e6436d40758166187403e803f00ea012c08980d7029a223442d40b380ba006c0b3407d80ba006c0b380370c3a01d4148804b0da21e440a3830c80bb187419a8291006e041c0f48b0104ce09941ad40378036155c02e8075006e003400d84390e9e0a741fb825f15621044541818308b617b202ec07d020a187402e82ef067e00340a9829107d60fcc55a83b116a2150c2a08a350a1a2a5c12d80a3016632e203ec01b167a006c03a861d00ba0bbc1ca829116ba01f414e8bab0bad01f61f583f3156a0ec422885430a8228d4355850d02fe096a02ec01b081a017459e85d480bb0cfc1ca807500360fcc55a8b5d07622d4459285430a9201f45988a9708c611e402e86ac80fb097419f8395081a187403a8291033e06742ea85e916b6032411381470ca101d630e829100ea2bdc1a5803d0036076c0f4801500fa012c11380d3018a05163c88b5c80fb0a4457b81cf14da01d414887a515ee07a403e81078f9a0a7431b407d956a150c286804b15ee076c1a5803d002a07a40e7822701a6031465040758c3a0a4457c401b8036187201bc7c3053a18b200dc04b003601d403e8145052a06d40a283f70822150c2868b99067e103401b82d1020e123c1d58642836b1ebc16c868480fb01d400d807d053a16f414e82d90c5a0b641fb84110a862a5c14e843b101e15d4072407d803610ec03e81b505b216a42d580e4836b006c101868905ae08c42af40bb8756244a03ac01b052202ec0a281b50d121a3416b80750abd06d60a282e505b21df403a87c0828b1ff433e40bb8176006c148829d028a0b6430982d9087606d403a85b30b6a03920dac2d905ca181a0a2c5c50b820b5c2df85c900eb01d4448826706b502ee00d807d053a18b416c85ca80fb1a3c16c87c280370a4403e829d07ee006c57b8af9039e07a44938b251095006e03e83f7052a006c0da822b100e0ec40068ab501762b7c2a48677050e145c1a084ce81770d0c20580bb001e05140dc422b852a0fdc0da843b045608dc2d086810b3e039211bcc570b461a0c2cb80e484570ef41a083f7156a2b7c2a48287183506d621b843b0f7620dc2d285a70d0a087c62b82a90f79006e03e87a5156a15242318543152e14341fb8295055e10dc5928b9900360ec40da407d852201f425240bb81760dfc4ba40bb906e02ec1a18974817722145d2846480fb10cc1318af715f2050c0e781db03d2089c03e801514fe02ec1f88349086e0034592827316f61f3a101c22b040608ac148807915ee073c131843315f2076c0f481430d3a089c03e8c3714fe0fc4592422b809601e2101c20315be0ec43eb4203863a1d2414e8b30806b00d41aa8ba50fad00d61f584150a86080c01a822b033e2d4c1cc883084572dc436e420384560c0417f87ed14121f0a0e5c1330d7905d659380a90395054606c815081f304cc03240cf85360a2a032c0650b9d027e47f890301d62432032c0650c7d022e1f688e2807302a4397400986020b7c067839d04a60c6c1fe819d040609dc1dc83bb077e05d45218449065a0a6c0d3853d0956155426b880b062e0674044817d110600ac04588f5066e236404f82370936002401c80f9031d0efe18d8317019e094c180882084ef0c041fe8a6a84070ec44128ac2819f080c067819d05be0c041fe82770726)) (q (ReplayFast.packedGroup 6 0x7343ea88c50fb5073620086750db906e602c819d0d921984077874706c217da0dacbb50ee20b9433f40e181c206740da8c6516b906d60e680e10372075c62b81b483af07341bd823108bd06e60e680e10372025411882c2839b0a7c0e6819d16b90736070819d086e0fcc5ef839f0d850386070839b039903860e680e103221d5a070c19d16ba073455a85430a1a03840e1c22701922e6433c40e1801a06745ae82d103860b0c20582a7061a026c0f280e115921fba0e6c1130ea9070e0898755033a0e6c6208b5c83730d5426882310c8506d663281b502662e9404c87da833b06e43aa819d03861d6a0cecab5033a0fcc2288758838719840e181b9039a05e40208381015a24720e6c1b90eaa067409d86f90eb20ffc1d881e301e22b540d18b0f1779070e3ab819d027606e421c8755037e05e467b84090192088a0dfc13b0df2020c3ac41b98372067638c819d0cc106e63ac81b910fa06fc0ab875a837f21f40dc84390eb604ec220875701061be20dcc13b007e044c06b888c836b1b8405886de811b02344ad4143816e089a014c4790d990026025866b00521d8c00487508053012c335817d054e00a40a1875a836310d45f5805a834b0cfc134419f803603ca0cac3b10a46159c6098ad0832703c4351418d85b213520b7c1bf0475057e0f88b3682570e0c65640dd81ba03bc3a28113024b1cfc39c80ef0e8a0fdc0928729156a15242318543152e1d0c592833f02bd04960778745156a152406e83ab02261cfc2ac874281df03741ef80a081bb03bc35880dd0e820284099817907022612077c1250e7e1ac43a28ab50a92125c09980ee824b04943a280a101ba059c3a0412581ba1d0435880a106fa04cc12740dd876e037439f80a102de1d14220812506ce1ac43a18a11152e14b40ea4125824a1ac409981930e8504960958b2d0aca2a5c3a180dd0e7e31e4078812482571d0c0c9812b0319064e1c980a1028231420c6c0a102a605f40a081a30e860e4c1a0819501e20e2c28e856917ba028c0d484b7152e14b42c383c3023b090c08e416f956a1524231816f03aa1ac20b7c18d01bb03741fd83b717b62cb206ec1a3014206443a280dd090a136a06ec0a1081203740bc816e83230edc19e839b06da02640758c188143067c0c9874503221ce41c180a108ae1cf422286f51842159c2b4850f08c606943a08b9718ae1ca41ce8253078e036420e40a183261d1437a8739080a067c0508bbf055a1d040d88569089e0bec183873b05ce0cc20d8c517034b1efc3a140a1833e064c3a281910e721bd403c873d060230842b4856b08c6141c05082910b6e0cac2f987290152056432e8c550e2902861c1842907ae02842ef419f87621d0a0c9c191007e064c3a083b718860364358419383221b640c8837f081a10740bd8984832306440068744832306443a08bbf0e7a0e0437a85f30e720c040ac80570e2a04ec444831711c1064639f839b0dea2c445fc813b01061d0a0c6c1130e7d060e1a084fc818f03540634167807e053c08c40e5860e0142011c02301c9058e0118472829b008c18740978046025a019c023006505160118474823b008c23d411982320dfc2058bb106fe27841a1837718ae30140fd837f13b2315c1a18b5906ba2724253844504420e1c0b1879a823304641a1803f06fe001464d411986fe006c0fe89e6806b00d41898930822b102c1ba40c18f5602fe032809513ed01d65e08074815b17dc0548752814b04cc35a4073823a2eba014c2af06e60064039819d05b21da43a882b909e603fa00cc1e90096072402480191526098c132827f04fa291c060820106c61fac3fd876d088a0fec19c8c630fb20c4c5128955110e20ac2ea8115158500660f48a2b00321f640f48a2b00960724014814f0f5600b647c8904805307a4515801905d20bec163802d0e4207241098c63009600a4105804904021db43f58341071213fc02581c90f6e029429e402d85d2006417d82c7041607a451580490096072452383450402318c39080290eda1fac1a083890f6e02945444019809207a4515804b0392006452382010fd61eac47c890e803307a402480ad05d200643ce8864803307a430081c9069e053c00c81e914560c5a00cc1b115ee0a441748a2b04de0b1c40a89c70426070c63189cf10de00640eb84c108de13744ef86cb048208bc016881f04a902b60f48a2b00961a7c54981c9062602b45238c09068a080410d8c630fd6093450e882b07e2288c2408ac3033e1b2a056c1e914560c4c025869f0392004c08c876d017e0fec1a28c630fd61bbc415814b111a02b4561411983d207dc18f81cc817f07a4515814f0ddd029602581c9014a004c13288fb0f5623e440140a58392291c10088f90fd62042043c3ef0879020e3df85190a2e2a5c2b48c66808b2f2c288838d08c63202014c77b178e30ea013c2df014a0c14195402587261352011c029004e008c2a18a97017d008e55a8029004e008c24e84ff017d008e02280250afe067c0118027073e04cc08c4025804a00a40a6852709f6020c15f858a8107020c2c74045808a15ea041c0870b32161402283970b36020c01483b1028a164422b82e71726162c156859507fa0cc419f8520810f166c02280830052009c17583ab15d616442cc8add0a3a15a4462858a808b166c5bf804500b6) (q (ReplayFast.packedGroup 6 0x21a2037c06f003a270c206808d0546216c0068ab50a860fcc271843b008e104c13a805d04ae10cc66f408d91ae02ba00ec08d087601bc4bd840d021a0072046c06f081a2f5c079406f869e001c037804b011901be1f9800708720a9c037841115ee012c2a181cf0622089a037c007069e012c1138baf1232216a031c3b901c1017e0a9816b0ed9013e1768172805b0ea40a080d501f6017c63940298e9e00b43a58035009e00a4395801d00821d241298c690f46042402e80dd039e0aac57b4041932a04ec21c801d00822efc037404f805a1d2c014872b006a00743a783b1009603740e887a3009e330c58f825300ba142c0788749146214a45df87170e9a06045cd402d805a00d421c801d0e9e018c4ca8157088204ec037c74d01061bda031c02d09520072016c03508720074359899f03361c5c09d874f00b601441d88c51177e1d32014c035003a00a43a583a7005a1acc4cf819b05f2094438b402d80521d2c0b2802c805300d40148717132a066c35984790e9d00a601a80290d9a267a014c029086a00743cf874900c60c4c56989e90e9a2c9c1c0893480c70eac3a782eb15e9010e0038078806b010c39580350e9600740318bd5177e0bec4f4874c80c7010c3958007006a1d2c1cd83ed00f214d429d850900c61acc660874e80c70eac2ac874e808700d43a580430e92007422b83ed177e0ab43a68a81076e07d437b840301ba143c02587a70cbd010e12982dd006a1d2c1cd83ed0a76118c641874e806b007402c801d0e9e0ec41c9858901ba0fbc016872b05c2144428e8463006a1d340ab8bbf00a232343a44035804a15941d8839318f21e845b78b2d17ba04bc106885f01460532016c01d0e9e0ec41d3802d10f61acc0d8871718ae1d340c581d4803b1d442fa840d003a2ad42a1850d152e018c3a5804301ba2f5c1f98c2b0e5600d435983b30e9d00d60668034805300a43a74063801a044c35981670d8a1d32021c04b003900d6286806e805b1d3c1d8802d01b2079c220813f0f3e05443a48063164e24da016c0dd07de129432f86930d65007632f840d005a03745eb84150a86007408986b3133e32bc1cc874e803b197c206802d17ae10542a180dd094a138c23e83f3082601743a5856103a21acc3958a7b08b200b41f9801c805b197c021865f015a00d43a482a5005902b63a58ab50a8614340038227019201be5cc874e80870b94003872a806b0bbc32f8035005a0b9439583a703d600343a781670a621d3201ac40d052200dc037402d882a15141f5802c803b10341f5865f01ba12945eb8413082a01742a1854509c611f400e874b005b044c68186b2803b0b9c2b081d10d661cac1d5848f0e9d001e0038d0d0069001e003800d0462012c00e8313000e1f640bd87ab12350076003800d003a315c025804315f20a9c003817b018200b2021c04b15f20a9c00382f5075600340bd84590f562de4059401d803a010c109838500df01241ad801880870bd41198384803b2be415380070096041a003c00707560aca003c01d00de3434131843302720d1402486d5000e19ba00ec06f03ca08c46868263086604e40a7804900861b540568baf070a2da400e40ad99fa291a037c0350462079411a821d062a0bd4132879d17e2296c08a80070dcd00d60f28b7704ca338a003c40d00360acc22283a707560bc40038af90096030401a400785660eac22282f1074e006c55a854b0912001c037804b017d0296175805c8143275c0f989dd10da0894379405d814a017402c874701de02843a980ad0bca17da056c3b10eb10286052805d00b203bc3a3838302560ab420486f90bee019c14b805711bd017605280a1177e0ab43ab84570eaa2a0402e86f8814317dc3a3875306020c4c3aa80a5014205e41fa838113d5028614d83010142029437c805702b21c6421a813b1112237445b82ab084a107c07784930e5a07b40e888cc814b1d6c05281130eaa03fc050804b015903fe3ad83f3014a2ad42a18a970a1a02841d98758814b1d6c05281bd0eb1038616d811a815b1d6c2fb80dd09061cb2054c1a307c901d606c8c23008e0ea409d8a570db2032c07d8c7302ba01d2050c0a1039a19840af8381177e02b4052890c814307340af8bbf01fe02841558651028e02a40568660815303840e6815f03562efc05083130702018415589351266224c49282890ba102860da81cd02be2efc070819d0cc201e41cd80a10ea602a42fb415f81c206d437c875700bb0e6c02e81bf0e3103860e680e107ea07340da819d177e1bac14882ab0e7601e41cd815e836b03843aa40ff81c21d540e680e1036a0fd40da819d053e03fc26f83cb0ead06d60e68bbf07f21cb40e683ed033a0e8426a852d177e1d4c31a875881530fb429a848701520a8403740e1837207240dc80d901c206740da86d9196e0e0c25e87b10eda1fac3ef83ef07261a8c07887f0839b03843ad41b583ae06d40e641d787260e743c541cd81c203bc3d841b583721b640da80e1033a0fbc26a85350aca13940e683830d2e1db43e28bdd06c2189a0e6c3a906ca073c0f88278837303840ce81b90dc61a5c00c839f026612f43d883ef0a6a19d4272876d18ae1e3425080c9133a073c47541b9833a0e0c02c81b918ae1b046328079062607341f782bd105107360e6874d0cea1b5a0e6c4d50aca) (ReplayFast.packedGroup 6 0xad44c7405f8112261a000c00100bd02b6000876880130004004401980020062055c0010c01029e00080a6815300043b640a3800219ba04ec00111e5026600087b6812b00043e94093800223e2044c0010fd5020600087c680ff0004478406f80021f2a031c0010e45014e0008762809f00043a2404380021e0a01fc0010e6d00ee0008794806700043b7402f80021c0a013c0010d7d008e000866a803f00040e781d10ed203641a38c230195007600086cd18aa1da200dc26300b9004621a814107d100361db8764800704cc35d4001800600040088391074e00345ae8079009630e2006c00100220e9c0898ab50a92118c001800d00b606dc4be8635141d00460088001003a0b4408986c916ba00340258001000600740898ab50a96141c006805b05da06dc50781e10aba0172006c00d0002044c00d401d85a2044c55a854307d6315c17c8671132e1352008c00102262ad42a1840d00060fac008801d000e01e422c8b7910b619c426a401d802200040898003081a1164364844b16f210cc42d83f916b900460068001007e035c089800300b6001460b81ad0022053c0b6401b82ce265a001c00102260004001800d02ce1f22001c00300021b2400d800d039602640b386ec80370004058800d02ce1aea001c6c10003007401780010006008c00f8001005e001c1138851004e006c05a4027803a001c363878716b9006e00d8001003e001c0178227135a009c17d807f161e34041f88baf081e205c2a081a308d1009e000802f003e001c11388510d8e008c55a8543004e085c529402787d602ca011c001005e00743c8401f800200bc00e8791018a006c5a9801d003e0b8c3698ba50f75007e00e80038d422e943254001805e2ad42a180010006007435087bb09c600743454003800200bc0018007044e034c3c94003803a1a8444587e1001a2ad42a08a3107e60c0c2a58507020a00740a9801b0f9a009c629849906f20eec0014001803e05f455a85411462152423183f3020a31b40de839319062bf40988243014600041b881a880032ad42a48497003a000200fc02f003a1b4400e86650b26008a001cab50a92125c2a1801d07d603dc0d48001896612d424a8033003e000400180d101d900be00e802f004200740de8766805f00ec1f98ab50a8228c400e802f0ecd00ee5dc8ab50a8228c42a484630a862a5c271801d00860abc02583f3012600ec3b385930e6217ec09281bd0c6a320c57e8c6d02620a8c1708243034e331c0a2814d030213345c887ff15b9010e02e8bb9020a2ad42a08a310a92118c2a2801d01120fac021817d00961dd429a87670b26068463681bd19060c24098811c8087017400e804b0eea2ee455a8543003a0fac01d87670e6204941d881848077007438e40358206048a017c0a915f9007655a85430a1a00bc027822701922e642a280350076098c02e826704ca00741f58081125a0eba01dc00d003a0e8401a802f069e103455a85430a1a04e4025822701922c241ac81cf1456010c01d823d070a2472021c035009600bc0a78226803b0e6c017801d0086013c006822712722ad4064854304f614341a9833b1766070c205813907cd013e0258034808700bc1da4035801a00bc1a78bb9156a150c28680dd0086014c1a980c9044e00d403182d500ba013c3894063805e0d3c5dc8ab50a86143406e804300a60d4c0648227006a138c02385f1054609d423b825700ba10cc0278cdf03221c92029c035005e0cfc39a404381ba2ad42a08a310a862a5c2a2802f069e0fac5dc83f3006a1cd4021853515fa06045684043956a150c1f9854114622a5c1388afd030e2b4201acab50156150a017c02f003a076404e801d156a150c2868a97000e00bc0ec804300a601e4031803480a7076422e4043872a0cfc5cc80c9071e19ca017c02f01760072017c007003a2ad42a08a31005e33a4021805300ba0fcc2ff84130e85018e003801d081a116453d805d0ec2202406e405385d600546238867180d010e00e8ab50a8600bc003892d006a10dc3348caf0e8500d62a1892d097100be32c814f0459007601a809500862ad42a484630a86127c286806f01120074206800717ae014c04a831b074604cc01780cd00c62c82021c035012a0c6c0564035806a0c6c00e834f018a02bc0218b5c806b00742be8ab5015a15242a0821f08c628c401a80bf018220e45d1830b04aa13640988163146903061d881ca817f06f435e40af803a025435b8ab50d5e195c2a140ad815a02bc0258ab50a92118c2a1849f0a1a02b4044801d01ba02ac2f886af026600bc15183b9019a014c0708b20815f0d3c06240ad815e01be00e806f000e0a9c11380c9015a228c55a85430a1a0fac1ac81cf15ee02ce0c6805c815b0fac00e8ab50a8a150c286806f000e18fc451865b015a014a037cab50a861434037863f198219a2037cab50a8601bc06e82e30166348c35440b3803a038a057c0950d6d01be1a7801d00de03145ae406f80de016c03c8007156a150c2868227079a1a72037c19f00de02bc0038263001a10d41a78227019214cc2058ab50a8614340968247145502be03787931232001c0a140ad839e328c046cbc700b901be0378ab5011a0374171864507ee1144327408d803a155a037c0dd003a0e8c55a8543195e2ad41f984510cd1007600e806f0322)))) (q (q (ReplayFast.packedGroup 6 0x2de4004808f0ce500960008457004a009c0d182ad0fea0e0c21683d500562ef440b803d016e1e4c00a807317d619ca015c0010fea00ac5df8383004e32c466a802f0a5e334a017c0010056009c5df8cb10fea0e0c66a833d0ba2115c156842d07aa28ec2338bf904b20f4c3f34027805606bc013402d80f619b2005c001055a04ec015845700160ce2015c00108ae0ab4540402792f226fc4db40258002115c1568cf48047248c000402183be016a00fc29b052e1cf200ec001088e002421483d905ee007c17780c70812101c1f883db05ea01640148799047a0edc16889f7047a01941f6833d07460c1c00e830704be2e84010829b02ea0a3a010c25f0e5e198c37d802b00ae29d441d88890e3500764d08ac2801f24fc0728952801300042238009085a0f6400f8001088e00242168409018e0bbc17b805909760bd40308cf50092214406d800f010a00845d081ff042a02ba004c001088e00245408066801300240ff801d04d6000417780c717420bdc17a84471502052c02481af18de065c07180ae8013081413f8008803b09fc00081ff05ea0bdc10282ef00b2111c25d80c704de007c5d08021048a26644c989a510c622b400e89a880431b1c028802107da008c4ad82b711c9008e07c81330d6e1abc12980be803f0a0c004c001050a031c2238b01170e002400f842d0862000402c840708120f6c5d080c9020a018402481ff035e31bc644847f13ee08f44f18c61042227a41908aa2803f053c004c5150509000600080190012007c0258000803f009c056801f000e0002004c02d00020024031401f804610ac01f401d851a0dba009c0c7003600ba008c2970d361b92000c033076200040118011007e03741f7804f014e004c0168693004d004e1d8804f013a009429d852d078a147404983ab091a02b436c80d901521ba43f8401181ba004c01980a700020ec41f7804f00c600b404c802907fa11840d1881701e20042009c033014e00041f7804f02fa027400880f5003a009a008c5110a3a0ec41f78ad118f202b405486d9004e024c022400181ba000401f80a700260b84008802707de00cc00ec3b1034a02b436c83a901b204840c980a88027004401380ab0122018c000803f01ba00a45eb803304b20b8408080ad0db2011c054801f068212c40bf82c08023004406e8001007e0b841f78013014e025403180870a221354257851d0aca00cc1d880f5148215341c6811107a2082c17d80f3031d000600080a7006600c405480890076024c0518813003a082c5e2403b90f611e405640318066315c0568479006600c401340018002018a00ec3a71a2e2912000c01d000100be57f821701c100b6017802d015a00cc19f807f00760504003802907fa06542848351039e0104060803f04a602d40468052808314b42958a97146202ca01dc033005a01fc388802d015a0cfc09d858d032a03245e4402f805a00ec021813b006600bc06e403b808200b40568033067e01fc1f6803b009e14ec29e851d146204ec38880b280830104021c02d006602b4052804316ea1434296803f0c6a014a021c0b101b901060208141005a02b4019833f00762a5c65c80f10cda0662020c141005a02b4019833f00fe0fb401d804f0aca0374020853b0a3a02cc1fe802880830504017c03b004602b4055804107fa2d942728194805b04ec0a8817b01b200cc1d481210db203c40548089005a068c54c8c78805b036436c802d177a00f406583d700a9003e0078c6f0171004e179805305f2034401f8c6900650046000801100f62d12008c0750076017c049802f003204ec0218bbd008e03f40b08a93002603b4008404380ea0064040813b00ee2a4c03880010076017c049801d086a038c0e38043162e102c1bf8115038a03b2021c033015202240c189af13460ac4021405f827600ec40c8be2805f046402f400180de00bc03a813b17c6035c60b814f03ba0002037c141018a065c0d1804b01ba01bc05582d500520c1c1fe835708a50316037804b01ba0b5403a807101ee03140ee80a90c2a00a207bc077152601d2062c077028201bc02580dd00ea00cc0538a470c7a348427384e106be02a203ac0c5007601d2062c06f007e00a4019820f05ae02b419f83ed018a2ffc09a84f90a3a0a6407884f6803b111401d801c812300ec01340758d9a02b201dc03300ea02b419f809100f601c401d80f7009602041d884fd007d010e02183b1163902c60e8803e812300ec1798090807700ec037c0d100f6024201dc1b301fe00cc058803b016a01ba058c03300ea02b419f83ed18d2010c12f83fd0162159454b8537184a32e207fc05305fe01c407f82bb006503fe16982ff00e2184402180b115660ae2052c43508b2292c052854f075600cc07f8bfb015903fe2ac84e700a6037458280aa81ef0eac0238acb12560052079c07100b903be0a985fd047a0a6c02b8067111d03b6157826c81c70abc10c4085855e021202ec2cb00b90386166805c81ab0b3c02e407b80f60172068c2ed00b9031e174805c818b0ff40bb40c18726320a016c0c70059006602c801880ab015441140bf85a6132a05dc2d50efd02d61078307065d01161708044816732e45898afc81632314019404f8162001c02740b1807e0b94011404f80460b8c02740af835602bc55185d105fa08fa057c98911d2) (ReplayFast.packedGroup 6 0x1c2200dc0070e7a01a4386401984b20a5c59b400f81ba001e0178027003a00c414281db000e006400d800f16f220740a483ac805f009c007802f00ba014c0d74031801e00bc1ec802700b900be102803f003a0a1400380190036003c01a8b79009a281c1d6401b8042006c18d8317004e006c0d58921005e00c400d402f803606ac017893b0356006c0138061005e174414d893111ba012c0ba402f804e248200dc02f00362a8a017c02900360c5c0078063004e01840d5802f022d006e00782ef06d5003e019803d001e082421f804300360104024828116fa0fa200dc055087e0104021828107d200cc025803503b6006402c834d0186019400d4055888a00d4093401b80661e62007c03d005e07dc0038019004210fc0198059008601bc04d8077027a0fa400d821503f6012c01a800f017a01945d08935085e0152032c10f00c9003e5d0809f13ee003c0324077888e00f4094406f83ee00840198043088a026c40e80d3024202f41bb405b87621c0202ac2ff0a01002603780088087015400440418296002201fc043001100f601f80088077037419485e4807301441808b148067016c004402f803a07e40dd82650509004e017803d001200840a7804b007606bc020803900261954019806b0b7900f601e8009029e008467d81ad017a00e408f8cd319aa0334085400f819a003a000c4bb000101d6656800080e71e7c000406f8fba0002034cbbf0001018e400800080bf0ab4000405d8852000202dc4230001016622b800080ab106c000405388120002027c4070001011e1c08000808b0e0c0004043884e000201fc425000100f60008059005d00d60a78008805f00bc01a403186021742017c001005e00fc01e80310012053c01080dd017600b402080bd01d2047c1c0810f19a50106004814f008500b60168bbc807b00240a78021007a24ec0268042807f00fc0228041000210d4004814f0fba253a020c001007e01140268009086a1f740204039800200240a78947004200e2022c021079100d601a8044807b011c01e89fe808f00040108009008e01360108cfa808b0114010804c808f06ac023404d800200240d7804793f6109c4ff40458012053c00081a30042010c05e881715462efc0744043807a1a42020c96d01d6269a01ec0010012109c4a6896b01d6269201ac021006a00f401f893b001617e201fc0010012053c010802f128e00e64c580eb13fe00e44b2403d8012053c010806b0077000447e890b01d624bc4808039870203a201bc02102aa178a01ac02f004200240a7803300020184460889711562a8c0758bbf01d2226a019c009029e008467d80611136225c07588aa8063005c48f402f804206ba015c00112460c64199402785560002009c0210002009c1558061005600bc0098031005203bc3af4031805200c402b85bb01be2c441db8aa319f62282018c5fd0b7617e2009c001004e0aac030802b005e00a40038031006600dc009403387360fb4183869513d21c7a018c00108ae0aac00e8059000e2de43c983ad01a603ec08f402f80020164003876517722c4466a813b01061d9a015c0010052016400382ab10022efc1c08445005617ec3ae89f7019d00ae014802b0e5e17c401c829b126500ae004802b08561adc0a78126805700a418083fd04a60f8c542892e804f0004014805905561bf42f180270dfe2efc1c086fb0536128a013c0290b7627a437d82fb0002115c0b4402580020ea422b80d9055a01f2010c00102f2002200ac07b032d002600a8551001100560028001001204e420482c8801306bc0128021002a00242fe802700c222ca013c001004200543a680090536015c4dc82ab16061c32012c021002a00943af4021800200240104015804a0c5c0008367005e009c5948009002a01a40d788ed136a26ec15a80d500ba0f643e84015802a00bc00481af137222cc14489ba802b00ac00a402f840e170a015c025062d00561b38009004a009c0fe8015005600bc4f2832713bd00be191832513b900ae0ff891c804f0d9c074815b001206bc4d94021870226f200ac74d16221c3a004c00103460024204813902e1002600a8009004a2a8c1308cd302660c5c4c140158012174400a80010702039c0048025154624ec14d8cb1040e07fc1b440158012174466a80251546068c00a8021009624ec03c8bf9052e1fe412c84e109da29bc4bb86f1060206040c489eb10d611ac04781d30fce0e4411c40218012195457f81ee802b002405e8941175e01cc05b8034801300040d18025086a2ef440b8a57027600f405b801500122224155804d00f6023c5d0802101b601cc0828c7f083210840e28cd70a2500860008383004100260008a570346205c05b8bbd007a00245b58383152631dc21840098002068c5de803d14ae205c05b80bd027610d40128009088e00ac1c0841719ae0924013815b01be05543af802f0d0e01840f982930e9900be03088ba804f0184000843503462ef401e8a57102e02dc00a813b001200ac20b844719ae0924039816f004e02f4012822901421c1439582930e0d00ae0d18009004e205c05e8bbd02fa01a44ae889f130a27bc4ec824b012e2472013c00114ae205c05b8bbd007a005409d84351706101c20b8bbd00d2205c05e895d0b861bfa004c0010346205c52b80b700e62ef401e80150862)) (q (ReplayFast.packedGroup 4 0x2382008c007004a0372001c007002e04ec008819700e2000c00a805f00f200a458e802c802b001c015801b0bb5000e00183288023068c00c40038006005c03486d9004204ec00a875d001e0a8401487670726004200ac00701ba0e6c00b8069004204ec00e801f0052004600380790bca0c04581846b0762016c28281a30022005468e401f800e005c034813b00f200a41fe8b4909ca06543b0401d800e006e00f8028802f008400b806900360074012c2970051007600381ab17f21a1c502401b802e000c03a83d500e6009402f8069004206ac50180070f59005e00380dd002e008400d80290bca0ec4557401b800e03745818028802f00840d58aa3002d006601081af002f005c49240038042006402f800313560184458806b1219000e003801900d2017c20e805100060a5c1db8a268033001c010801900f2037400d8b15005200e412c85e500b60f0422a401b8042006c00e86fc8037008400d86a7003b01843f180288037033401a893e8033001c01480dd052e008400c801d0d4d0066003802901ba00841cf80270266006c00c8b4911a2139c0268463161a1bfc027834306ed009e003802901ba0a5c00ec057003a2d24275848b00d90076003807900be019c46f401b800e01e4360801b076e26c200dc00700f201a418d801b05c2) (q (ReplayFast.packedGroup 3 0x2c002800f001a001c01086fb0bf200a402b825900ce00441ff875d00021d7c19e80df002a013444e400d800a004a004c0090886008a003c00d0006011c00b80070e99005e00783b70bca00a2006c003008e00342fe89e9060200a2006c017000a003c0148019001a179200cc0470005005e00285fa802300442fc401595461c6c09b81c114f1002e01f8002800f001c01d400180160002009c007011500260038008801700cc0014005808a000e010806700060084005804d017a24ec0d58005023e09ac4c8400b801600840d780350fed002e0038003002600d404f8021035e24ec016800b174217e41928971006e) (ReplayFast.packedGroup 0 0x1800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18786 : (runProg 6 (evenMask 217) (s18786,get4 s18786 0) p18786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R (R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76) u84 84)
  have u100 := (R (R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76) u84 84)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u36 := (R u100 Z1818 100)
  have u119 := (R (R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s18786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6304 u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u100 Z1858 100),Z7791,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u57 Z3032 57),(R (R (R Z4836 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z7026 u70 70) u119 119),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R u74 Z2171 74),Z3425,Z5015⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z7418 u80 80) u104 104),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u63 Z2407 63),Z3758,(R (R (R Z5439 u32 32) u96 96) u117 117)⟩,⟨⟨Z1449,(R (R Z7693 u28 28) u88 88),Z1449,Z1449⟩,(R u100 Z2700 100),(R (R Z4319 u32 32) u96 96),(R Z5719 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6677 u104 104),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1925,(R (R Z7845 u104 104) u119 119),Z1925,Z1925⟩,Z3114,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z7226 u119 119),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2255,Z3531,(R Z5043 u117 117)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z7457 u80 80),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,Z2459,Z3803,(R (R (R Z5517 u32 32) u96 96) u117 117)⟩,⟨⟨(R (R Z1521 u26 26) u32 32),(R (R Z7721 u52 52) u88 88),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,(R u62 Z2789 62),Z4567,(R Z5755 u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),(R Z6923 u70 70),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u7 Z1984 7),(R u126 Z3197 126),Z4926⟩,⟨⟨(R u65 Z853 65),(R Z7260 u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2325,Z3635,Z5258⟩,⟨⟨(R u121 Z1274 121),(R (R Z7529 u28 28) u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2518 57),Z3858,(R (R Z5612 u32 32) u96 96)⟩,⟨⟨(R u65 Z1695 65),(R Z7741 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 Z2888 56),(R Z4741 u76 76),(R Z5790 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z6982 u28 28) u70 70) u88 88),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,(R u57 Z2099 57),Z3333,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z958,(R Z7290 u52 52),Z958,Z958⟩,(R u62 Z2365 62),Z3707,(R Z5288 u117 117)⟩,⟨⟨Z1374,Z7597,Z1374,Z1374⟩,(R Z2610 u122 122),Z3880,(R (R (R Z5634 u32 32) u96 96) u117 117)⟩,⟨⟨Z1744,(R (R (R Z7761 u28 28) u52 52) u104 104),Z1744,Z1744⟩,(R u121 Z2960 121),(R Z4782 u76 76),(R Z5839 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z7814 u119 119),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R u121 Z3048 121),(R Z4852 u76 76)⟩,⟨⟨Z652,(R Z7186 u52 52),Z652,Z652⟩,Z2196,Z3437,(R Z5021 u107 107)⟩,⟨⟨Z1078,(R (R Z7437 u80 80) u88 88),Z1078,Z1078⟩,(R u63 Z2417 63),Z3763,Z5459⟩,⟨⟨Z1461,(R Z7699 u88 88),Z1461,Z1461⟩,(R Z2740 u61 61),(R (R (R Z4433 u32 32) u96 96) u107 107),Z5727⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6701 u52 52),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1931,(R (R Z7852 u52 52) u119 119),Z1931,Z1931⟩,(R Z3118 u122 122),(R Z4876 u76 76)⟩,⟨⟨Z771,(R Z7241 u88 88),Z771,Z771⟩,Z2280,Z3579,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7469 u80 80) u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2475 u64 64),Z3823,(R (R Z5598 u32 32) u96 96)⟩,⟨⟨(R Z1574 u32 32),(R Z7727 u88 88),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u126 Z2816 126),(R Z4589 u107 107),Z5761⟩⟩,⟨⟨⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z6935 u70 70) u80 80) u88 88),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u7 Z1992 7),(R u126 Z3207 126),Z4930⟩,⟨⟨Z864,Z7266,Z864,Z864⟩,Z2344,Z3647,(R Z5264 u117 117)⟩,⟨⟨(R u121 Z1280 121),Z7535,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2547 121),Z3862,(R (R (R Z5618 u32 32) u96 96) u107 107)⟩,⟨⟨(R u65 Z1703 65),(R (R Z7746 u28 28) u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z4745 u76 76),(R (R Z5798 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z6995 u28 28) u70 70),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,(R u121 Z2126 121),Z3341,(R (R (R Z4987 u32 32) u96 96) u117 117)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z7344 u88 88),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u126 Z2380 126),Z3713,Z5296⟩,⟨⟨Z1384,(R Z7603 u52 52),Z1384,Z1384⟩,Z2632,Z3884,(R (R Z5641 u32 32) u96 96)⟩,⟨⟨(R u100 Z1752 100),(R (R Z7765 u28 28) u119 119),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R u121 Z2964 121) u122 122),(R Z4819 u76 76),(R Z5858 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6529 u88 88) u119 119),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1893,(R Z7823 u104 104),Z1893,Z1893⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R (R (R Z702 u70 70) u80 80) u94 94),(R Z7199 u80 80),(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z702 u70 70) u80 80) u94 94)⟩,Z2242,Z3469,Z5029⟩,⟨⟨Z1087,(R (R Z7444 u28 28) u80 80),Z1087,Z1087⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),Z3780,(R Z5479 u107 107)⟩,⟨⟨(R Z1473 u61 61),(R (R Z7703 u52 52) u88 88),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2772,(R (R Z4443 u32 32) u96 96),Z5733⟩⟩,⟨⟨⟨(R Z271 u8 8),(R (R Z6907 u28 28) u70 70),(R Z271 u8 8),(R Z271 u8 8)⟩,Z1948,(R Z3123 u122 122),(R Z4883 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z7246 u52 52) u88 88),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2297,Z3603,(R (R Z5237 u32 32) u96 96)⟩,⟨⟨(R u56 (R u20 Z1189 20) 56),(R Z7483 u80 80),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,(R Z2501 u104 104),Z3829,(R (R Z5602 u32 32) u96 96)⟩,⟨⟨Z1659,(R (R (R Z7732 u52 52) u88 88) u119 119),Z1659,Z1659⟩,(R u63 (R u56 Z2827 56) 63),Z4623,Z5766⟩⟩,⟨⟨⟨Z496,(R (R Z6954 u70 70) u104 104),Z496,Z496⟩,(R u56 Z2038 56),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4935⟩,⟨⟨(R Z889 u26 26),Z7274,(R Z889 u26 26),(R Z889 u26 26)⟩,Z2348,Z3670,Z5270⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z7561,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R Z2581 u52 52),Z3868,(R (R (R Z5623 u32 32) u96 96) u107 107)⟩,⟨⟨Z1729,(R (R Z7752 u28 28) u52 52),Z1729,Z1729⟩,(R u57 Z2946 57),(R Z4773 u76 76),(R (R Z5812 u107 107) u117 117)⟩⟩,⟨⟨⟨Z599,(R (R (R Z6999 u28 28) u52 52) u70 70),Z599,Z599⟩,Z2141,Z3380,Z5004⟩,⟨⟨Z1023,(R Z7381 u52 52),Z1023,Z1023⟩,(R u126 Z2388 126),Z3722,(R (R Z5418 u32 32) u96 96)⟩,⟨⟨Z1390,(R Z7630 u52 52),Z1390,Z1390⟩,Z2649,(R (R Z4013 u76 76) u107 107),Z5709⟩,⟨⟨(R Z1788 u36 36),Z7772,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3018,(R (R (R Z4827 u32 32) u76 76) u96 96),(R Z6092 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6596 u52 52),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z7837,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3103,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u7 Z714 7),Z7218,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2248,Z3522,Z5036⟩,⟨⟨Z1100,(R (R Z7449 u28 28) u80 80),Z1100,Z1100⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z3786,(R (R Z5513 u32 32) u96 96)⟩,⟨⟨(R Z1498 u94 94),(R Z7714 u88 88),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u62 Z2781 62),(R (R (R Z4455 u32 32) u96 96) u117 117),(R Z5743 u117 117)⟩⟩,⟨⟨⟨(R u1 Z401 1),(R (R Z6912 u70 70) u104 104),(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1974 u70 70) u104 104),(R u62 Z3192 62),(R Z4892 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z7255 u28 28) u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2318 u61 61),Z3613,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z7507 u104 104),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R (R Z2506 u80 80) u104 104),Z3837,(R (R (R Z5608 u32 32) u96 96) u107 107)⟩,⟨⟨(R u1 Z1672 1),(R Z7737 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 (R u56 Z2833 56) 63),(R Z4659 u117 117),Z5772⟩⟩,⟨⟨⟨Z514,(R Z6975 u70 70),Z514,Z514⟩,(R u57 Z2086 57),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4977⟩,⟨⟨(R u90 Z908 90),(R Z7284 u104 104),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u62 Z2358 62),Z3689,(R Z5278 u107 107)⟩,⟨⟨(R Z1364 u28 28),(R (R Z7592 u28 28) u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2586 u52 52),Z3876,(R (R (R Z5628 u32 32) u96 96) u117 117)⟩,⟨⟨(R u100 Z1739 100),(R (R Z7757 u28 28) u52 52),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2956 121),(R Z4777 u76 76),Z5821⟩⟩,⟨⟨⟨Z632,(R (R Z7007 u52 52) u70 70),Z632,Z632⟩,(R Z2161 u10 10),Z3386,(R Z5008 u117 117)⟩,⟨⟨Z1046,(R Z7393 u52 52),Z1046,Z1046⟩,(R u126 Z2394 126),Z3738,(R (R Z5435 u32 32) u96 96)⟩,⟨⟨(R u90 Z1424 90),(R (R Z7688 u28 28) u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2663,(R Z4023 u76 76),(R Z5713 u117 117)⟩,⟨⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z7780 u52 52),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u57 Z3022 57),(R (R (R Z4831 u32 32) u76 76) u96 96),Z6268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6305 u80 80) u88 88),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u100 (R u68 Z1859 68) 100),(R Z7792 u52 52),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,(R u57 Z3033 57),(R Z4849 u76 76)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z7028 u70 70) u104 104),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R u74 Z2180 74),Z3427,Z5016⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z7421 u52 52) u80 80),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R u63 Z2409 63),Z3759,(R (R Z5441 u32 32) u96 96)⟩,⟨⟨Z1450,(R (R Z7694 u28 28) u88 88),Z1450,Z1450⟩,(R u100 Z2706 100),(R (R Z4371 u32 32) u96 96),(R Z5723 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6684 u52 52) u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1926,(R (R Z7847 u104 104) u119 119),Z1926,Z1926⟩,Z3115,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R Z7238 u28 28) u88 88),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2258,Z3534,(R Z5047 u117 117)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z7458 u80 80),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,Z2461,Z3805,(R (R Z5519 u32 32) u96 96)⟩,⟨⟨Z1553,(R (R Z7722 u88 88) u119 119),Z1553,Z1553⟩,(R u62 Z2790 62),Z4569,(R Z5756 u107 107)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6925 u70 70),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1986 7),(R u126 Z3198 126),Z4927⟩,⟨⟨(R u65 Z854 65),Z7261,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2336,Z3642,Z5260⟩,⟨⟨(R u121 Z1276 121),Z7531,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2535 121),Z3859,(R (R (R Z5613 u32 32) u96 96) u117 117)⟩,⟨⟨(R u65 Z1698 65),(R Z7742 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z4742 u76 76) u107 107),(R (R Z5792 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z6988 u70 70) u88 88),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,(R u121 Z2115 121),Z3335,(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z7292 u52 52) u119 119),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u62 Z2367 62),Z3708,Z5290⟩,⟨⟨Z1375,Z7598,Z1375,Z1375⟩,(R Z2611 u122 122),Z3881,(R (R Z5636 u32 32) u96 96)⟩,⟨⟨Z1746,(R (R (R Z7762 u28 28) u104 104) u119 119),Z1746,Z1746⟩,(R u121 Z2961 121),(R (R (R Z4800 u32 32) u76 76) u96 96),(R Z5843 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6484,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1871,(R Z7818 u104 104),Z1871,Z1871⟩,(R u121 Z3059 121),(R Z4853 u76 76)⟩,⟨⟨Z654,(R (R Z7192 u28 28) u80 80),Z654,Z654⟩,Z2198,Z3439,(R Z5022 u107 107)⟩,⟨⟨Z1079,(R (R (R Z7439 u80 80) u88 88) u104 104),Z1079,Z1079⟩,(R u63 Z2418 63),Z3775,Z5466⟩,⟨⟨(R Z1469 u61 61),(R (R Z7700 u88 88) u104 104),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R Z2741 u61 61),(R (R (R Z4435 u32 32) u96 96) u107 107),(R Z5728 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z6705 u119 119),Z267,Z267⟩,Z1935,(R Z3119 u122 122),(R Z4877 u76 76)⟩,⟨⟨(R (R Z779 u8 8) u32 32),(R (R Z7243 u88 88) u104 104),(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,(R u100 Z2282 100),Z3589,(R Z5226 u107 107)⟩,⟨⟨(R u7 Z1137 7),(R (R Z7472 u52 52) u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2477 u64 64),Z3826,(R (R (R Z5599 u32 32) u96 96) u107 107)⟩,⟨⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z7728 u52 52) u88 88),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u126 Z2818 126),(R Z4591 u107 107),Z5762⟩⟩,⟨⟨⟨(R u90 (R u74 Z485 74) 90),(R (R (R Z6936 u28 28) u70 70) u80 80),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u7 Z1993 7),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z4931⟩,⟨⟨(R u20 Z868 20),(R Z7267 u104 104),(R u20 Z868 20),(R u20 Z868 20)⟩,Z2345,Z3651,Z5266⟩,⟨⟨(R u90 (R u74 Z1317 74) 90),(R Z7537 u52 52),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,(R u121 Z2548 121),Z3863,(R (R (R Z5619 u32 32) u96 96) u107 107)⟩,⟨⟨(R u65 Z1704 65),(R (R Z7747 u28 28) u119 119),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2939 57),(R (R Z4747 u76 76) u117 117),(R Z5800 u107 107)⟩⟩,⟨⟨⟨Z553,(R (R (R Z6996 u28 28) u70 70) u104 104),Z553,Z553⟩,(R u121 Z2128 121),Z3372,(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R u20 Z971 20),(R Z7349 u88 88),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u126 Z2382 126),Z3715,(R Z5299 u117 117)⟩,⟨⟨Z1387,(R Z7623 u104 104),Z1387,Z1387⟩,(R Z2634 u52 52),Z3885,(R (R (R Z5643 u32 32) u96 96) u117 117)⟩,⟨⟨Z1755,(R (R Z7766 u28 28) u52 52),Z1755,Z1755⟩,(R u62 (R u57 Z2966 57) 62),(R Z4820 u76 76),(R Z5864 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6532 u88 88) u119 119),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1902,(R (R Z7825 u52 52) u104 104),Z1902,Z1902⟩,(R (R Z3094 u28 28) u64 64),(R Z4860 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z7200 u52 52) u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2243,Z3471,Z5030⟩,⟨⟨Z1088,(R (R Z7445 u28 28) u80 80),Z1088,Z1088⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3782,(R (R Z5510 u32 32) u96 96)⟩,⟨⟨Z1487,(R Z7708 u88 88),Z1487,Z1487⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4445 u32 32) u96 96),(R Z5734 u117 117)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z6908 u70 70),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R Z1971 u104 104),(R u126 (R u121 Z3156 121) 126),(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u1 Z828 1),(R Z7248 u28 28),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2306,Z3609,(R (R (R Z5238 u32 32) u96 96) u107 107)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),(R (R Z7484 u52 52) u80 80),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R (R Z2502 u80 80) u104 104),Z3830,(R (R Z5603 u32 32) u96 96)⟩,⟨⟨(R u1 Z1663 1),(R Z7734 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u56 Z2828 56),Z4625,Z5768⟩⟩,⟨⟨⟨Z499,(R (R Z6957 u52 52) u70 70),Z499,Z499⟩,(R u56 Z2044 56),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R u90 Z895 90),(R Z7276 u52 52),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u62 Z2351 62),Z3671,Z5271⟩,⟨⟨Z1341,(R Z7564 u52 52),Z1341,Z1341⟩,(R Z2582 u52 52),Z3873,(R (R Z5625 u32 32) u96 96)⟩,⟨⟨(R Z1734 u36 36),(R (R Z7753 u28 28) u119 119),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R u57 Z2948 57) u61 61),(R Z4774 u76 76),Z5817⟩⟩,⟨⟨⟨Z609,(R (R (R Z7000 u28 28) u70 70) u119 119),Z609,Z609⟩,Z2157,Z3382,Z5005⟩,⟨⟨Z1027,Z7384,Z1027,Z1027⟩,(R u126 Z2390 126),Z3733,(R (R Z5432 u32 32) u96 96)⟩,⟨⟨Z1391,(R (R Z7633 u28 28) u88 88),Z1391,Z1391⟩,Z2655,(R (R Z4015 u76 76) u107 107),Z5710⟩,⟨⟨(R Z1790 u36 36),(R Z7774 u52 52),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4828 u32 32) u76 76) u96 96),Z6244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6600 u119 119),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7838 u52 52),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3104,(R Z4866 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z7222 u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2249,Z3524,Z5037⟩,⟨⟨Z1102,(R (R Z7450 u28 28) u80 80),Z1102,Z1102⟩,Z2454,Z3787,(R (R Z5514 u32 32) u96 96)⟩,⟨⟨(R u62 Z1509 62),(R Z7715 u88 88),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u62 (R u56 Z2783 56) 62),(R (R Z4463 u32 32) u96 96),(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),(R Z6914 u70 70),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1975 u70 70),(R u62 Z3193 62),(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R Z7256 u28 28) u119 119),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2319 u61 61),Z3620,(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z7510 u52 52),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2507,Z3840,(R (R Z5609 u32 32) u96 96)⟩,⟨⟨(R u65 Z1689 65),(R Z7738 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 (R u56 Z2834 56) 63),(R Z4734 u76 76),(R Z5775 u117 117)⟩⟩,⟨⟨⟨Z515,(R Z6976 u70 70),Z515,Z515⟩,(R u57 Z2089 57),Z3317,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z7285 u52 52) u104 104),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,(R u62 Z2360 62),Z3690,(R Z5283 u107 107)⟩,⟨⟨(R Z1365 u28 28),(R Z7593 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2602,Z3877,(R (R Z5630 u32 32) u96 96)⟩,⟨⟨(R u100 Z1740 100),(R (R Z7758 u28 28) u119 119),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2957 121),(R Z4778 u76 76),(R Z5828 u117 117)⟩⟩,⟨⟨⟨Z635,(R (R Z7017 u70 70) u104 104),Z635,Z635⟩,(R Z2162 u10 10),Z3388,Z5010⟩,⟨⟨Z1054,(R Z7394 u119 119),Z1054,Z1054⟩,Z2401,Z3739,(R (R Z5436 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z7689 u28 28) u88 88),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R Z2665 u119 119),(R (R Z4071 u32 32) u96 96),Z5715⟩,⟨⟨(R u100 (R u68 Z1848 68) 100),(R Z7787 u104 104),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,(R u63 (R u57 Z3029 57) 63),(R (R (R Z4832 u32 32) u76 76) u96 96),Z6272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6308 u80 80) u88 88),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R (R Z7796 u52 52) u119 119),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,(R u57 Z3034 57),(R (R Z4850 u76 76) u107 107)⟩,⟨⟨(R Z650 u69 69),(R (R (R Z7029 u52 52) u70 70) u104 104),(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z2183 u122 122),Z3430,(R Z5017 u117 117)⟩,⟨⟨Z1076,(R (R (R Z7434 u28 28) u80 80) u88 88),Z1076,Z1076⟩,(R u63 Z2411 63),Z3760,Z5454⟩,⟨⟨Z1455,(R (R (R Z7695 u28 28) u52 52) u88 88),Z1455,Z1455⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4427 u32 32) u96 96),Z5725⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6685 u104 104) u119 119),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1928,(R Z7850 u119 119),Z1928,Z1928⟩,Z3116,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨Z762,(R Z7239 u88 88),Z762,Z762⟩,Z2261,Z3572,(R Z5052 u117 117)⟩,⟨⟨(R (R Z1127 u70 70) u94 94),(R (R Z7459 u52 52) u80 80),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,Z2463,Z3806,Z5537⟩,⟨⟨(R u63 Z1566 63),(R (R Z7723 u88 88) u104 104),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u62 Z2792 62),(R Z4573 u117 117),(R (R Z5757 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z6929 u70 70),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1987 7),(R u126 Z3201 126),(R Z4928 u107 107)⟩,⟨⟨(R u65 Z856 65),Z7262,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2339,Z3644,Z5261⟩,⟨⟨(R u121 Z1277 121),Z7532,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2541 121),Z3860,(R (R Z5615 u32 32) u96 96)⟩,⟨⟨(R u65 Z1700 65),(R (R Z7743 u28 28) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z4743 u76 76),(R Z5794 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z6990 u52 52) u70 70) u88 88),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,(R u121 Z2117 121),Z3337,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z7304 u80 80),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u62 Z2368 62),Z3710,Z5293⟩,⟨⟨Z1378,(R Z7600 u104 104),Z1378,Z1378⟩,(R Z2612 u122 122),Z3882,(R (R Z5638 u32 32) u96 96)⟩,⟨⟨(R u100 Z1749 100),(R Z7763 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2962 121),(R (R (R Z4813 u32 32) u76 76) u96 96),Z5845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6500 u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1874,Z7819,Z1874,Z1874⟩,Z3071,(R (R Z4855 u76 76) u117 117)⟩,⟨⟨Z666,(R Z7195 u80 80),Z666,Z666⟩,Z2207,Z3443,(R Z5023 u107 107)⟩,⟨⟨Z1081,(R (R (R Z7442 u52 52) u80 80) u88 88),Z1081,Z1081⟩,(R u63 Z2420 63),Z3776,Z5468⟩,⟨⟨(R Z1471 u61 61),(R Z7701 u88 88),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R Z2743 u61 61),(R (R Z4437 u32 32) u96 96),Z5730⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z6905 u70 70),(R Z269 u8 8),(R Z269 u8 8)⟩,Z1936,(R Z3120 u122 122),(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R Z780 u8 8),(R Z7244 u88 88),(R Z780 u8 8),(R Z780 u8 8)⟩,(R u100 Z2285 100),Z3594,Z5233⟩,⟨⟨(R u7 Z1139 7),(R (R Z7477 u52 52) u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2478 u64 64),Z3827,(R (R Z5600 u32 32) u96 96)⟩,⟨⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R Z7730 u52 52) u88 88),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,(R (R Z2821 u117 117) u120 120),(R Z4595 u107 107),Z5763⟩⟩,⟨⟨⟨(R (R u74 (R Z488 u66 66) 74) u76 76),(R (R (R Z6944 u52 52) u70 70) u80 80),(R (R u74 (R Z488 u66 66) 74) u76 76),(R (R u74 (R Z488 u66 66) 74) u76 76)⟩,(R u7 Z1996 7),(R u63 Z3231 63),Z4932⟩,⟨⟨(R u20 Z877 20),Z7269,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2346,Z3663,(R Z5268 u107 107)⟩,⟨⟨(R u90 (R u74 Z1322 74) 90),(R Z7557 u104 104),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,(R Z2556 u117 117),Z3864,(R (R (R Z5620 u32 32) u96 96) u107 107)⟩,⟨⟨Z1706,(R Z7750 u28 28),Z1706,Z1706⟩,(R u57 Z2940 57),(R Z4770 u76 76),(R (R Z5803 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z570 u4 4) u10 10) u28 28),(R (R Z6997 u28 28) u70 70),(R (R (R Z570 u4 4) u10 10) u28 28),(R (R (R Z570 u4 4) u10 10) u28 28)⟩,(R Z2131 u107 107),Z3373,Z5002⟩,⟨⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z7353 u28 28),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,(R u126 Z2384 126),Z3716,(R Z5303 u117 117)⟩,⟨⟨Z1388,(R (R Z7625 u52 52) u104 104),Z1388,Z1388⟩,(R Z2635 u52 52),Z3886,(R (R Z5645 u32 32) u96 96)⟩,⟨⟨(R Z1763 u66 66),(R (R Z7767 u28 28) u119 119),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4822 u76 76) u117 117),(R Z6056 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z6557 u28 28),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7828 u52 52),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4861 u76 76)⟩,⟨⟨(R u7 Z710 7),Z7206,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2245,Z3491,(R Z5032 u117 117)⟩,⟨⟨Z1093,(R (R Z7446 u28 28) u80 80),Z1093,Z1093⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3783,(R (R Z5511 u32 32) u96 96)⟩,⟨⟨(R Z1495 u94 94),(R Z7712 u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u62 Z2777 62),(R (R Z4447 u32 32) u96 96),Z5736⟩⟩,⟨⟨⟨Z387,(R Z6909 u70 70),Z387,Z387⟩,(R (R Z1972 u70 70) u104 104),(R u126 (R u121 Z3157 121) 126),(R Z4887 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z7253 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2310,Z3610,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨Z1235,(R (R Z7486 u52 52) u80 80),Z1235,Z1235⟩,(R (R Z2504 u80 80) u104 104),Z3833,(R (R (R Z5604 u32 32) u96 96) u117 117)⟩,⟨⟨(R u1 Z1666 1),(R Z7735 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2829 56),Z4627,Z5769⟩⟩,⟨⟨⟨Z500,(R Z6962 u70 70),Z500,Z500⟩,(R (R Z2052 u8 8) u36 36),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z897,(R Z7278 u104 104),Z897,Z897⟩,(R u62 Z2354 62),Z3672,(R Z5273 u117 117)⟩,⟨⟨Z1358,(R Z7565 u119 119),Z1358,Z1358⟩,(R Z2584 u52 52),Z3874,(R (R Z5626 u32 32) u96 96)⟩,⟨⟨(R Z1735 u36 36),(R (R Z7754 u28 28) u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2954 121),(R (R Z4775 u76 76) u107 107),Z5818⟩⟩,⟨⟨⟨Z620,(R Z7003 u70 70),Z620,Z620⟩,(R Z2159 u10 10),Z3384,Z5006⟩,⟨⟨Z1032,(R Z7389 u104 104),Z1032,Z1032⟩,(R u126 Z2391 126),Z3735,(R (R Z5433 u32 32) u96 96)⟩,⟨⟨Z1392,(R (R Z7641 u52 52) u88 88),Z1392,Z1392⟩,(R Z2660 u119 119),(R Z4017 u76 76),Z5711⟩,⟨⟨Z1791,Z7778,Z1791,Z1791⟩,(R u57 Z3020 57),(R (R (R (R Z4829 u32 32) u76 76) u96 96) u107 107),Z6248⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6648 u52 52),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z7841 u119 119),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3106,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u7 Z720 7),Z7223,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2252,Z3527,(R Z5038 u117 117)⟩,⟨⟨Z1109,(R (R (R Z7451 u28 28) u52 52) u80 80),Z1109,Z1109⟩,Z2455,Z3789,(R (R Z5515 u32 32) u96 96)⟩,⟨⟨(R u62 Z1510 62),(R (R Z7716 u52 52) u88 88),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u62 (R u56 Z2786 56) 62),Z4527,(R Z5753 u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z6915 u52 52) u70 70),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1976 u70 70) u104 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R u65 Z849 65),Z7257,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2320 u61 61),Z3632,(R (R (R Z5243 u32 32) u96 96) u117 117)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z7517 u88 88) u104 104),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u57 Z2509 57),Z3841,(R (R Z5610 u32 32) u96 96)⟩,⟨⟨(R u65 Z1692 65),(R (R Z7739 u28 28) u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2836 63),(R (R (R Z4738 u32 32) u76 76) u96 96),(R Z5779 u117 117)⟩⟩,⟨⟨⟨Z518,(R Z6979 u70 70),Z518,Z518⟩,(R u57 Z2093 57),Z3319,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z917,Z7287,Z917,Z917⟩,(R u62 Z2362 62),Z3691,Z5285⟩,⟨⟨Z1369,(R (R Z7595 u28 28) u52 52),Z1369,Z1369⟩,(R Z2607 u122 122),Z3878,(R (R Z5632 u32 32) u96 96)⟩,⟨⟨(R u100 Z1741 100),(R (R Z7759 u28 28) u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2958 121),(R Z4779 u76 76),Z5830⟩⟩,⟨⟨⟨Z644,(R (R Z7020 u52 52) u70 70),Z644,Z644⟩,(R u74 Z2166 74),Z3390,(R Z5012 u107 107)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z7406 u80 80) u104 104),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2402,Z3754,(R (R Z5437 u32 32) u96 96)⟩,⟨⟨Z1447,(R (R Z7690 u28 28) u88 88),Z1447,Z1447⟩,Z2694,(R (R Z4201 u32 32) u96 96),(R Z5717 u107 107)⟩,⟨⟨(R u100 (R u68 Z1853 68) 100),(R Z7788 u104 104),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z6276 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6344 u52 52) u80 80),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z7808 u104 104),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,(R u121 Z3046 121),(R Z4851 u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z7035 u70 70) u119 119),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z2194,Z3434,Z5019⟩,⟨⟨Z1077,(R (R Z7436 u80 80) u88 88),Z1077,Z1077⟩,(R u63 Z2413 63),Z3762,Z5457⟩,⟨⟨Z1458,(R (R (R Z7696 u28 28) u88 88) u119 119),Z1458,Z1458⟩,Z2735,(R (R Z4429 u32 32) u96 96),Z5726⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6696 u52 52),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1929,(R (R Z7851 u52 52) u119 119),Z1929,Z1929⟩,Z3117,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z765,(R Z7240 u88 88),Z765,Z765⟩,(R u100 Z2279 100),Z3575,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u94 94),(R (R Z7466 u52 52) u80 80),(R (R (R Z1128 u70 70) u88 88) u94 94),(R (R (R Z1128 u70 70) u88 88) u94 94)⟩,Z2472,Z3808,(R Z5552 u107 107)⟩,⟨⟨(R u63 Z1569 63),(R (R (R Z7725 u52 52) u88 88) u104 104),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u126 Z2815 126),(R Z4575 u117 117),(R Z5759 u107 107)⟩⟩,⟨⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z6931 u70 70) u119 119),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u7 Z1990 7),(R u126 Z3202 126),Z4929⟩,⟨⟨Z859,(R Z7263 u52 52),Z859,Z859⟩,Z2342,Z3645,Z5262⟩,⟨⟨(R u121 Z1279 121),(R Z7534 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2542 121),Z3861,(R (R (R Z5617 u32 32) u96 96) u107 107)⟩,⟨⟨(R u65 Z1701 65),(R Z7745 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u56 Z2902 56) u64 64),(R Z4744 u76 76),(R Z5796 u107 107)⟩⟩,⟨⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R Z6993 u28 28) u70 70),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,(R u121 Z2119 121),Z3339,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z7305 u52 52) u80 80),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u126 Z2377 126),Z3712,(R Z5294 u117 117)⟩,⟨⟨Z1381,Z7601,Z1381,Z1381⟩,Z2613,Z3883,(R (R (R Z5639 u32 32) u96 96) u117 117)⟩,⟨⟨(R u100 Z1750 100),(R (R Z7764 u28 28) u52 52),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2963 121),(R (R Z4817 u76 76) u107 107),(R Z5848 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6524 u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1879,(R Z7822 u119 119),Z1879,Z1879⟩,(R (R Z3092 u52 52) u64 64),(R Z4857 u76 76)⟩,⟨⟨(R u74 Z685 74),(R Z7198 u80 80),(R u74 Z685 74),(R u74 Z685 74)⟩,Z2212,Z3445,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨Z1082,(R (R (R Z7443 u80 80) u88 88) u119 119),Z1082,Z1082⟩,Z2423,Z3778,(R Z5474 u107 107)⟩,⟨⟨(R Z1472 u61 61),(R Z7702 u88 88),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2744 u61 61),(R (R Z4439 u32 32) u96 96),Z5732⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z6906 u70 70) u88 88),(R Z270 u8 8),(R Z270 u8 8)⟩,Z1937,(R Z3121 u122 122),(R Z4881 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z7245 u88 88),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2295,Z3596,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z7481 u52 52) u80 80) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2480 u64 64),Z3828,(R (R Z5601 u32 32) u96 96)⟩,⟨⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R Z7731 u88 88) u119 119),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,(R u56 Z2826 56),(R (R Z4607 u107 107) u117 117),(R Z5764 u117 117)⟩⟩,⟨⟨⟨Z493,(R Z6950 u70 70),Z493,Z493⟩,(R u7 Z1997 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4933 u117 117)⟩,⟨⟨(R u20 Z880 20),(R Z7270 u52 52),(R u20 Z880 20),(R u20 Z880 20)⟩,Z2347,Z3665,Z5269⟩,⟨⟨(R u90 (R u74 Z1328 74) 90),(R (R Z7559 u52 52) u104 104),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,Z2560,Z3866,(R (R (R (R Z5621 u32 32) u96 96) u107 107) u117 117)⟩,⟨⟨Z1712,(R Z7751 u28 28),Z1712,Z1712⟩,(R u57 Z2945 57),(R (R (R Z4771 u32 32) u76 76) u96 96),(R (R Z5807 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z572 u4 4) u10 10) u28 28),(R (R Z6998 u28 28) u70 70),(R (R (R Z572 u4 4) u10 10) u28 28),(R (R (R Z572 u4 4) u10 10) u28 28)⟩,Z2136,Z3375,(R Z5003 u107 107)⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R Z7360 u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,(R u126 Z2386 126),Z3719,(R Z5308 u117 117)⟩,⟨⟨Z1389,Z7627,Z1389,Z1389⟩,Z2643,(R Z3993 u76 76),(R (R (R Z5648 u32 32) u96 96) u117 117)⟩,⟨⟨(R Z1787 u36 36),(R (R (R Z7768 u28 28) u52 52) u119 119),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4824 u76 76),(R (R Z6060 u70 70) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6584 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z7829 u119 119),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3102,(R Z4863 u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z7210 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2246,Z3512,Z5034⟩,⟨⟨Z1098,(R (R (R Z7448 u28 28) u80 80) u104 104),Z1098,Z1098⟩,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z3784,(R (R (R Z5512 u32 32) u96 96) u107 107)⟩,⟨⟨(R Z1496 u94 94),(R (R Z7713 u88 88) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u62 Z2780 62),(R (R Z4451 u32 32) u96 96),(R Z5739 u117 117)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6911 u70 70),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1973 u70 70) u104 104),(R u62 Z3191 62),(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z7254 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2316 u61 61),Z3611,(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z7488 u52 52) u80 80) u119 119),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2505 u80 80) u104 104),Z3835,(R (R Z5606 u32 32) u96 96)⟩,⟨⟨(R u1 Z1668 1),(R (R Z7736 u28 28) u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u63 (R u56 Z2830 56) 63),(R Z4635 u117 117),(R Z5770 u117 117)⟩⟩,⟨⟨⟨Z503,(R (R Z6972 u28 28) u70 70),Z503,Z503⟩,Z2083,(R u126 Z3302 126),Z4971⟩,⟨⟨(R u90 Z899 90),(R Z7283 u104 104),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u62 Z2356 62),Z3677,(R Z5277 u107 107)⟩,⟨⟨(R Z1363 u28 28),(R (R Z7578 u28 28) u88 88),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2585,Z3875,(R (R Z5627 u32 32) u96 96)⟩,⟨⟨(R Z1736 u36 36),(R Z7755 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u121 Z2955 121),(R Z4776 u76 76),(R Z5819 u117 117)⟩⟩,⟨⟨⟨Z631,(R Z7005 u70 70),Z631,Z631⟩,(R Z2160 u10 10),Z3385,Z5007⟩,⟨⟨Z1044,(R (R Z7390 u52 52) u104 104),Z1044,Z1044⟩,(R u126 Z2393 126),Z3737,(R (R (R Z5434 u32 32) u96 96) u107 107)⟩,⟨⟨Z1393,(R (R Z7650 u28 28) u52 52),Z1393,Z1393⟩,(R Z2661 u119 119),(R Z4021 u76 76),Z5712⟩,⟨⟨(R u100 Z1794 100),Z7779,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z3021 57),(R (R (R Z4830 u32 32) u76 76) u96 96),(R Z6252 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6672 u119 119),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1924,(R (R Z7844 u52 52) u104 104),Z1924,Z1924⟩,Z3107,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z7225 u52 52),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2254,Z3528,Z5040⟩,⟨⟨(R (R (R Z1123 u70 70) u88 88) u94 94),(R (R Z7456 u80 80) u104 104),(R (R (R Z1123 u70 70) u88 88) u94 94),(R (R (R Z1123 u70 70) u88 88) u94 94)⟩,Z2456,Z3801,(R (R Z5516 u32 32) u96 96)⟩,⟨⟨(R u62 Z1520 62),(R Z7719 u88 88),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u62 (R u56 Z2787 56) 62),Z4565,(R Z5754 u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),(R Z6920 u70 70),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u7 Z1981 7),(R u126 Z3195 126),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),Z7258,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2321 u61 61),Z3633,(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z7520 u52 52) u88 88),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u57 Z2512 57),Z3854,(R (R Z5611 u32 32) u96 96)⟩,⟨⟨(R u65 Z1694 65),(R (R Z7740 u28 28) u119 119),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2881 56),(R Z4740 u76 76),(R Z5784 u117 117)⟩⟩,⟨⟨⟨Z519,(R (R Z6980 u52 52) u70 70),Z519,Z519⟩,(R u57 Z2095 57),Z3327,(R (R (R Z4982 u32 32) u96 96) u107 107)⟩,⟨⟨(R u20 Z926 20),(R Z7288 u52 52),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u62 Z2364 62),Z3696,Z5287⟩,⟨⟨Z1372,(R (R Z7596 u28 28) u119 119),Z1372,Z1372⟩,(R Z2608 u122 122),Z3879,(R (R Z5633 u32 32) u96 96)⟩,⟨⟨Z1743,(R (R Z7760 u28 28) u104 104),Z1743,Z1743⟩,(R u121 Z2959 121),(R (R Z4780 u76 76) u117 117),(R Z5833 u117 117)⟩⟩,⟨⟨⟨(R (R Z646 u69 69) u79 79),(R Z7024 u70 70),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u74 Z2169 74),Z3424,Z5013⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z7409 u52 52) u80 80),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R u63 Z2404 63),Z3756,(R (R Z5438 u32 32) u96 96)⟩,⟨⟨Z1448,(R (R (R Z7692 u28 28) u88 88) u104 104),Z1448,Z1448⟩,(R u100 Z2695 100),(R (R Z4203 u32 32) u96 96),(R Z5718 u107 107)⟩,⟨⟨(R u100 (R u68 Z1854 68) 100),(R (R Z7789 u52 52) u104 104),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,(R u63 (R u57 Z3031 57) 63),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),(R Z6292 u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18786 ok18786)
