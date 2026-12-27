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
private def s17886 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1130507970409906202) (lf 155655) (lf 155655)) (node (lf 7449468971) (lf 999913478297469008) (lf 7449468971) (lf 7449468971)) (lf 66526426767385) (lf 3285391)) (node (node (lf 385041) (lf 7010429357724455305228) (lf 385041) (lf 385041)) (lf 1414164371814629402) (lf 15504023779) (lf 15302492184)) (node (node (lf 10604437650) (lf 855785094202769428) (lf 10604437650) (lf 10604437650)) (lf 127007486189767) (lf 974903) (lf 15302230102)) (node (node (lf 1318945) (lf 972874287273410592) (lf 1318945) (lf 1318945)) (lf 16040714443) (lf 3522841) (lf 126457528238166))) (node (node (node (lf 873787397950750852) (lf 1130512369261789222) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318457409680) (lf 127557845844056) (lf 97318457409680) (lf 97318457409680)) (lf 9224371956933029675162) (lf 3506559)) (node (node (lf 1187857) (lf 7231817308207136849932) (lf 1187857) (lf 1187857)) (lf 105015844126878) (lf 131407277777095) (lf 125358956036120)) (node (node (lf 102814874558611) (lf 1044923084546768918) (lf 102814874558611) (lf 102814874558611)) (lf 128107132035271) (lf 141303956054201) (lf 1026922981836144694)) (node (node (lf 11208532131) (lf 1044942876427452448) (lf 11208532131) (lf 11208532131)) (lf 1008921229322158224) (lf 3359035) (lf 9150593983432754987092))) (node (node (node (lf 13221666949) (lf 138002266718282) (lf 13221666949) (lf 13221666949)) (node (lf 12416491669) (lf 8191327250706466537534) (lf 12416491669) (lf 12416491669)) (lf 6510338139) (lf 1138774)) (node (node (lf 1812111379) (lf 127555697999884) (lf 1812111379) (lf 1812111379)) (lf 14161600707) (lf 128108608659657) (lf 100066027552796)) (node (node (lf 88521223397525) (lf 7305766419586253045782) (lf 88521223397525) (lf 88521223397525)) (lf 1486230763019452426) (lf 210014640521278) (lf 8486484158687564480566)) (node (node (lf 125905692565637) (lf 882806693175001126) (lf 125905692565637) (lf 125905692565637)) (lf 117112149942421) (lf 3227975) (lf 8486511200076538052698))) (node (node (node (lf 1269899) (lf 1130525565817438282) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 1044953874765119568) (lf 101717107859607) (lf 101717107859607)) (lf 1585320401457315872) (lf 837769590141796376)) (node (node (lf 83418980732527781374738436) (lf 7969687075554907602964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 125907571875973) (lf 679987) (lf 126454307012636)) (node (node (lf 2080595991) (lf 7305631313796454940698) (lf 2080595991) (lf 2080595991)) (lf 1695823) (lf 3326221) (lf 8486511182484352008250)) (node (node (lf 6862972516324592599178) (lf 114361558761552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 66526426882133) (lf 3424599) (lf 138000521592844)))) (node (node (node (node (lf 548899) (lf 1130496975696117792) (lf 548899) (lf 548899)) (node (lf 11879702699) (lf 127558248431710) (lf 11879702699) (lf 11879702699)) (lf 136904298930389) (lf 3408249)) (node (node (lf 81605370723245044590002182) (lf 7674512144379207122956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1126004372998078618) (lf 15504007331) (lf 1008922871206674456)) (node (node (lf 18143619768341) (lf 7674701299961603538964) (lf 18143619768341) (lf 18143619768341)) (lf 126457663258823) (lf 16577781943) (lf 1035947772606201946)) (node (node (lf 6509830169) (lf 882806692772347936) (lf 6509830169) (lf 6509830169)) (lf 8781650092566125297862) (lf 3375389) (lf 1867980))) (node (node (node (lf 4630618117) (lf 1130534359494672422) (lf 4630618117) (lf 4630618117)) (node (lf 1499315) (lf 130857454469230) (lf 1499315) (lf 1499315)) (lf 14832853205) (lf 1409163)) (node (node (lf 1187981) (lf 792721504742932492) (lf 1187981) (lf 1187981)) (lf 21475344416) (lf 131407143526567) (lf 1035951066443415576)) (node (node (lf 120409073868947) (lf 882802294054748182) (lf 120409073868947) (lf 120409073868947)) (lf 128107132035269) (lf 1153058410315055288) (lf 112162400550966)) (node (node (lf 11476983971) (lf 8191291205416773091360) (lf 11476983971) (lf 11476983971)) (lf 14698586323) (lf 3440961) (lf 136353669906516))) (node (node (node (lf 581639) (lf 1130512370872401982) (lf 581639) (lf 581639)) (node (lf 11946721428) (lf 1071984267414585406) (lf 11946721428) (lf 11946721428)) (lf 123160269373646) (lf 900805692213133336)) (node (node (lf 12013707411) (lf 7674737324360576057356) (lf 12013707411) (lf 12013707411)) (lf 1613893) (lf 136355080093896) (lf 7822320292945868685340)) (node (node (lf 88521223348365) (lf 1044939577221431318) (lf 88521223348365) (lf 88521223348365)) (lf 981897982156300426) (lf 3187075) (lf 126456051843126)) (node (node (lf 88859811120685952352403462) (lf 972878685722574886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 972894631594852500) (lf 3162443) (lf 1117018066544164954))) (node (node (node (lf 9887580933094851559428) (lf 138004280246352) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105015642742935) (lf 1044957173836922968) (lf 105015642742935) (lf 105015642742935)) (lf 123710025179297) (lf 1008906378532012056)) (node (node (lf 10537312389) (lf 7305631310497920057364) (lf 10537312389) (lf 10537312389)) (lf 125908377182341) (lf 2023603) (lf 981884785868357686)) (node (node (lf 6375596055) (lf 1044923084815204378) (lf 6375596055) (lf 6375596055)) (lf 7449747535) (lf 3260687) (lf 954875284611039304)) (node (node (lf 97318390292645) (lf 936853187909517374) (lf 97318390292645) (lf 97318390292645)) (lf 53332287348761) (lf 3342681) (lf 1130488178797658132)))) (node (node (node (node (lf 1335429) (lf 1130514567882424352) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 127556101013566) (lf 11745452199) (lf 11745452199)) (lf 1794139) (lf 3539321)) (node (node (lf 1695889) (lf 8781316788803793485836) (lf 1695889) (lf 1695889)) (lf 4228341815) (lf 127558718603428) (lf 1117009263874179096)) (node (node (lf 1261056275853262868) (lf 8191291198819703324692) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 48933166964805) (lf 25233924184) (lf 1867948)) (node (node (lf 1008894837821505680) (lf 127555698163744) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 123709085573325) (lf 3244321) (lf 125358553350228))) (node (node (node (lf 1155205) (lf 1130512369530224682) (lf 1155205) (lf 1155205)) (node (lf 12550856883) (lf 1044942878440718398) (lf 12550856883) (lf 12550856883)) (lf 15101305037) (lf 1008908577555300359)) (node (node (lf 1319057) (lf 7305631306099873546252) (lf 1319057) (lf 1319057)) (lf 4765294659) (lf 135805189808295) (lf 1867800)) (node (node (lf 8043618171440365453450) (lf 972874286602321942) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 15638012101) (lf 2056379) (lf 8265096208204882935862)) (node (node (lf 15235113123) (lf 1044957170078826528) (lf 15235113123) (lf 15235113123)) (lf 14698569875) (lf 3547567) (lf 125359358738518))) (node (node (node (lf 1638532) (lf 138004280098878) (lf 1638532) (lf 1638532)) (node (lf 11437260579116744491030) (lf 8191327254005001420868) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 123160269275294) (lf 125354794778648)) (node (node (lf 12013756563) (lf 1071984264059142156) (lf 12013756563) (lf 12013756563)) (lf 125907571876035) (lf 909359) (lf 10469687324)) (node (node (lf 990879889489084556) (lf 1044946174291296278) (lf 990879889489084556) (lf 990879889489084556)) (lf 114912724082829) (lf 3260675) (lf 954865381355978810)) (node (node (lf 126455515504802) (lf 7969849215037097885734) (lf 126455515504802) (lf 126455515504802)) (lf 52232775720983) (lf 3178833) (lf 15302656096))) (node (node (node (lf 95118293082253) (lf 138004683096174) (lf 95118293082253) (lf 95118293082253)) (lf 9076653869361651925158) (lf 123709622460577) (lf 12482723864)) (node (node (lf 1237015) (lf 1044923084412551188) (lf 1237015) (lf 1237015)) (lf 8412670172896167501956) (lf 1859795) (lf 981886984891613242)) (node (node (lf 12819112095) (lf 1044949473094664218) (lf 12819112095) (lf 12819112095)) (lf 6375989319) (lf 3227925) (lf 116561655005256)) (node (node (lf 792728653582860428) (lf 972885283463430212) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332287332425) (lf 3318163) (lf 1130507970141470742)))) (node (node (node (node (lf 1597579) (lf 1130496976098770982) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 127556637884486) (lf 16040452263) (lf 16040452263)) (lf 122610245066955) (lf 3359103)) (node (node (lf 1433759) (lf 7969669056758351577100) (lf 1433759) (lf 1433759)) (lf 105015911309471) (lf 1892455) (lf 126450683002904)) (node (node (lf 50031738740763) (lf 828750302432985110) (lf 50031738740763) (lf 50031738740763)) (lf 119310502125765) (lf 136905775456441) (lf 7822257256844736544822)) (node (node (lf 123156108116112) (lf 1044939577892519968) (lf 123156108116112) (lf 123156108116112)) (lf 123709085524113) (lf 3457321) (lf 8486484175180238897236))) (node (node (node (lf 10000375941) (lf 1130534359763107882) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 1044943977952362558) (lf 12550824083) (lf 12550824083)) (lf 14832738461) (lf 119860458774618)) (node (node (lf 14027071633) (lf 101166882062348) (lf 14027071633) (lf 14027071633)) (lf 13624713411) (lf 9076843046387410583718) (lf 6863008536317934354460)) (node (node (lf 18143888236557) (lf 972878684648833046) (lf 18143888236557) (lf 18143888236557)) (lf 15638143177) (lf 17181917404) (lf 981884780365398070)) (node (node (lf 125905692565667) (lf 1044939578160955428) (lf 125905692565667) (lf 125905692565667)) (lf 1531272257522515988) (lf 3260741) (lf 126459138850902))) (node (node (node (lf 221195) (lf 1130525565549002822) (lf 221195) (lf 221195)) (node (lf 101717107957927) (lf 1044949476047454278) (lf 101717107957927) (lf 101717107957927)) (lf 53332690018337) (lf 11543429144)) (node (node (lf 46730922074131) (lf 7010456383720266088468) (lf 46730922074131) (lf 46730922074131)) (lf 125907840344261) (lf 131407076245678) (lf 1026943870812553244)) (node (node (lf 2214846491) (lf 1071984264730230806) (lf 2214846491) (lf 2214846491)) (lf 936861435992506508) (lf 3383707) (lf 8265123232001670463546)) (node (node (lf 10994520702000933650442) (lf 1044949473899970598) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 103367511432038939215151126) (lf 3391829) (lf 1130484879725854732))) (node (node (node (lf 112711552966797) (lf 6124985642184786214924) (lf 112711552966797) (lf 112711552966797)) (lf 9076653868811560468630) (lf 9445746397716005191840) (lf 13422362648)) (node (node (lf 84023517546404981246148614) (lf 855780696156258324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 98531217785703672605851654) (lf 991351) (lf 116559775973460)) (node (node (lf 14966579355) (lf 855780696961564704) (lf 14966579355) (lf 14966579355)) (lf 14966989007) (lf 3211543) (lf 1117002666804428872)) (node (node (lf 96768634421388) (lf 999907980739330118) (lf 96768634421388) (lf 96768634421388)) (lf 48933972287513) (lf 3490145) (lf 1130491477735243802))))) (node (node (node (node (node (lf 155659) (lf 1130525562596212762) (lf 155659) (lf 155659)) (node (lf 4228243495) (lf 127557308907600) (lf 4228243495) (lf 4228243495)) (lf 103971162662587912732344344) (lf 3482023)) (node (node (lf 647185) (lf 7231790286609372577804) (lf 647185) (lf 647185)) (lf 105015911211163) (lf 15369789635) (lf 1671192)) (node (node (lf 12215050386) (lf 127555698065428) (lf 12215050386) (lf 12215050386)) (lf 113263121064130) (lf 7986667575) (lf 126455380754518)) (node (node (lf 2214830105) (lf 999895885037682720) (lf 2214830105) (lf 2214830105)) (lf 14966972615) (lf 3162395) (lf 1035947774753685594))) (node (node (node (lf 1089541) (lf 1130514568285077542) (lf 1089541) (lf 1089541)) (node (lf 11879694480) (lf 1071975470918910040) (lf 11879694480) (lf 11879694480)) (lf 9224362949183415074970) (lf 3539327)) (node (node (lf 2214731789) (lf 7305604284502109274124) (lf 2214731789) (lf 2214731789)) (lf 105015575691422) (lf 131407277777063) (lf 1035947767908483096)) (node (node (lf 120407060603027) (lf 792724803948953622) (lf 120407060603027) (lf 120407060603027)) (lf 14027399367) (lf 136904835801273) (lf 8486340043499488362550)) (node (node (lf 11476967587) (lf 1044943975939096608) (lf 11476967587) (lf 11476967587)) (lf 5839167571) (lf 3350935) (lf 1035953272848695380))) (node (node (node (lf 13221798021) (lf 138002669371472) (lf 13221798021) (lf 13221798021)) (node (lf 12349489316) (lf 1044953873557159998) (lf 12349489316) (lf 12349489316)) (lf 6510338135) (lf 16644137080)) (node (node (lf 1812127763) (lf 7674701295563557027852) (lf 1812127763) (lf 1812127763)) (lf 15235342531) (lf 136904835915977) (lf 8043618171436002656284)) (node (node (lf 88521223397517) (lf 7674701301061115166742) (lf 88521223397517) (lf 88521223397517)) (lf 120410282221763) (lf 17249018081) (lf 119858981978166)) (node (node (lf 15369281669) (lf 891813892429758502) (lf 15369281669) (lf 15369281669)) (lf 121510330671253) (lf 3260743) (lf 123159932829786))) (node (node (node (lf 1400971) (lf 1130534361910591562) (lf 1400971) (lf 1400971)) (node (lf 105015642841255) (lf 8781623070961850581072) (lf 105015642841255) (lf 105015642841255)) (lf 1585320401054597152) (lf 954863182198259736)) (node (node (lf 10182981044251920580612) (lf 828750302298767380) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 125908377247941) (lf 2056439) (lf 136349911810076)) (node (node (lf 4228112411) (lf 7674566195271317061658) (lf 4228112411) (lf 4228112411)) (lf 5436465227) (lf 3162383) (lf 9150593969139103825978)) (node (node (lf 783720904639398026) (lf 118759605272664) (lf 783720904639398026) (lf 783720904639398026)) (lf 48934106603545) (lf 3490135) (lf 1130507969470382092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138000521756704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702695) (lf 130857454403694) (lf 11879702695) (lf 11879702695)) (lf 136903762026697) (lf 3424633)) (node (node (lf 1187979) (lf 7969660049559096819724) (lf 1187979) (lf 1187979)) (lf 1126004372998013082) (lf 1035953273856082082) (lf 125358553333784)) (node (node (lf 48929945346069) (lf 7969849205141493235732) (lf 48929945346069) (lf 48929945346069)) (lf 126457663250626) (lf 2039929) (lf 14631141466)) (node (node (lf 87046200935750735069642768) (lf 891813892027105312) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1712209) (lf 3391773) (lf 16644669560))) (node (node (node (lf 2483200005) (lf 138000521838634) (lf 2483200005) (lf 2483200005)) (node (lf 1532083) (lf 7305793463174249873470) (lf 1532083) (lf 1532083)) (lf 14832853197) (lf 837769595577647158)) (node (node (lf 10805715085) (lf 828750301761896460) (lf 10805715085) (lf 10805715085)) (lf 21475344416) (lf 127008828350631) (lf 15033171992)) (node (node (lf 6862900449933387776138) (lf 891809493309505558) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 14027399365) (lf 1121531562716496056) (lf 1008918478931623990)) (node (node (lf 12013854883) (lf 1044949473497317408) (lf 12013854883) (lf 12013854883)) (lf 14295916739) (lf 3473729) (lf 125358956036182))) (node (node (node (lf 1179780) (lf 1130514569895690302) (lf 1179780) (lf 1179780)) (node (lf 12349374612) (lf 1044943978355015748) (lf 12349374612) (lf 12349374612)) (lf 1008928926708908190) (lf 954848888546885656)) (node (node (lf 14161191059) (lf 1044943974596919308) (lf 14161191059) (lf 14161191059)) (lf 11953868501719538221060) (lf 136355080077512) (lf 8265096193911231774748)) (node (node (lf 121506840682637) (lf 7674728322658879438870) (lf 121506840682637) (lf 121506840682637)) (lf 981896882577490058) (lf 3219847) (lf 136351656640566)) (node (node (lf 127005875298467) (lf 999900283486847014) (lf 127005875298467) (lf 127005875298467)) (lf 990909030104334484) (lf 3195211) (lf 126458467762266))) (node (node (node (lf 9887580933094851559428) (lf 1130534362313244752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 135802505322647) (lf 141302345490641) (lf 125356539822104)) (node (node (lf 14295474325) (lf 7674566191972782178324) (lf 14295474325) (lf 14295474325)) (lf 8412670172896167502018) (lf 2056419) (lf 1008906383632629814)) (node (node (lf 6375858207) (lf 828753601236353050) (lf 6375858207) (lf 6375858207)) (lf 5302214727) (lf 3326223) (lf 1008918480139583560)) (node (node (lf 97318390292621) (lf 972881984928546878) (lf 97318390292621) (lf 97318390292621)) (lf 66526426882121) (lf 3391835) (lf 1130491477332590612)))) (node (node (node (node (lf 1597573) (lf 1130525562998865952) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 891820490707484740) (lf 12819226795) (lf 12819226795)) (lf 52232909840411) (lf 3187075)) (node (node (lf 1302667) (lf 792716007184711692) (lf 1302667) (lf 1302667)) (lf 516155) (lf 1044961022799544484) (lf 119852807929880)) (node (node (lf 1261056276323049492) (lf 1044949472692011028) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 48933703852103) (lf 141303956300009) (lf 15436447846)) (node (node (lf 123156108132508) (lf 7674701306558673305632) (lf 123156108132508) (lf 123156108132508)) (lf 123709085573321) (lf 3277089) (lf 14227783764))) (node (node (node (lf 1220741) (lf 1130514568553513002) (lf 1220741) (lf 1220741)) (node (lf 12282388643) (lf 7674737351848366751806) (lf 12282388643) (lf 12282388643)) (lf 15101304989) (lf 12482723847)) (node (node (lf 1450129) (lf 7674566187574735667212) (lf 1450129) (lf 1450129)) (lf 5033730115) (lf 9076870068535266394310) (lf 954857689472204828)) (node (node (lf 8043618172539877081226) (lf 999895884366594070) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 128107668971721) (lf 2105595) (lf 1026937275487518774)) (node (node (lf 8338730055520019054755) (lf 1071984265401319456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1744981) (lf 3178821) (lf 1035951066443415638))) (node (node (node (lf 1638544) (lf 1130534361105285182) (lf 1638544) (lf 1638544)) (node (lf 11437512784544503578662) (lf 1044953873959813188) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610177917086) (lf 1035913683047514136)) (node (node (lf 14161240211) (lf 7010438369321756573716) (lf 14161240211) (lf 14161240211)) (lf 125907840311491) (lf 16040902862) (lf 1026940572277620764)) (node (node (lf 990878240020267148) (lf 7969930271034297679894) (lf 990878240020267148) (lf 990878240020267148)) (lf 112713566560397) (lf 3318163) (lf 8486457139288823463994)) (node (node (lf 126456052375714) (lf 8191210143922015158310) (lf 126456052375714) (lf 126456052375714)) (lf 48934106488855) (lf 3211601) (lf 136354475212896))) (node (node (node (lf 95118293049477) (lf 5534689831825006821388) (lf 95118293049477) (lf 95118293049477)) (lf 9076653869361651925142) (lf 141302345375905) (lf 954873077803057176)) (node (node (lf 47832447000599) (lf 7010501419716539875348) (lf 47832447000599) (lf 47832447000599)) (lf 1630279) (lf 1859763) (lf 1008908582655885370)) (node (node (lf 14966595743) (lf 1044953871141240858) (lf 14966595743) (lf 14966595743)) (lf 7449731143) (lf 3277077) (lf 9150539933640156676168)) (node (node (lf 96768634470564) (lf 909835988191756358) (lf 96768634470564) (lf 96768634470564)) (lf 66526963769429) (lf 3375457) (lf 1130514567211335702)))) (node (node (node (node (lf 1335443) (lf 138000521805862) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 1071965575314260038) (lf 16040583343) (lf 16040583343)) (lf 122610245001371) (lf 3383707)) (node (node (lf 1695903) (lf 6125012663782550487052) (lf 1695903) (lf 1695903)) (lf 860289795624386718) (lf 61029808136231) (lf 704536)) (node (node (lf 85231410240267290920763402) (lf 7305631311597431685142) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 128106595147973) (lf 136905775325369) (lf 837769592020877366)) (node (node (lf 2617548835) (lf 7674728328156437577760) (lf 2617548835) (lf 2617548835)) (lf 8265082710607389065360) (lf 3195179) (lf 9150566961834990714964))) (node (node (node (lf 11074117765) (lf 16845832368) (lf 11074117765) (lf 11074117765)) (node (lf 12416606373) (lf 7969930293024530235454) (lf 12416606373) (lf 12416606373)) (lf 8265136760400524181660) (lf 136353133191288)) (node (node (lf 14027202705) (lf 855780695619387404) (lf 14027202705) (lf 14027202705)) (lf 14161584323) (lf 9076870068535266164902) (lf 7822239228152575868956)) (node (node (lf 15944730714125) (lf 127555698081814) (lf 15944730714125) (lf 15944730714125)) (lf 8560262142083443769540) (lf 7449862207) (lf 12214517814)) (node (node (lf 15369281699) (lf 828755801064947750) (lf 15369281699) (lf 15369281699)) (lf 1531272257522401300) (lf 3342661) (lf 1867862))) (node (node (node (lf 352267) (lf 138004280164422) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 1044953874094030918) (lf 105015777091751) (lf 105015777091751)) (lf 53332689952801) (lf 119858310889496)) (node (node (lf 46731190542357) (lf 7231817312605183361044) (lf 46731190542357) (lf 46731190542357)) (lf 112713432342661) (lf 131407076245678) (lf 8486511165991677591580)) (node (node (lf 2214846487) (lf 828750302701420570) (lf 2214846487) (lf 2214846487)) (lf 990906280989769868) (lf 3178765) (lf 1026940574290886714)) (node (node (lf 10994520702000933650442) (lf 104465954111550) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1777753) (lf 3424597) (lf 1130488178260787212))) (node (node (node (lf 6346382602072256233604) (lf 6272559594774731063308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 16711622839) (lf 9445746397716005126304) (lf 1117002666804314136)) (node (node (lf 84023517546408279848181766) (lf 936845489449074708) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 98531217821735768226848774) (lf 8121147447) (lf 1008922876307046484)) (node (node (lf 12819095703) (lf 882802294725836832) (lf 12819095703) (lf 12819095703)) (lf 16040730831) (lf 3227927) (lf 126457259802696)) (node (node (lf 1433647) (lf 127556637818950) (lf 1433647) (lf 1433647)) (lf 66526426865689) (lf 3514795) (lf 1130493676758532122))))) (node (node (node (node (node (lf 548875) (lf 1130534358689366042) (lf 548875) (lf 548875)) (node (lf 7449468967) (lf 999917876343980120) (lf 7449468967) (lf 7449468967)) (lf 103972048137830297449857048) (lf 3252619)) (node (node (lf 385031) (lf 7305577262904345001996) (lf 385031) (lf 385031)) (lf 102816351084699) (lf 15369789603) (lf 136353133035544)) (node (node (lf 12215107735) (lf 7231979442191768993812) (lf 12215107735) (lf 12215107735)) (lf 1035941177416278210) (lf 16712130791) (lf 1008926174841929818)) (node (node (lf 53328528777241) (lf 127555161292832) (lf 53328528777241) (lf 53328528777241)) (lf 16040714439) (lf 3195163) (lf 14631403610))) (node (node (node (lf 1409392645) (lf 1130517866820010022) (lf 1409392645) (lf 1409392645)) (node (lf 11879678096) (lf 127558248497246) (lf 11879678096) (lf 11879678096)) (lf 9224371956382669815962) (lf 85771235328007)) (node (node (lf 5435957261) (lf 7674539165976971395084) (lf 5435957261) (lf 5435957261)) (lf 860289795624386718) (lf 135805324288167) (lf 14630469656)) (node (node (lf 120409073885339) (lf 828753600967917590) (lf 120409073885339) (lf 120409073885339)) (lf 14564270279) (lf 1153058410315186392) (lf 102266795671606)) (node (node (lf 12013838499) (lf 1044946174962384928) (lf 12013838499) (lf 12013838499)) (lf 6107603027) (lf 3375425) (lf 15302557780))) (node (node (node (lf 188423) (lf 138003608895582) (lf 188423) (lf 188423)) (node (lf 12349489300) (lf 8781623061066245931070) (lf 12349489300) (lf 12349489300)) (lf 6376087639) (lf 94568469200920)) (node (node (lf 10134659219) (lf 7969849200743446724620) (lf 10134659219) (lf 10134659219)) (lf 14161633475) (lf 136904835899593) (lf 8264979100320919928860)) (node (node (lf 86322065875085) (lf 7969849206241004863510) (lf 86322065875085) (lf 86322065875085)) (lf 8043708269824413548682) (lf 17249009888) (lf 8486511180285328752694)) (node (node (lf 1026915284114751620) (lf 909828290939273254) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 990910679573217476) (lf 3293511) (lf 1035953273251348570))) (node (node (node (lf 1663115) (lf 1130522267685158992) (lf 1663115) (lf 1663115)) (node (lf 105015642841239) (lf 1044957173300052048) (lf 105015642841239) (lf 105015642841239)) (lf 123710025212113) (lf 100061329932312)) (node (node (lf 10537312403) (lf 7010483405318030360596) (lf 10537312403) (lf 10537312403)) (lf 117111747289221) (lf 2023651) (lf 837769597792239670)) (node (node (lf 6375596059) (lf 7969714100451206758426) (lf 6375596059) (lf 6375596059)) (lf 5436465223) (lf 3211535) (lf 126456320278586)) (node (node (lf 837765199746654346) (lf 15570763952) (lf 837765199746654346) (lf 837765199746654346)) (lf 53332287348809) (lf 3178841) (lf 1130525561656688652)))) (node (node (node (node (lf 1138821) (lf 1130507970812559392) (lf 1138821) (lf 1138821)) (node (lf 12819243183) (lf 972881985465417790) (lf 12819243183) (lf 12819243183)) (lf 136904298930377) (lf 3449251)) (node (node (lf 1302673) (lf 8191020978444014092300) (lf 1302673) (lf 1302673)) (lf 1126002723126591642) (lf 128108474179749) (lf 1035944469373550616)) (node (node (lf 48930482233367) (lf 1044939577087213588) (lf 48930482233367) (lf 48930482233367)) (lf 1646665) (lf 206716307161176) (lf 125359359361120)) (node (node (lf 123705863938193) (lf 936849888300892192) (lf 123705863938193) (lf 123705863938193)) (lf 6510223433) (lf 3178785) (lf 981901273039814740))) (node (node (node (lf 4630683653) (lf 1130507971483648042) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 7674728344649111994430) (lf 1466531) (lf 1466531)) (lf 14832853149) (lf 981884783653765174)) (node (node (lf 11879456909) (lf 7010483400919983849484) (lf 11879456909) (lf 11879456909)) (lf 2621472) (lf 135805726941351) (lf 1117015860944044056)) (node (node (lf 8043492070650799079562) (lf 909823891819020310) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 128107668906181) (lf 1153058409375531192) (lf 125358017265718)) (node (node (lf 15235080355) (lf 8191327234213792120864) (lf 15235080355) (lf 15235080355)) (lf 14295916691) (lf 3506497) (lf 1035947767908483158))) (node (node (node (lf 13422952580) (lf 1130517868430622782) (lf 13422952580) (lf 13422952580)) (node (lf 1499191) (lf 8191291225207982391364) (lf 1499191) (lf 1499191)) (lf 123160269373598) (lf 85767678558232)) (node (node (lf 10403111059) (lf 1044949472155140108) (lf 10403111059) (lf 10403111059)) (lf 1459212463588810756) (lf 1957999) (lf 8486457122796149047324)) (node (node (lf 720662262378037388) (lf 7969885235038023893014) (lf 720662262378037388) (lf 720662262378037388)) (lf 981897982089117834) (lf 3227907) (lf 981896881435787322)) (node (node (lf 127005875364007) (lf 127555698212902) (lf 127005875364007) (lf 127005875364007)) (lf 990910679573102740) (lf 3244363) (lf 136354072559706))) (node (node (node (lf 1206973497100812292) (lf 138004280311896) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 135801968320663) (lf 123710025113761) (lf 12214255640)) (node (node (lf 14295408773) (lf 7969714097152671875092) (lf 14295408773) (lf 14295408773)) (lf 7822338331541218279556) (lf 2056403) (lf 125356540788790)) (node (node (lf 10805829787) (lf 1044928582373425178) (lf 10805829787) (lf 10805829787)) (lf 6375989323) (lf 3178773) (lf 954873077937373256)) (node (node (lf 95119232770189) (lf 999903582692819006) (lf 95119232770189) (lf 95119232770189)) (lf 48934106505241) (lf 3440987) (lf 1130534358286712852)))) (node (node (node (node (lf 1204363) (lf 1130534359092019232) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 127556503666756) (lf 16040452267) (lf 16040452267)) (lf 1558297154224275482) (lf 3219847)) (node (node (lf 1433739) (lf 828744804203675660) (lf 1433739) (lf 1433739)) (lf 516151) (lf 125909249589412) (lf 123151745466392)) (node (node (lf 1269787) (lf 1071984264596013076) (lf 1269787) (lf 1269787)) (lf 48933703852101) (lf 141303956299993) (lf 16644407416)) (node (node (lf 1008894837821505680) (lf 7969849211738563002400) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 123709085556937) (lf 3211559) (lf 1117009263874195540))) (node (node (node (lf 1351813) (lf 1130517867088445482) (lf 1351813) (lf 1351813)) (node (lf 12282388627) (lf 7969885257028256448574) (lf 12282388627) (lf 12282388627)) (lf 14832804045) (lf 12483387450)) (node (node (lf 1712273) (lf 7969714092754625363980) (lf 1712273) (lf 1712273)) (lf 5033746499) (lf 9076870068535266394278) (lf 1008900885000749084)) (node (node (lf 1286173) (lf 127555161210902) (lf 1286173) (lf 1286173)) (lf 14564335817) (lf 2056413) (lf 8486457137089800208438)) (node (node (lf 1351717) (lf 828753601907441700) (lf 1351717) (lf 1351717)) (lf 48933972254741) (lf 3195205) (lf 15033172054))) (node (node (node (lf 13422952580) (lf 1130514570432561222) (lf 13422952580) (lf 13422952580)) (node (lf 11437512784544503578646) (lf 8781560015069509140550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1843297) (lf 10469212184)) (node (node (lf 7748434236364146507923) (lf 7674521155976508391444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125908377182403) (lf 16040902830) (lf 8486484144393913319452)) (node (node (lf 990879889489035404) (lf 8191291199919214952470) (lf 990879889489035404) (lf 990879889489035404)) (lf 114912724033677) (lf 3449251) (lf 1008908577555529786)) (node (node (lf 126456052433063) (lf 1044939578295173158) (lf 126456052433063) (lf 126456052433063)) (lf 52232641372183) (lf 3244369) (lf 16644866168))) (node (node (node (lf 112710479093893) (lf 5903624713299868942348) (lf 112710479093893) (lf 112710479093893)) (lf 9076626847213796245654) (lf 9445746397716005191888) (lf 109956934729752)) (node (node (lf 84022336846697872777953286) (lf 828753600833699860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 56630687899719) (lf 1728691) (lf 12483657786)) (node (node (lf 10671579287) (lf 828753601639006240) (lf 10671579287) (lf 10671579287)) (lf 14027448523) (lf 3326229) (lf 1008916274136924232)) (node (node (lf 96768634470540) (lf 936857585956028486) (lf 96768634470540) (lf 96768634470540)) (lf 53332287332377) (lf 3408225) (lf 1130525562327777302)))) (node (node (node (node (lf 1597587) (lf 138001058676774) (lf 1597587) (lf 1597587)) (node (lf 97318457409680) (lf 1071967774337515594) (lf 97318457409680) (lf 97318457409680)) (lf 120410684874907) (lf 3408255)) (node (node (lf 1695919) (lf 828747003226963980) (lf 1695919) (lf 1695919)) (lf 105015844192430) (lf 13208400242012121219110) (lf 136347495612440)) (node (node (lf 85232590831888008332066826) (lf 7674566193072293806102) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 13490512069) (lf 141303956185305) (lf 8043618185729653817398)) (node (node (lf 2885984291) (lf 7969876233336327274528) (lf 2885984291) (lf 2885984291)) (lf 941365585509941392) (lf 3359031) (lf 1026943874570649684))) (node (node (node (lf 13221601413) (lf 138001461411902) (lf 13221601413) (lf 13221601413)) (node (lf 12416606357) (lf 8191291221909447508030) (lf 12416606357) (lf 12416606357)) (lf 1826911) (lf 123151745466379)) (node (node (lf 1204243) (lf 936845488912203788) (lf 1204243) (lf 1204243)) (lf 15235326147) (lf 9076870067985174806694) (lf 8043600157037493141532)) (node (node (lf 18143888187405) (lf 1071957876451164182) (lf 18143888187405) (lf 18143888187405)) (lf 1663051) (lf 210014640652382) (lf 8265123229802647207990)) (node (node (lf 11611185285) (lf 101166882275366) (lf 11611185285) (lf 11611185285)) (lf 119311307530437) (lf 3162439) (lf 16643981398))) (node (node (node (lf 614411) (lf 1130534361642156102) (lf 614411) (lf 614411)) (node (lf 105015777091735) (lf 1044953874362466378) (lf 105015777091735) (lf 105015777091735)) (lf 53332287299617) (lf 123156845821976)) (node (node (lf 46730922074117) (lf 7305604288900155785236) (lf 46730922074117) (lf 46730922074117)) (lf 125908377215173) (lf 974899) (lf 123155772080156)) (node (node (lf 4228128799) (lf 7010483408616565243930) (lf 4228128799) (lf 4228128799)) (lf 990904631520952460) (lf 3195149) (lf 119859250413626)) (node (node (lf 102816082665643) (lf 107764488994884) (lf 102816082665643) (lf 102816082665643)) (lf 53332287348821) (lf 3490133) (lf 1130491476795719692))) (node (node (node (lf 7526974222789667537028) (lf 792714907673067532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 16644513974) (lf 9445746397715736690848) (lf 116561923440664)) (node (node (lf 84023517546408279781031942) (lf 972874286468104212) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 98531217821735768159698950) (lf 974951) (lf 14228488276)) (node (node (lf 14966579351) (lf 891809493980594208) (lf 14966579351) (lf 14966579351)) (lf 13893198023) (lf 3277079) (lf 136352864600136)) (node (node (lf 3154468903) (lf 127556906254410) (lf 3154468903) (lf 3154468903)) (lf 53332287234073) (lf 3539297) (lf 1130496975293464602))))) (node (node (node (node (node (lf 548883) (lf 1130494776672829472) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 127557845778520) (lf 7449600047) (lf 7449600047)) (lf 123709622493385) (lf 3375481)) (node (node (lf 647199) (lf 7453151215494289850380) (lf 647199) (lf 647199)) (lf 1126004372998078634) (lf 15504007363) (lf 116554004594712)) (node (node (lf 100066162565266) (lf 7305766418486741418004) (lf 100066162565266) (lf 100066162565266)) (lf 126457260597442) (lf 16712130743) (lf 125358956707930)) (node (node (lf 6509830173) (lf 855785095008075808) (lf 6509830173) (lf 6509830173)) (lf 16040845519) (lf 3244315) (lf 1035951073288568928))) (node (node (node (lf 2483134469) (lf 1130525563401519142) (lf 2483134469) (lf 2483134469)) (node (lf 3959873587) (lf 1071978769453793374) (lf 3959873587) (lf 3959873587)) (lf 15101305051) (lf 1138712)) (node (node (lf 5436088337) (lf 7969687071156861091852) (lf 5436088337) (lf 5436088337)) (lf 2621502) (lf 128108608413863) (lf 125359358738456)) (node (node (lf 120409073901723) (lf 855780696290476054) (lf 120409073901723) (lf 120409073901723)) (lf 15638012103) (lf 1153058410315186360) (lf 954875283403079734)) (node (node (lf 15235063971) (lf 7969930276531855818784) (lf 15235063971) (lf 15235063971)) (lf 6107619411) (lf 3408193) (lf 126458065109076))) (node (node (node (lf 319495) (lf 138004682637422) (lf 319495) (lf 319495)) (node (lf 101167016476820) (lf 1044957172092092478) (lf 101167016476820) (lf 101167016476820)) (lf 105784551419033653416149022) (lf 819740897712504856)) (node (node (lf 10403094675) (lf 1044939576550342668) (lf 10403094675) (lf 10403094675)) (lf 15235375299) (lf 128108541542600) (lf 102265050841116)) (node (node (lf 121506572230805) (lf 8191210135125922136086) (lf 121506572230805) (lf 121506572230805)) (lf 927853687049044106) (lf 3162371) (lf 15302311990)) (node (node (lf 6912663591) (lf 936849888703545382) (lf 6912663591) (lf 6912663591)) (lf 990910679573217428) (lf 3342663) (lf 15302606938))) (node (node (node (lf 1155085) (lf 1130525566220091472) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 1071984268622544976) (lf 100617327796375) (lf 100617327796375)) (lf 123710025179345) (lf 981884780365135896)) (node (node (lf 14295408787) (lf 7231844334202947633172) (lf 14295408787) (lf 14295408787)) (lf 125907840311429) (lf 2023635) (lf 954863188104085558)) (node (node (lf 4228112407) (lf 8191075029336124031002) (lf 4228112407) (lf 4228112407)) (lf 6376005711) (lf 3244303) (lf 136351925076026)) (node (node (lf 837765199679471754) (lf 130854233178222) (lf 837765199679471754) (lf 837765199679471754)) (lf 66526963769431) (lf 3227993) (lf 1130534357749841932)))) (node (node (node (node (lf 1204357) (lf 1130512368859136032) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 999903583229689918) (lf 16040468655) (lf 16040468655)) (lf 136354476007636) (lf 3506553)) (node (node (lf 1433745) (lf 1044916486805815308) (lf 1433745) (lf 1433745)) (lf 1564735) (lf 127558718603460) (lf 14227767320)) (node (node (lf 48930482233365) (lf 7969930269934786052116) (lf 48930482233365) (lf 48930482233365)) (lf 44535120453701) (lf 25233924214) (lf 15033794656)) (node (node (lf 88521290514576) (lf 999900283084193824) (lf 88521290514576) (lf 88521290514576)) (lf 12396644407632502259728) (lf 3211553) (lf 1008922871206690900))) (node (node (node (lf 4630814725) (lf 1130511270018580522) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 7969876249829001691198) (lf 1466515) (lf 1466515)) (lf 15101305045) (lf 12214951990)) (node (node (lf 14026940557) (lf 7231844329804901122060) (lf 14026940557) (lf 14026940557)) (lf 1597507) (lf 131407143297191) (lf 126459138850840)) (node (node (lf 8043618172539944263818) (lf 936845489583292438) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14564270277) (lf 2056411) (lf 8043735279319965663286)) (node (node (lf 12013887651) (lf 1044953871543894048) (lf 12013887651) (lf 12013887651)) (lf 14698569923) (lf 3522881) (lf 14630469718))) (node (node (node (lf 13422952580) (lf 1130525565012131902) (lf 13422952580) (lf 13422952580)) (node (lf 34638307581975) (lf 1044949475913236548) (lf 34638307581975) (lf 34638307581975)) (lf 1008928926708908190) (lf 1008892084880637976)) (node (node (lf 14161207443) (lf 1044953870201716748) (lf 14161207443) (lf 14161207443)) (lf 117111478853827) (lf 909415) (lf 1008892084881113116)) (node (node (lf 990879889489084564) (lf 1044943975268007958) (lf 990879889489084564) (lf 990879889489084564)) (lf 114912724082885) (lf 3252619) (lf 1008918479200059450)) (node (node (lf 100067236438178) (lf 1071957877524906022) (lf 100067236438178) (lf 100067236438178)) (lf 52232775721031) (lf 3342667) (lf 1035953273654001760))) (node (node (node (lf 1206980094371930122) (lf 1130534363252768862) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 7010591510958326464662) (lf 123709890896033) (lf 1008908577555300376)) (node (node (lf 954848892909928580) (lf 8191075026037589147668) (lf 954848892909928580) (lf 954848892909928580)) (lf 8412634141899923931268) (lf 2056371) (lf 12215222326)) (node (node (lf 10805829783) (lf 1044943975536443418) (lf 10805829783) (lf 10805829783)) (lf 7449731147) (lf 3195157) (lf 8265096218100487585864)) (node (node (lf 97318390243469) (lf 127556100948030) (lf 97318390243469) (lf 97318390243469)) (lf 66526426882073) (lf 3211615) (lf 1130496975025029142)))) (node (node (node (node (lf 1335435) (lf 1130534359360454692) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 972886383511928902) (lf 12819226791) (lf 12819226791)) (lf 122610379350171) (lf 3416479)) (node (node (lf 1695883) (lf 7010438364923710062604) (lf 1695883) (lf 1695883)) (lf 105015911309487) (lf 127558718357668) (lf 15301525528)) (node (node (lf 50031738724379) (lf 792721505414021142) (lf 50031738724379) (lf 50031738724379)) (lf 114912455614661) (lf 141303956299961) (lf 7379535399074901999670)) (node (node (lf 123156108132496) (lf 8191210140623480274976) (lf 123156108132496) (lf 123156108132496)) (lf 123709085556881) (lf 3309863) (lf 8265123246295321624660))) (node (node (node (lf 1613957) (lf 1130525563669954602) (lf 1613957) (lf 1613957)) (node (lf 12550824099) (lf 8191246185913173721150) (lf 12550824099) (lf 12550824099)) (lf 14832803997) (lf 954873077803057159)) (node (node (lf 11879587985) (lf 828753600296828940) (lf 11879587985) (lf 11879587985)) (lf 13356277955) (lf 8781695141208057757862) (lf 125355869569052)) (node (node (lf 18143888236565) (lf 855785094336987158) (lf 18143888236565) (lf 18143888236565)) (lf 15638077641) (lf 2105565) (lf 116560447045686)) (node (node (lf 11611185315) (lf 7969849213937586257956) (lf 11611185315) (lf 11611185315)) (lf 1531272257522516036) (lf 3227973) (lf 1117015860944044118))) (node (node (node (lf 106507) (lf 1130517868967493702) (lf 106507) (lf 106507)) (node (lf 11437512784544503480342) (lf 7969930297422576746566) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 53332690018385) (lf 116559775957016)) (node (node (lf 1220629) (lf 828747003763834900) (lf 1220629) (lf 1220629)) (lf 117111747322053) (lf 16040706222) (lf 119857237147676)) (node (node (lf 1302559) (lf 1044949472826228758) (lf 1302559) (lf 1302559)) (lf 990906280989769924) (lf 3514795) (lf 125356808519738)) (node (node (lf 2424868) (lf 7969930279830390702118) (lf 2424868) (lf 2424868)) (lf 103367511432038939215151174) (lf 3342673) (lf 136354877866086))) (node (node (node (lf 112711552835717) (lf 6051198665889813790732) (lf 112711552835717) (lf 112711552835717)) (lf 9076653869361651826838) (lf 8302034753247350751392) (lf 1008916274136809496)) (node (node (lf 84023517438318590189256710) (lf 7010510426915794632724) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 98530627489893313900199942) (lf 1126035161941164210) (lf 1671340)) (node (node (lf 12819095707) (lf 7674593220167616217120) (lf 12819095707) (lf 12819095707)) (lf 14027448519) (lf 3162391) (lf 13422477384)) (node (node (lf 95119165653132) (lf 972886382975057990) (lf 95119165653132) (lf 95119165653132)) (lf 66526426865737) (lf 3440993) (lf 1130534358420930582)))) (node (node (node (node (lf 1597603) (lf 1130507971215212582) (lf 1597603) (lf 1597603)) (node (lf 11879694508) (lf 127557308973136) (lf 11879694508) (lf 11879694508)) (lf 9224371956933029675210) (lf 3441023)) (node (node (lf 927837191354318986) (lf 7010456379322219577356) (lf 927837191354318986) (lf 927837191354318986)) (lf 105015844192414) (lf 128108608643239) (lf 1008926169741606936)) (node (node (lf 102815008792731) (lf 8191075027137100775446) (lf 102815008792731) (lf 102815008792731)) (lf 119311039013063) (lf 141303956185273) (lf 8264979114614571089974)) (node (node (lf 2886000675) (lf 8191237162221244547104) (lf 2886000675) (lf 2886000675)) (lf 1008921229322190992) (lf 3424567) (lf 8486511196778003169364))) (node (node (node (lf 11074183301) (lf 138001998282822) (lf 11074183301) (lf 11074183301)) (node (lf 12013838485) (lf 1044949475510583358) (lf 12013838485) (lf 12013838485)) (lf 53332690034775) (lf 126453166162006)) (node (node (lf 1543675923) (lf 972874285931233292) (lf 1543675923) (lf 1543675923)) (lf 13624729795) (lf 136904835916005) (lf 8264961085922410414108)) (node (node (lf 1279039888305635348) (lf 7231979443291280621590) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 12175256455500754599946) (lf 210014640652350) (lf 1026940574022451254)) (node (node (lf 15369347237) (lf 855785095410728998) (lf 15369347237) (lf 15369347237)) (lf 121510330785941) (lf 3211591) (lf 1026943874973302874))) (node (node (node (lf 1155211) (lf 1130517869235929162) (lf 1155211) (lf 1155211)) (node (lf 135802505339063) (lf 8191327260602071187536) (lf 135802505339063) (lf 135802505339063)) (lf 1585320401457315920) (lf 15302230040)) (node (node (lf 10182728842672787832836) (lf 7674539170375017906196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 117111478853765) (lf 811059) (lf 15302098972)) (node (node (lf 6375612447) (lf 7231844337501482516506) (lf 6375612447) (lf 6375612447)) (lf 990906280989720716) (lf 3244301) (lf 1026943872825819194)) (node (node (lf 102815948431523) (lf 108864000622662) (lf 102815948431523) (lf 102815948431523)) (lf 48934106603593) (lf 3539285) (lf 1130496974353940492))) (node (node (node (lf 7527046280383705464964) (lf 828743704692031500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 34638576050203) (lf 9445746396616225063072) (lf 123158993305624)) (node (node (lf 100066162565266) (lf 127555161194516) (lf 100066162565266) (lf 100066162565266)) (lf 127007083520195) (lf 974935) (lf 119858310889558)) (node (node (lf 14966841503) (lf 936845490254381088) (lf 14966841503) (lf 14966841503)) (lf 14966972619) (lf 3326231) (lf 14228750420)) (node (node (lf 4228243499) (lf 972891880533196880) (lf 4228243499) (lf 4228243499)) (lf 66526963769369) (lf 3424615) (lf 138000521707546))))))
set_option maxRecDepth 524288 in
private def p17886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80c40d4b6b870e2d125b4c82710de13ac271853110b2214e25e849b0ec9009e013885296cf085426b4b6596ca218a5b0cb61105915ae2b5808896cb14ec43047f38fea104c3f94ae590de104c2978ae496c714bc424884f154e104c4254b6196b620e20edc1ff04fe002600481da96bf14ec4224b5d85a612525adc53b106d158e2b18088907720ec4304b598a7620b25abc2950e352d3e14a8b4e96ab026c04c84d696a707fc41e4b51895e136a5a7c52f0a620a4c38e4b4d811a088a5a5c08d0132088a5a4c0c504892c160318b04968f05f408045b78c0a16da2e3c5a30b8d2d1610784d6962b2c540444b438c2a2d062b28088967f20ac13f883c8c07018c30145498342152259ec17704f12cee05b8b1a96732b540638154966f0a4c15346038a62180a3f4c7e90ffd1fee0198a928fd31fec59487e8966b175c2d185609637082c11141ef80be02b40f78b1a8ff72cdc3fd80d70a622cd401a861b00962a4c3ec808f011a1b1c150829310012cde06b84ef036a092259ac53502a62c3430d4603835208440f345998c061662599c035049104c6007803102aa04c22eec08d1009155e2ab85dc9663082c5704b2f89f2143a596c61d0bd7185c2f54b2b811a012a305c60d0c15178e2f185fb0c41176630b85d8965302cc4024b278a620a4c14a8724964b13fc2218540854b05dc1524ae782ea2b9a589c37b09ad2ba61bd809e8ff302a458947eb8436135a3eec0c715f51f6e046809315d11f663ee87eb0fb204dc3ed47eb827a04e43f447dd8fd61fe409d87dc9647012c04884d695e305ec5784b218162063a554c03515512c7e0cf849b039109760bd825d0209186e054804a8b43186c2d0455d8c2a157258ec8571632219a58dc03b00f52c661c18afe962f056409c808900d62c562b186130ab52c4e02f803100f52c462988764961f0134586c535006200cc0a94b0b8ace0222581c2b101120be42b385f18c0a17022cbc5970be21712410c04700922082580c2b507aa0bf257fc52f08a52bae297836f06e62104553883e95cf0184575483b954e216240bc035151d087610e883a900b00cc02547f780ca0dd404f47ed887e073a2b4c569011115ee302857a8b0b15ec30285668ad315a42be80f48aef016402d87fc8a97184c2bb4549842e096c0e7443f8022012a10ec53104b60a72013c02716122bca0abc16101e9009e013809315fd009e3f3821d16162c0440a80a3041a015c013883903ee205c57f817f02f605dc43787f7100a04e40ab81090fd9055e061804515ce055c21f808903fa20a40e7824d01ea15dc2bc85490a9616342c2818b0882047257fc21d15fe2c2a3f6c7ed007e2aaa40bc21d1616083429882a10fce08745858b01102a006c57d88050272009c41c81f7034220a40fe8047003e028c0ab80570a5e026c0bf817b069a21bc3fb886315ce030c2098b0280d318542c240278fce08745858b01102a028c0ab820d00ae14c429781e903ce205c00d801f004e2bec402813900d2156c2a485830542026c0bf817b069a21bc3fb88630186104c08e4b0b8a6207d40fc806304262c12584c53115b7023456d4b0783f22c160d181e68b7b184c2de4b03823a02242c286150ac92c060b88aff8a6208341504afd8b1a062a21fc0c3008a10fa2a7c5310a5e04be030812e887f158c2b285670a92152c2a7858d0b0a15ec0c5811d087e03da57dc17715a92bde06280fe843b2bdc29882a1011a08744234af98b1e15be30a856e95ef08344234af5806a012a54fc065153d154e2a9859695e700c40254af184ba03fa575c5310a5e2baa577c32f00a1055e0ab85310a5e05640ad88050fee2bb60308aeb819a04ca574c03900f52b9e297837106da2b9642e8aa710c52b8e10b8ae18342073a56fc21715bb06840e84adb811e0a8256cc4eb006a00dc24a4a81806e2a0256bc0a9009d2b56298852f15a701840994a718706114a14fc4f914e10a7614f809905392b4616b81ad886a0f120d5c1ab035a13da567c40b159b130c29245578aae183a30cc117027d156630385590c322b2e27c8540959316a41534ac784520912562c50704f614a2561c1a500412b060d1803b03892afe2808540957b03ac1e3459d8b4a186c2ce4abb813a114255cc42b0a71095607982548bb718342ed4ab781a213da55ac0b7043915562aa859f04a92ace10881e2956310242a18524955f140414a8252955b0a2414680630346084c0f14aab8166012a554c33900a111ce15f8472954f01941be82bf06990a36298828c954b170c2bec6010af92a8e1158242834f025c01041a5834a069c27b4aa186fa0c0a54fc37f06992a76292850506152a6e058816f031d2a661c3809e952f05cc2254a958a0a14aa549c0b100952a4606280ee833310c41af4193833202340c94a8f866e013a546c40d0a592a2e059804e95130cc40274a87816e088a542c38f0b7a184c2e8447380ca0df41a2446f8a6614d423f446b88e611bc29c446588d6119429c4a7f82e6063a226c065057229fa224c44d0136112253dc37714f52a0e0b9846d06f2113a540c0b50656013253fc34f06ea0d1253ec37706460c0a53dc323074129e60e181bb004129de21c853894eb10c429c439387260e6404f4a7389f212f42668a718a1e14fc3038a6f8c361862536c0d3025929ae1d583ad0041) (ReplayFast.packedGroup 6 0x211c29d884515ce14bc5b880630a622c1c0f245958012067c5b68531103620ac59f8aeb108e18cc29d829510a6211430a859516322c7c41f419f8012067c03182150a6207940f381a303f2004430d419f96aa00244208009033e1b5c415827f0a5e2a0c2988845082607640f986f08daf067c1bd852f08a6002457386c38a6a0544415827f0a5e14c440587e1108a04e420986c2833f067c004881a833f00240cf86d7070e2bfa026c30d00991b5e36b86e180622a4a36bc53506b620ac13f852f0a621d34209884483b300d4549419f80122db4023816300b220ac13f819f03b2022642183630112029c40546b9818a0402004c009011a13bc02585dd16650e2601a8aaa86c300c455542fd882614ec3ac42f3864e013a08cc0bb06ee027a004c5310012018c104811903cd07f605d8379013d0466059843e804f2c54036400989d6138c298800903fa1fa40b18b83103e009c58c84bd10921f2c24d81190ec907f60fe880116d61fd20fecb6b170500262bb852f001207f43f482fd0d720d8405986e10712114c179852f16c61f0c191804f006600c458687d90dad0e261c183888dc302cc403818e86c314bc1b088630a7629c4430436184fe13bc27182790a5e14c41b0871b0eba0d8429784530dc11c6e27784e304f20e0c5a786e188261fcc127882686c309fc1b046b983fa1fa427184eb0a6212f435c881f1092009c059849b0dc21f2a35cc4ef09c6002431cc279164d18d614a86b886c314c439242fd83fa13bc271800904f214bc41688190fde20e412782fd14e22d6a17ec4eb09c620c425e8b870e9107f63f4800903fa0bf417983851632200c10785350a5e02cc04f805f06b60d845b1863886c314c413f863485fb13bc27182790aee14bc4108b4516d60d8438d884b103e212442787f1056a0f542098739038e2df417e471b96d614c413f8b4f0fe61f7c411885510c2093c1ea871a8fbf14c43f98413104e093c39241fd841e13bc2718279105a20cc40c87ef0166093c0fe83850c5e027a0fec7ef0a5e2dac418883707aa104c39c400996c21f7c40887e900121ff458c82f3016607f429787e5101a2d8c3e18323161e20bc36b81390fc51f0e427880d0a6a14bc299847b0f8621323f2cb1905e61fa42bb87e7107609fc58c82f30a5e14c41b786330eba104c42988130c2a159404480a3014e1f9458e8323105d1f9e13f8b1905e602cc2978531102a2b943ac8323161e20bc36181390fcd1d6643785350a661d623fec7fd16ea2a6a3fec4e309d612f405985310ffa207c424802716fe126c370c765022e1b84403cb0d00951ff627184eb097a09fc3fe882310aa2c4443147fd8a5e114c13f87fd0a762da23fec4e309d612f405985350a6621bc209887115b21d6623d875910d500265b087df10220d8404881fd0aee0e2458c837910421ff4425882310aa2024431827f093602242b285670c2a181400485c1171a0be23fec4e3102213ac2bb87df07122c6425e882106f210f41b0809103fa14c4403881f10921ff401382b5093602242b387cb0eca181408b85c10dc20be41868b0e900f09fc40388251639201e13f84e309d612f441083610a6220a442987650c2a159404480a7100e126c407482986c220a440a819f014e02240ecc5650c2a166c0ec438987120bcc1bb8b650a6614d423d836103fa217442788271026219c02380a71686214a42ec52f082621743ac880d0f87116c3e147598a5e14c413f853b0eb2116c40a4389812213ac27184bd07122b645c88b6596ca212a5c8cb91109e09fc5b44b9188261f2c438c53b10e12b6619b84c715b2013a5c2c85f01fd2dd65868a9296c3040442fc00f152520d605b8b8e90232e445a2480990be029c40847fd909a029c40647df8aee1ff44048b75106620e41b78819008e07f42978b8501122d8454187df10692e1641c836f1032011c059882d0ace18142e0853b170a0ad45c382f9061a2dee0268b59801e0402404c7fd0aee20245ba482f80622a2a404c809106620e41b78819008e07f44178089014e20d41bc8b59106d20be41c836f1032011c05985670c0a17045ac8837170a0de415a8b87106a0be4186830f105e015601b80548ffb2d144198803106a0d8c40c804703fa15dc1c383850ffa02243efc0a50fbe2b9e018861a8ffb20cc41882b50ffa20dc20983630aee2dec2b241fd95ce07fc0fe881e95cf2b9c4164b9181222e3e1078222971b0c3402945738c0215ca5c5c38116dd2d4e5a9882a9713024404e8222907714ec41d4b879072126c40c4ae784062062401c37b16891fd60b3816b0fea2b9c40147cb903e009c29784eb09c612f43e58848907714bc41d4aeb95d6211a5bac52f08a62d825afcb5f108d21765ba885d171214ec5c34b89909a0ddc424485d971221ac1bb885c97130dec1c28856970f14bc298883704fe1d725c2c837070620c25c1c16302ca213a5bfc027103e14bc27584e305e62dfa2e5c6150b952e060318209013d0d26032834896ff12f43e5c49b0f952df62df8b7b8c2a172c19f4b798122065a2c2c0890b0a03da588c49b16212dde297834d80ca0d325bac3790706215a5b9c20b013d2096412886a90a7166c2e58b72904b0bcc27584e30a62214c4124b5184322d42004c59b00b200225b9c05903b60d025b8c09d08a52dbe10c84d696db)) (q (ReplayFast.packedGroup 6 0x24404784da96030d4c15c834495ff06ac0e74afd82c2030c07e4af3858e13da578c14510a52bae298853895cb00cc0284ab389022aca56cc22f01ce0922568c07903e92b3e16882e100412ace260848e955b1244279824291c7005c0e7435b88720d6a46bc8e311ae04e443f48e580be018c4724aa1880e0f1254cc05f00c210dc07581528fc7022c3f14503874a0ee212ac50304a92a3e1d183e30771005600a800d01dd2a2e0fa895d812a022c11148e5837e07da456c4f30491227e44f8a8b11ca04ec45645558aaa187a44fc89f12b9236622084148aaf155c1dc48a5827a04dc452489f91b204f444f4a8b826e04e444048b5827622d2544c211035207420d8c03d00fd06be0d781b109ed29462f585f58bea11824cfc451011a0e7a2a3c0470336151a4cec99d08ae11744cf499d94a2116c4ce4a7b82ee0a0c0954a7189fa14fa536c0b702e2027a4f6c173013d22ee00e886714d603ba26ec1d90491095e596841484a3094426e82568c2f00b430b487180c6084c04f486f81a22b4a2c2c0450b0921ae021802090cf121c431c50909ed218604e809103a20044027422582ea0334083421f844a023c10f485f887201e40aa485d94de14f242cc3a307ba0ee242bc4610bae188242ac42f0789214e063812a909f138c29c484d878a13c4247484b87522b42178c21305450bae175801305e1212629284e50921211e2798494908b150c29c484388821182420c42907520f1a41fc1bf049120f6115824890770b8c24a460b8c162cba41cc42d024a108241bc2dd091d20ce24280208ba715442e94831890a120c01045a181d609222c4c5a10b1120be1158286905b068c0f1482b8c161432152c21305060a9218cc2b706320c0a414c03d00f9209e2ae85be82d705ac0b48926904b27b40b389329047081c45d45f9808a0f542fc8aa501f9067e01280450146208c0cf854b0ab5208e09e806a904310cc0aa481f806201f240dc175019a04aa23ec091011e135a23bc47d0a6e11da40cc0b3006e2a2240bc0c702da05040954815838a08b41224813856e1ce2036c0a5005201b2408c171032d203e19a8052901b05ec080480b8822114a404c0990ff9201e24584f69007017c0a942c385860b0427b446b88d6064a400c27705d91ffe11482428ffb02ec11147f587060c2a3f9c3670ac51fc60be81068fdf167415347e995e21f9e007804a8fcb152c57e47e3801a012a3f0c099031d1f7e1068a868fb3026454347cb84620a323e1c20d044507f6106817f03f91d960bf821a8ebb03bc06482428eb311741c7458f85620bda2b2c17b0ac909ae0c5806b0aba163a132c26b04ca13da10dc21b15311d362b8855e8e730e0c18146338c66037a38dc0b5151d1bc619880508daf0ddc18146c388ba062a31cc01f05dd18ce2a5856c8c63158c57e4617876a038230ac2b70615184e115828c8c1b0ac417c460582f62bda300c171031d0af62d782a884ef0af415d84f684df09bc27482768b2f165c17c402780ae009a2ffc0a3162d17ee0248b1e8bf30db458045e98a622ab20cfc15b033d01b602b806c823b016408e42f980920be21a0c05d06810bde02482f685f7012417d41c9808e072207ec04501f903de02280f681f3011407c40fb808a03ea07ac04501e90cfe02e833e80d7015c035406f80ae01ba2f3c60d0bfd178630685e08b3f18342cf458b8c2e162a2a6c6050a99172630285e68ae318142b845638c26158a2a3c6130a8d16c630985c88b5f16c42d745818b6216022ebc5fb0bf1168e2d185e88b77168c2eb45b58b4616ea2c9c6010b25154630a85b480171544005454d8a9a002a2a3c5470015055e061804502ad046e0ac811a8c37141456745cf80c62aca2e0c0b514f50d16032834480ff017c03f434780ca0d1a1a5c0650695079e03181e683c3018c0f041e380c6078a144c531051110862978420884714bc211441f8a5e107a03ec05f00f901ee02f807a851714c414542878a620a1a2cdc06114d904b6030812c8257018409544258a5e10922c1c2bf154115de01a8a8a8acf02d440b456584362ba22a7c16f15ed11a6062810282370164060813702350e762a2853881ff05bc07f42a182de2e120c8c17308d20642110c0b90739076e22186fe8267168c2e74131801214c41068b4d05410136309858280130024030852f0a6201340b6885f0265013600481db026214d4025861b011a01320edc0c70bba2b520cfc0bf021203d2098c03300c214d42978531026101360aa854e80131fa400480b109de07640258033049100260cf883d033e2104004819f009a088413f81db011111ee0d081c48443180c415404d8012067c301804d105609fc0ed8221009614bc17ec08d0122114a110c82b05fa2112026c00904322c4c02641db8a6200cc0188b0d0fb21b1a044c0b50095013600482210432067c0b1860316a615dc5b78091070e1b0c415847b006202242b285670c2a18142cd85c103b61354301822108f61264251804d0c620be442d463186d60d8c42b4595806e012a0cfc19f001111ee299853508f614c4024883110b2215c407827f08b618c2110c38516a1067e1c480b30416180c1108af303ed00260cf80090ffd067e0cf80091079079601a804e833f07940cf817d09de138c31c419f8012067c5af41e580122104004819f0b2a) (q (ReplayFast.packedGroup 6 0xe5e2828543081a2b321c8c3970722027a59ac437078d2b2e2438b5291b32f9401045e3824a0a222acc4ff01e62e7c1ecc5e307b113e627c855890af2cd41c745578aae1442415c27d0489200e13e8aa2854f0a54153477584f6130c54a425789fe0e9c22282570a811cf614a873c8edb11145cf469390ae15020f1c1e30e21076e22081da8d0f110422186928bfb16042fe45ed816205522f4c21915fd0f961f2876d07d219ca0f1c5ed024a08ac2f48aa303c62f74415851f0a8919de343877507c619da0f1c5ed100604942168531073a08ac0f184c511b121760c4865a8f4f033c08145ed8e1e1bdc6038bc70bda200c38584410c3e1e9c34784cf07fe217251ec10908c117b63878c070bda0b6456587148bdb1e2c3858c0710061bf41158bf9038628f42f683f507ba1a6a565c4c517b2123c24b80610242120c53c45ed8456131446c8115074a17b42ed84c5076e0b24247482b8456236409081c317f228f4247849105a629e230fc44109f20fcc41585ed0c3e0e945658115051e22d22b7c56f0b7d301e11581c300a1301613d8ac683c708ac0f1468787be0fe434a43e587ca0ff434341c381d2070c1244c038156300601e815297ff096c14342f1851a0bc41444bfd86fe0d1a0f1c28d0512084c0f14bb38902124a055c14f02a602ac03f41e39766078c5e8c011003e0bb246ccbfd0bd21242431c48110c50e961d288d8947b12142418a3c80eb10e4009807505ce2f42129c50104a52ff6279848517c52fee53089af08b629a211cc239050d2fe6030801717c509be080826e900710dc5fc82d505d208ac0758803049206ec51e4bf9886e08ac07583cb100609245fbc3ab17eb0eb453c428b85120a2c031823897e70184031828a947b08e4010812117c5265e5f98a3d08ba265a5f9c45908ae264a4cac9951476116c5204239846e08e4010480380c2200a5f8c19702a12fbe0a781530156065a5e8cbd106b92fb60708af903152fae27383bd0a4914fe5a1853e97b3123c5ec849697d312e425a8385060517d61ee85f497cf0ae41a54bcf88822f3a5f2c509091213da5f1c28d0512084c0f14be1888a1ec25efc231052e0a1a5d9c1e3090a2eca5eec53114ed1fb605987ec97b7110c29e4833892e1244173883297b313cc2f44b9d885a2e72579c2c515e5216614a82a8815f02bc03e45f5888617d442c4bd78a6208c44334623947628d41878a2e857b0af431145a787c21ed22c5c58b0b4d2f5616280d3034e0d321a7c435069e0dd41e283ab07520d325e9c18703061a9a5e8c34d06ea0d7a32ac1870ca92f3e22187aa979b132c24b4bcb8412079a5dfc09901362efa5b8cb7105592f2600d8ad2977f079c00f834c8c172efc305861e978f0b645594bc582ea03340964bc381720e825e0c4bf09022ef25adc4bf16b52efe27e84cf0a792ef628284b29777133c3d3478d8882110c3c643f187ea0fc25dcc4450f652ede3e984410f992ed604c81968ab315642864bb3834612525d8c4bd096a130c1814baf85b212525d6c2e71757070424a499d8a020a544ce4a71899e29c25d4c16d013d2e9e1048222974b061c09f4675835208440f343f187e20f7433a4a4d89fa26760e3825293370f9c34348ef87b6266c22b845d133a0ed4477499b974a293422c899a974b0ed4488845911d5038e01680e296c7028c5b14ba38162014a586c2b31619267e1bc899e8bf305a42fc421b80be086a3f6c20b0fd929b6052806a904b0834536416b82d620922fdc2010bf52a862178aa089430d8c25044d382f2134a5bac17916e92da60128b6896a310e45a84ba1819a2c5a5cfc295157d1fa605987e885e702cc1794a8d8a862a325cec125084213d41464215870e085404f40e3876a038a4b2c1a103a522d61158288914f229c45a8964973710bc1e3477b899e1dea5ccc509090212ca5cbc0b30445086e054821a95af00c419b8ad6972b0cd4588481f8152207a5c9c3a908412e4627b827716a71224010485d89f221722f3c2b70dad1286159833e860b128418245cf8352173a26fc0d3083a2b4a26ac0b1163d134e1bf8b52893b134c04e84d484a7133c29f861f0b3e179c12984df0939174e18a8029014a0d9415885d3162a16fc2f885510baa0b2c1fa838e8ba70c5401480a507c60fa416585d3071d2e361f183e907de1e825c3c0b3163d2e1602980510122004c1814b83887205525bfc43507952df607b85790ade038a1dbc3a5076d2d8e0128b6296f310442254b75883604b2453c13d026e229a5b8c5d70b592dbe0b483d501ed2db61a7844d16d721041764b69827a028c0354b658ae2161a5b1c13d04d51d3601280a30e992d7e27883ca96b712042474b558ab22cba42ec50d10ba181a233c467074125862e185f10afa2c2c00180f68bff120424844cb899613242408494897701642ff44b78976139425b474d827a1d32458cb5512c204ec4584b55827a04dc4514b538836113a5a8c07906bd1d36035874d01c117d62ec85f4969b135c25d4b45852a2afc5a1c2a7167f16bc3114b33885a04940a74b2d837e211c1214b27890212e258fc33900a52c760f38b1984620a2258bc17502012c56158831105ed2c4e21b83c4962300c456b4aef806e2bba587c0130032007c53583c8961b0d8c19f82cb0b6e1732182c38506092c1e04d8b7889b7) (ReplayFast.packedGroup 6 0x72443a80b30b8a2dcc5c0820d10f221ec440849b02ba31ec02d4b3b86fe21ac581c20f0b892ba61c2886b041e171400682f3111d2a9e1078ae8950f21cc02481c9103221d4441815f061e2c0a4b0c96105ed29f605a805290d7023404c886a90e7029c43948d7861e163a43bc1af03cd21ce0e4887490d7088c43e483587aa0bea3efc2b505f107264478835110a07243ef8890906b0c9c5d147df906a21f2027c00d00ca022c443888f009e0cdc4448327040a22122e2c0b3013d016e02d81ff1615165e15f8a7c8aa709dc4354205840a21f42a9888d1032220c05980a706c62e1c025888b001e155c2ea85f1189e2d1c4394553814e0d8c22d838f0baa17c462683cf170e222a102c30f110600dc1868050839313342cb887310fa2064441837311ae13544458b150b8a154c1c48877167621e4102849b0336072412787df1101165e44880b102de21f4549800d0b2e0274543459796e62e0443c859710f5235e46b83d311162e1c43e48d790e623260b78b6090ff00dc54947e9863a01522fdc41b154d165e4478c83061a20644418327066e2214464849b0562165c40c88830166016c1028047093617ec1b982b1049a0a8443a887f0fd22204029830d066e0be45d5888880e301c40aa489d913a235a390c29505261c82391c29505261c8a07dc15b07a603ea645c58512c2322600382f6990f0a340bb8286990b05e420b812e987b0a4c14a871e96e302d461e4717852a1c5a230c18916e21182641c0b300a523862d78b36914f229c47042e3886a0b8c61b4c81880e2e6a5f8c53717e131fe0c485f491bb13a427984b28c570a4c31547cb80c601843e548b191622372315c2950c5531f609c818a98f717c417c4bab8b8e15aa309c06300c2184a5afc43505c62d7c41d42399756077c11c4bab804204a414547f985d22eaa056c1f7015a01f20f5c1eb0ff12a5e20d8a9698f302fc07c4c778b7a179263ac55d16d131ce2de85b298e3059c6094c47805a311a131c0c9004106ae27b84bd0356098a31cc0110c71098e10b8263039d30960df85fe97db05e4612491f82c205640b2891e92bf02fc0ad8bec92b72ddc15c8008913b257c4ad889c92db10dc1e5495f827a227244dc13d026e226a02cc05b00b225b2476c3d3187d15ae0ae80a70ad523a621a83cc915f11d405c84789143228409d8137115d2286450813d12bd237646e888491cf1b5c009804e91c3222c470813911d9236e46d813911cd2376474813911b9227645581371139256e09d895a91c7238c04f4c6f80320bba061c0c301ed31b6208812c8bcf0c5c2f34107856a0dac17c40cf819e041a140c227050123261b48373119131ae2da8560901f02d440746db8db606243294c698a8611fa361c0a70d8526564cb89948d7f1afc0e386da98cf120425f849098cb06a410881ce98c72b84630c03517df023c0254b1b81662c6a0a7cbef02de053a62fc0b1032d31760828103011a003c0274c5b86fa0afc1854b43968629c23acc189030e19322abc3130eb10f861d183e10aad108e278842108460b1c5fe4069888e047403485ee98b310d41af4ab98a5e2ae262bc043182d31562a1840d0a49002e159802f0015314e0b483d1182531461b88b14989f0d941e98b14989b0dac15a82f690270c5c4094c4b8182056408e4c49819a2dd2623c2b1062231161da82ca9307260c4be83d5122d2e4e2148b92988727241278a0c8aab13fc2aa8b2498832cfc1544c3f821230fa3b8c0790ee1086e0bf821a95f714c457d48bb803e22ea11bc237050d15a6022856892c301144b04c3f82b6304a561c035158530f6019804e987701041764c39830e118255fc441157d2fc6030805f17e130de02f806506b919ee030805f0116024c33d4c3589060b5424744ad895a13da330c2930cc130ce28484b88f1b0ba43c64c31890a06e424840cb8196054a617c08f176930b60b68ad2846b08d45694c2b804204841454c29916a05c41784c278452219a5e4c2d507560f2a0f0cbc903c12fc6045809317e1305e0328c16984b05fc14446e5852a0a4c3724c23816e065a59cc53916720542610c03700a1307e1208a2084bf097c14446f9845e1be2536c02914d930761158244983705dc5694c1982a205540308afb018e1f740208009182f0ae40104c15838e1e7a609c0bf01ed084e10981e695f7007c00d852f15a62bec04d8b7796ee0022608c2c50689203613a880d04e10d5e10b81d085530a4c15441a786860d5a091c42d0762048c0d38bfd0845069e216868f08420d1c09181a6981f14245ab84f68e2f0a4c38b4c0d892213cc24184850492302e0728020981308b411780208f1b0b543c64b57846608d4010478d81d62aba343c78d0d0d2abe56c8249045a0082422c24b049208a413e4797837e07e21adc07906b51a7e1498b568d0f1e3c222879687e31a1c34f84450d290f961f883e48ef310cc42240c98192032c27b477382e611423b8c43906b91be6569814c8d1f10b420f467b832e053232cc227038e2aba1fcc68f07c20fec34d43df8cf60f7c1fc83e30ef1195e32b83e107f6196232bc6f907de195a347c79307de1a3a1fbc77107ee0f843bb47718ee20fac3c9467b8f2a1a441f6877287bf19ec1ef869c980f139c1e24bf9811e02341514bd9856e0c1a1ecc4ff07b214f25a9c27d0485)))) (q (q (ReplayFast.packedGroup 6 0x16601a8156800b2a04002805912ae2a0459d8a1e80b3016410c80fa80b300d40d080f5071209a4186831d00b2001407c896504da0c7446e824484db259424c81a1039e07ec57183650092076459d892112a2252402e8bab0fbd09a60d0803505722e2c1368c65039e0274134847b068e0d4c0fa4269857209a2136c1a1006a03d607a815684d30b641a340f9929e2cec50c400598c6001454080f903b226aa07cc1a1006a03e40abcbef03a103e6002832f061a12640e6826906ca03e42bf85c702ae13fc17d83d3135e29a4058868481f309340028059065e076447889af017e042c1e980f884d3001418e81d913450016540831d065e00146308add01f603d20abc365104503ee01a8b2281eb016431e400583422cc40e781fb00090166197831d1502233c13480fb01ea01645308a5907a6031c4b88ae7119a04e4072864c81eb043460f405981f6031c05e88cf04d2056c631824d065e0c7418680f50af6164402c8a5b12de11743c78ae71195016605e815b049a03d42bf85c7014e031c0d0836500b2126417d83d30712281a02cca8900b215a207dc26918c60934467832f063a2a0418681a118ae055c298852f10da21a442d8009183604341b28357093203ea0abcc63006a09b402540fb9046170c2be80fb02ae25ca411c2fb0fbe0f4c52e4005800a27ea136c1a10116023c48a882284d3318c4ac82691292152449d426984d22014062826704da214404584a692b3318c1478959100a0314133826d011602444ad84a692b3090449d49158a122b72468c0c50bba0402002ca03000a281a467c7fb07122612411c23f0aa518f659f831d065e234428484b3090e13ac2788a81034200d4114847b061a073412681d9158e0e240258ae70a922cec045809103ea2c745c88675025202f41a688231332268c4d78921134a059c1e9863c904724d447f819f119e23344658823000923461268a29122a076456389b315ce2cec468819f12b12cfe5cc831d15652cee1308c62945309045144b3788fe05cc23a461981221862593c4c11731209e46b882700d908560318214964b2c944d5845717f5098e0198262964b11645fd41ef83de092a15ec2bd14e11fbe1e783d11281196627484f3096912f618184bc85230a443f7865896070fcc281400d801a31ba2ffc4c10bfd13e622084f8804f02940134af988f205bc57b4635852618d2013c363004d2bde457818f08f1035606a8aca906b061c42c46dd9202261c084893683ff080c0ff89ba8cab195436e81830d5513e614984f88f1f05643c744ff86e220d2002c0a7000903ee08680fa824713fc5ed401b8036048a576c53118310a3605d828c91af0d9446b4ac183da2b02574c10b18a52b861e78c50955f04dc6254aa7866a2dc2444c141111122ee0ba8aec8033006445d43f78a0a2ec2091c00f0245069e21581a687bf0fdc1ef4a9784662f92543c41d17a91e3e0518c7c81870584061456983a6074412681fb0ad10786141808d011e306c0f080c700e10c160bc80c7028e0c123b7c42f0812150c23a465583121952113c291044d1a2622183ec8cef14145e08b270bfe08645704619811a11422a0c9ab0a4626321f6c18706f509560e581b2844f089c12a43e589fe0a4c59b8b3f0a81033e0678af7078d0dee5cf8b3f10b10d0e215834305a60d72146c37b074109fe1f286770ede1a241f6878e842f26ec13f89be82ef3194417828d042e05dc151458984f61ffa140c11703060a4430c8589050129f612184e90a5101ae01482cb18d601aa528c293164927b60ad818a9337043c30b496185b2125a181c2c306052366008801b01dd1f8604787e08b930d7c215834d06b1020e20185e50b9216f42c882f7010e020c0c548ad86e211641e782f718ee100a223c36d08b2111a448c10f0d862be430b403b807e00ec0a941958116024c0ca488f8452309c46c488d906206fc24a488b837e2aba057c039015d2226063816d025921ee0df887b108f211c124488798122ddc27b44158882294420a48858036003c0e24881806a014234ec0e90d391ede074883c8f5b30241244795915a124a356c1bd01d2092234ec1bd10790e565c6839507f60ffc3c7469186ea0d441a4468580ca0dfc4f64395971a1a143db4199872a0662342cb8d07ea1e5233fc7ad08861f022d3c5a70d5a1a441ee869c846b08c411a45a78cfe169c344467f87e6266a33ec67d0cfe0fcc342487d8132074215bc483056e125243dc2d505d20f0c5574875845e039441f486b837a03b4124486186a62f9a330c2950cc11fce29b815489a3029c3f944a78342154a0f4c1e9043d0c1620b812c840b08ec2a9404f809e223a0e4c30500260142002c36502b6043418983d303920014645404f809e21f20e4c10d062621ea02dc327094e2184184404f839221d4027820500b62242102c8831112072443a886b15d222044428205110d016e6418819110622240e48875064e22142688205111a016c4434883866e29f2440c38116051bc601b86f090f7056c1e989608c1b0d94187860c90f302ec55344b186fe2a5a068c0d101a612c2439c28903cd12c625584b109ed18f607e8aa5189912b625484ac89a3133c22d8181087a22141b2838b111e0ce44458477079e134431e8a8680b7220c44282b106ca0124032830d10e621ac1bf8b3b1122) (ReplayFast.packedGroup 6 0x90c12580e9181120e624f8248906f127c6048244905710dc0758bc9072a2fd41e34827959612d2411c1bf092d1f76169848e83a32a240e840c9819203ba347c68f1035082e24187dc813b027418541d183a2082c0f9439f811e02741cf41cd839a135a3efc5cf11151b6e36d8183030e1aa23eec4850b9d1e3e00f801303891a165f087be8cfb078c25244ff90d613fa33ac03903ed193616f8033079918f601983c88c070a5c14c809e8bf32e8445a45e996920402243c4f1090e178e1e385cf81da039c01045c980ee0d7a2e1c0c504e9169e06380ee833f04244af40d5824a08ac0cf80d502fe0bc22d0c079087205422aac0f30aa912a625483c6827304e403c85488b372f1413c457d808629aa1e5ca6b078d09661e58259075a0eac0de81b7004115a650c88c1144a287c49d84a114291586048809b031d152621b8841078e0eb4252c4a502a504e621b8841078e0f341d683ab05de04e401e84a489ff06dc53544bd81d6307209cc13905dd053e112814e895303ac25444ad843e2792255c4f109ea12f2254c4f510550b160c182ac857709f460e428380f207da0facb0503e9035634e80d48197077c21c807901960aec162835c819730ac0108283019503565ce883903be0352252cc2d02a9128e0b68141031d12861ea8826893f03a460540b7816e2e9a227c2b1059510660df8aac881f285c4e4849b1445096612c8248876303ac2d084f512d90e5607585a109ea0f1a1b9c24909ea2e6a17dcab10812139c5cd42f9851e2d0a136c36505ed096627a83ca84af03ac07e423f843a251a108c07903f106ae1ea89308343310c49c419f8456178a0b3c42f08e9055e10e894482730104600413389e613a427784f5097217a446e412d85b2123a08bc4c505ba102c29285371099041e262849681fb10dc1e640fb89ca20da07ac0f5027604e447540f5809e04dc45940f180c22ea2068c9b108ba2992002c005110101b65298a5b061e298202dc15b02ce264a02cc41906fe304200cc11704ad001602c824118c600d4025808f15ba142405a808b00b22b9c1c4806d0ff6006407881a1000a016c26184c1093e128c23d823f04e603e407a81ab14d6034417e847681a309a44f14005806a012c05a806d003203c40028157067501b601a800500b2318c025808f15ba0ce412083250712142424c809115ce0cd418680d1033203ec26684b3090e0d1c4f080fd0ac2277403688b881fb171c4fd810713f903ee00c80f100b200d4025808f15ba09046318509047e0e2413980910fd6279a068c035000a0164631804b011e2b7419c823f04820c94284801901e209cc24c8091011609342ee8ae7066a034407d87eb0966121c56580bd01fa17241a340fd88a228742fc8a2681f71fac50d40d180b20e2401a80050ff6318c025808f15ba0ce411f8241064a142400c8ae709320244045824d0bba0cd418684cd0966121c565826d0b920d1c05e80d108a2277c1ea8a0881a3034405085c30afa2bf407e815b12d1034650989f501a215842bf806d15fa228a068c0d10822113c07d80fd0af2157403688ca81a304cc25089f281430dcc17d40598342016412c81a1000a0be41c4819f071608ec2a481d9006a04b42988bf3105e0a241088c6501a209ec19d804b15ce023404880a106b20e545cc8788872b142425484ad01f229ac2cd8821081d04b601a839508f60e24573812c872b00145594369880e0d3621783cc833f00d402580b505f2318c573838903b2006412689ab1226067c45e42f984b2076400c803503420cdc19c84a50986130424f847b0476318c126838900962b9c045808d012203d407c84f714d6114c23b8269117e26040cf88fc84d30e542d3426787a60f444fc4259848a08a4631421d843a0f541e88a34843b28dc1e98a4083c30ed4456412d8cea07d207cc52f09ee03561d883af0041006600c8c6304ce2cec46882448033318c01a804b011e2b742848019098608a413d824504e62a54584832508fa12cc24382688143068428480d501f20d1c5e380a081ab0b14613401980320e2449a40d185fe034401040a183ea11ea037c4f101a90066631801904b2152401a804b011e2b7405a80a1012202340458ae707120764002830d03422aa402d84c1093e128c23d824100de21cc0fa40f58c0607d2037c50900de0074069888680df12640108ad5055e309c1d783ab058a04b41ac813510420be403788988033318c01a804b011e2b74284808b15ce0e240ec81a101ea087402d84c1093e128c23d8229048a09cc06387dd0356008400c83af028e07840fa421d98c608a463180350096023c56e8509011609cc10e826d9596031c122421d806a012c5848c63011e2b74284809101160684122826305fe135c25940f5806a012c0478b2302ae318c01a804b011e2b742848499016a0284573838903b200141868b2708f608a45638273043a09a41578487184e006425983ab058a04d45a88151155210cc44a806f80de0be44a980f504d90be61ca867c84db157c2b085f10b760be41c7894d08ba246a134cc63006a012c0478add0a12022c1c481a104c6127c49a415798c600d4025808f15ba14240458389034212ac17f8b5704e608741318244800b0cc400240fb81e2056c48f816912cd03e62e78873150e21dc11c834c81eb0d941b4836314a9)) (q (ReplayFast.packedGroup 6 0x316285839d0072239432b84950bfe0b8a020c2290386239432b849510ea10e403c8211045a0a0c451887b02a208243fe8223111e0d6c04684de807303141ce8041092a1214279848103a2142c24b84cb09ca20cc23180390192084e573819881932cbc3038a6f0a16151455c80c9051e19fc5aa40c98b360a2201cc50b073a23940208495090a13cc4198463018a12040e8849709962cb4272803907b609a4064828f052e0a645aa8393087a2c8423b4039873a0104596850b106612542408485090613cc1248463018a074427284eb09e2084c2a28539087609742d380c7007207dc53d80c884bb0a241478b55087a10941a380911009084e1ce8041165a2cbc30485d91066125424080c5090a13cc12480d703a2139427880c9051e2d5414f843d17760f841db82130b4e031c53d8674842722f43d740c984ba09e2062c39d0082125424284f30a161204272883303a2092423180c9042609e406280ef00721e5c43981f68193206c59e88528083142c164839d108a035c02086290a6208ac551862f04be169c0648289051e12041fc85110c1217641dd8bbb053d097e47287b50b9e0f0454b40c98a6201042d3825f019118a6285839d108a010431484f309ca12044468485018a03540e8827904272b6c10987c303e517fe19884c8873b03541148249073a17fc572439d8a16232c1ce86f7087208b461b865789e6120c24288388c5318a419884908c530354305c2290eb90e761ce85ff11810e761ce883d0c52035446c822917c600cc2d3442195122ffa1cec6290cae035431488cb11821bdc28886090bb2142c11684eb09e208a438986fd0c1610f412483b70e1610ac1ce84210fb62bc2465c8c105b21bda460c50b18422f321cec6f7085606641ce48bd884e108220ec7fd083a0d6a439c213041221ca403c39915c908b61168490873f0e7c3fe422d975e1322055c1a5100d00ee01d80aa837708b40dd4259953203ac12c82df059e22e61b98020916703642a647b5837e1b0426487de8da31304612406f89e601ba231c27d08c51aae4358243036e1b421ccc7fb0732012a252c7b507de1aaa01ec4a5007a300a1aecaf306b90bf621782fd02cd228645088db009d22364728830910f08f444345cf85aa173a35ac03901dd0bf617e818e80ff062435a403d807a01fa09fc183027d1ad60c186b491170b5c62c486d844a0bc40bd8288860b2fb418282f0905b20b41514869921a25240848998819f05bc0674399873211fa0c7cb37031e11fa426c2e91119188e311884d145a0c4c515484d86220c54519407f894a01fc0468ad28cff29c433f477b8e2e1dec52247ad94721eb451f40f98026007c03280f9069101b6036884d149e0c4c525484d862a0c4452c40ad815a07ca425c293052a1c6240cca6b10d9200e08689368f5b0c3c5184729852a1ca23cac2250c0a0a223c6c7d308861ef23b6c4ef11021d7657282488e8721dc0f84639909a06dc0de88368afb14d4297800912b61d0a24fc83f037e13cc24842eb817e2df2006c75d05d6003431c80eb072a15f41e3449389261e542428483093d1d7621b843905d51b4660486d08bf310d41ae425d84ba17e2064c0410191114e21384528e870d7c1a4473b803a004c077473795ca22041254725849213d41e446d18b9e09122fec243048a00fc5484463965a06fc3ae824a871b0e340c280db0227118c2fe81128d4b14bc21685388d07018c02f8a8a8cdb018c02f81f68a0706fc124850309e62d72281c1bf11ca09243d684f317590ede28183b701ae0b24423450f89e608bc116849505a60b9c01044fb962220640fc42e1837e2394596824305a20b846044373836e1eb21b4c78d11ca06fc419883f17920ba460442a786d221a40db837281ab0354153866d07de1cea153c4fb054e143c3038a6f01aa0f6c34d83f907d619e4341884b0eda1a92153c0d507f60fbc27d850b0f26143c30885af054e222c36842a787b60a9a377c27d16591b060df82dd106518be2858802895306fc40142a7886e03ac25440d5854e1bbc15380d50e4a12f628888e10c210356153866d0a2218442d780d5058a1b0206ac2a70a2218242ec862f0a1609f460e84bd01ae1cdc28180d50e85069e16981a69157302412141bb83762d4a451c211016e0a0a44cc1f7179607e244ac05316222b942f6488d85aa302241dcae318ca20ba286cb51182e0d6a153c4fb0a1a18442d782a685c7239424884f303863032105c83b05c6082a314c6290dee20ec105c20b16bd20ce56c86d9092a13cc43547df91ca30d4618849705d21f7a328cbd30ca10c1e18382c10789155e053855689571f7441943b189562a641d8482b953220aa1cac437072903ee26280fa8037007400d487b8a6a2bb23eec4830fb901a60b280688cef12fc33b444782be111a268c15f09a1155e1b2855680170174005478d91ca21ea36cc8e5111908e65f982388ca319440c486d88ebb01043ae44ab95321e32200c4e709550fae20083eb0d35222e0c18858910f13dc13b83c1187521b6550886985be0b3c2e78a6b1901216e1e283cd0756173a1d8c0eb07622fdc4b641b383be06ca335c2950cd512864c7898d115626244c584a11231196627a84e915fe1962151c82f190e0a8a342cbcf0d09106613e84188cff19fc2208bb890a30b7c1678c08909b) (q (ReplayFast.packedGroup 6 0xd34035822115060e441728af902e229ac09584f509ce0322035c4090a860ea417e4043811610dc02184d50799010e04584c300d6014427a83bd00862e2410f80b7104a0a1c09c4043877a022c261806b00a20eac0218a6b05de036421b808b075a0ea4049809481b313b40d18ad1074e205204ac8a30cf9024e27684e70a860e9c2944043877a010c1ca408b80a20eac1d684f509e213b42738ab1160e064c21b808b07fe15240a9811f032e308c04784d703c60fdc25381f88117139c5588b07075613d427884ed08162fa418184b30432139c5588b07032610dc0a9847d01e101ae028806b077a2d6a035c3ab09ce13c407d84bf17d20eb427a84ed07fe129c6334051812e0254049808b09da139c02883970a86102429484d7080209ec471405195320652027c1c103720082017c26713ed008e011803718420cc402580b313dd008e0178051165202cc1c480530096008c027833708a1013e51d810f1211008e035848507e21084130847b08c6066c023802315ce114419380d9009e241c2e9890a81b30e2c08788c500ae113c2af8b6880d728bc087890480a300bc24389eb021e234447c402f80a20ce4017838913dd00be0288339005e26e2028cc8315ca014c02888f9011a003c0848101124d00be4078339147e0c9419c830d15de12141f88ae7014e06045188a3913de231c01782b11652015c4868869027a2da4130806b0ab6275406c854687e312141f8827c890f27ac0868926890b0604242848b0dba121c0298051011a2d62242c485141a043c468890089172b94243c33914210fc61f884870166276a243c3f1009600cc480810f141a2c7c50844859006283223dc9d1021e23da23ac27b0029118e4db810f11e5114e0fc8209172d113e2db8a2f0c4628d422782b111651146521810f12190fc60c0827b07e2148c1cc8869165227ba1f8c3f104f60e6421043f184f62b9c5728469100a2ca405a83f1064e0cc411f89ea88431084084810d12151086469810f12890fc6521810f021a2434234894887b3087c5a58b8103ed00f621b8841166a03f41d6803c82470f7422183a302460f6430e86210bb2175c51e8a8e80130a740044359950a1832054c0b501520d621b8c54b0b7a0f541b88c8916dd0e660818105001e2caa178ca0504cf099c49983cf1255044658384db176a136200ac5230a3e0a6c26284c3047a11a400a8b29100a0cdc1938331022108fe210892b125e224c2e98928822300cc3fd85dd15ce035c5fc82f10b4e04941cc844917ba04441f884510cd608fa10ec2950cd10446224821d0e52114c5028687151e177c2c0811107aa27da229c3e907c61e72210c10d08411146332829508a10f862518c28802b0054074846901ae148c28f829b09860a744028ae7066e0c9c19887fb07321864229866107c1114e14e821d0d3e212c63f8c3c843b2654229821d1282251444b89430ba624fa229cb430f650e66219839888a31994526869888770f8c34f44258fde08fa210c97f115225ec2e9897c84c71d6434a4015802a236439d851905361314261848b04c50f864ca8b430d510a6e3b6829a874f10dc28f8538853722041d3827f910204ac572827d0a4609fc14d412b91022b9414d812b04ff09245c2813282572b9441e827d0536141425f875d09ea08bc1f0819315ce014c610808f011a02cc3928743025609fc45386b687c30f8413e4305884e0c1423b888918510f860298883011a0244058847708a631a215bc155056e054a14dc29b11020e9a1dbc7d918450e9e5728ae700a60e9c41e8249011a02c421686f88537308414d43338a8629d214dc88107c20edc2638ae5107a203c62e8ae700a62e14028808f011a02c4007829b02560ccc2638717113e21a43244415841a0a1a199c7ad066618d21f0c3b715ca22041f043ff87920f3427385370a490f86392883d098e09f41ff827f00a62e1405a806d07c10ffe26385430a4a13a412443b798420eda1f3cb0717850f8614e849d0ef50ede4408ae5108d0ec6058818e874f2b9c2f68052874b14dc3f9839d82a605b462f439393860dc44e54373897e149a1adc7fd15a10d5e0df87fe848f08a42838247158e039c16d87fe85db0bb41718aa0818b077c0624333914222c418780f581ea258c07a88a511bd0cb65448357050d0ba60e082e917990bb624281b909290b8e27887f914d50a5e5888358834b069414b42b782da308a14fc1830d9d0a6621c8b38848f08a41238ac7053206dc3ff424784520adc14f8247110a0b6e4068adf15ba09cc04c8100856f08a43ff8ac701d2039423d880c853f236414cc29906ae170c406429984e609c443e86b8852f06bc0564279874e105212fcc73089d08de23e88268333077c11b407780ee0b6c0cc425d81ca143212dc32906660f1212acb03074a04dc421423380220dca062c489018908b60df82e2844706fc4194117837e1f7a07dc0fb022d07462448486836710f45924151894a0f9c1ff869a81972fb422840c9839609e2062c23304a90106194832d08e900e6285839d00720354020822903861ffc4728657092a21d417183b10a6203142608509111e20040658282818b1254264842103662b3a020c39d01aa08a43ff80390386239432b84950a1621d417183b100820314260850917a220041768c1700120adc147825b14e5) (ReplayFast.packedGroup 6 0x1f41a88353138e270446b8c73188d015e00d89cb1392270c0e088f5000625ac0608025116e040409a826102d2270200dc01b004a22dc1a989c106a2271c4e481c111ea015c4e18c470b6e17542ab80598dc225d202bc01b004a22dc02b8079038223d44e4835313820ed41a889c7062a23a4001896b00b2066c3644059838223d40ca813714fe25d202bc1c111ea272401288b700360d4c4e083b5005a0d444e38315000625ac0608101032a00c403d81350c2e15d42da82cc8037006c0098bfc8037015c4e0805906fe070447a800312d6030401288b7139204040ca881d00fa04d430b856d009a01944ba814b0692006c2118411023a05840b18925137e099407f4065838223d44e4800312d6030408086170ae2056444889c7023605f413c4057804a05a445b40038382000c4e5841b02f2015c09a8c1d025d015e02b89c71392009445b800313960dfc20d8b011382070447a810100ca249405f86170ada16f462785fb1385019600189cb02f2106c1bf8065032a033445d87f10c0609ba033c5b70baa155a001c057138e009445b89c9067a070447a810108ae020c043814312ea057c03380a7031616442c6857b15d224940ba800313820d4c0a980a1068d000e05384570202057c0c585910ae21634032833d038223d40ca83151336000400180a101ee1342043c083004a22dc02b89c70062272422b843d038223d440f8353138223a41da86cb08ee2a6c49282d3137a273417989c28107009445b8135038207bc4de4057804a22dc0ca837506a2015c09a828480af065401288b706a20dd41428025116e015c4e5835106ea27240a18975068e019e22c81c111ea040415782b9057e27044e183b506220f3c041405788361a42012c9c9038223d4033802500ae25d4051813d03da037c4e5808712d6106c22689c1076a04ec492819f08aa134a09dcc491042134a043c05712ea07b44e581c111ea04f406f89c904f205f408d8571042d015e04380570646072202bc08706fa27240e088f5138e037c09a813b12d62a6c49280570bf6272a02bc0a506ce0f4402b4087939207044e1808713820a0c4e3831304d5021e4e189c903be05bc4928311010d05be0ca816f16f5077e18681df04d5021e4e182b1038223d41da802502020f4c1728b15010e0baa172c3b5004a16fc2a882ca85a72ba45528ae084d7270c4e481c111ea04044e380df014a04d409d896b1536249416984b11396115c13542d38202115413589cb08362dd400e8a9e84d70d941b885d1071d07b60e088f5004a272408080a302be04f422c826a814316f44e2837d0702270c4e783cf099e02820d8c2b916d611ca06fc1ed01bd054e18982d31385037e4e389c114da157c2b88101038223d401280df038223d405f80c102a505a60ca83531052019415c86390361015e02b81c111ea04040ca80bf02d2161460981fb0af203c42ae8b6912e90b4e18685828533070447a80bf027a00940808633187d0a1603e8013068d085e0e088f5026e030408089c90c2e0a0c4e0411b832a1fdc1ba81c111ea161c08d89bd1702083410b4283857200dc1958b6c84f3070449288f50182040454089c10c2e15b42a588ed0b2e270a130cae10ade185a098c3d50261094e0d48253032a0c94029425f962222da129c9c1138e272418a81c111ea0ed4080819b0ce503be077803f154506a60ca87e882b70d4c0d4838e800f056c4f683d3000e1632110ca81138103de0fd809e800f16f42a582f7000e03da10cc9c306362732014c8d70052097a104c45d08ae25d44e581730706112a080c101138e07de0ef81c883e7271c0f3cb1103bf0cdc4e6410195ce079a007c16f0202003c0ef41e783ce27040f6c1950b29079e45b89cd032a014c19c83271392174c4e141df832a012a0ddc1950fce2bbc4e0896b11ea04dc5a389cb03920c3419a8325138e0e4c053845b03762b9c45b41c9832a014a0e0c195100906ee42b8a6c83530d8c4e2419b864e27320cbc13d0fca30fa0cac0b31379055e0e489cc82a725ac098cba1124903a614a8252819312d425c838516cd01d62758075037e124203ac53500ea032424681ed0ace0d7a064c4eb092a0b6427d407589d614bc0df81f7092a07cc4308130809f01e40a9885f0b42031c0278bdd14ee1a9414c8c1b15f6026404d857d03ce0d6a027c04f037e0a0a027c0c90a66054c42f85a1018e018403c8075009e0b4c1a1877115e60a145df886e80eb054c42f85a1018e018410880e900ea20c424a82d30042077c0ab40e9842208240a985a1019214cc092841d10ed03260a9885f0b42031c03080c90956144c074415796962b4a064c15702a6217c2d080c700c201e402782d306861dc40648bbf15a503260a9885f0b42031c030804f0fba144c03c834302ae047c064854482af13945d684e902a6217c2d080c700c201e41418ad10372013c5a5850d06861ff420a8ad282a706fc45140e980f206fc2818875045a1e5c1418657092a03a416c82d3099200844518b89037606a45b3887b0802303a09cc3e904f104ae2128156821f10442244069882601a206cc417089103260ee81df00ea0e4428640b78a52141426340958a0a0dca049cc4114a1022e0df803880d709ec14d405197f21f0a021c051075213b4273808b0986010c0c987e10ac210bc2a184090a52))))) (q (q (q (ReplayFast.packedGroup 6 0x11661e8b42804f080c013403189061252016c481091e0c6433b402b8e221e243d2802b005a1ac428886090bb200c406b8a8f0f7500c642f81810c2216bc156402d87f61ac2015c6b10f4a0fec01685110c12176401583b8805b036c36f402b87461eea012c6fb0056009413d83570f3900ae39880250df61e740df8c670f3e305407440258f421bec045879c80370a5429f400f86ca0d62005c1b301a22fea003c9d914ce126c52c400390960fd43304001800206a4000819b038223d44e0800303ee271c01889c9076a0c5400382970ed1001e4e08003138a07dc4e3803113920c540e088f5005a0ed45868411000223a41a682090ed500060008975001e270c0008975032a249400383d507a6272c4e48191026a2b9c02688b6800f270c00189c5056a0dac00580070af1002e00189c5138624940058c4d061a0ad41b581c111ea02fc024805d0202065463c80c318e209344b589bf03ca26d401583410b9a15340ce82a51375002e00189c5056a0dac2df80078b960d02000c001000e021a000c001000e271c22d80a7000627141b681c111ea0c3400589c30036270401682b3071e175419285b7188a272200dc21900170c3400189c5056a000400389c708b6029c1b6838f0baa00942f8826c800f001c19a8101038223d4000815f001611545b188b7172a001a005c0070016000c4e281c111ea00041b6815f00ba06541d083771386012403d8b410aba2da45ca88b6800f000c4e28a81138200040e088f513920ed4022896b0036104402b8007178a03f402c8311138617044e48a811382000c4e281c111ea0004022896b00ae001c00d8411178a27340c08ad710410166080867280af000c4e28a81138200040e088f5076a0acc080830d064622b44e1401b9502270400089c9038223d41da84590202015c2f28059061a006c20140599392070447a8003138a000454089c1008a25ac1b682b3000e016422385ef0b960cfa02cc175087a000c40e83cf044a270c1bb86d706120b044338bd70d1e08d202bc003138a2a044e0800106da0acc2d8833e808b030409b841313362d94557400b80020654005801b004a239c4e14025800207041e7813107aa015c4e4401b86460cd44e183cf1391002e00189c5150227041598001038223d4080800b061a0c8c19a89c303c22722005c01b124a070447a800b017a030458b896a8017006c49289bd0aee26d4042808115022704000815f000627140e088f50202065401289bb03fe08040ce89bf139e002c2b2828d0b26018402f84551136062a012c01b124a26f40fd8a81138200040e088f50202018c02289cf040e26fc0bd8119138601641308025139101660e088f5026a04f40f588b6808b000c4e2800106da070447a8879051a05d422a896b026e01a200dca811382000414c88b71622070447a80bf000627141b68101061a0c8c00d89c28003000c4e2800106d6270c1b189c706de273c1918156800f070447a89c9076a040449280bf16221d3445b40018002001c03e8059116d001e1108083139e01944e48001061a0c440ab89c28003020c4e78067137e272c0ca80a10002027c0ff89bd042a20240e088f51396020c4e7819500ce26fc0508001013e07fc10a817912d604dc060817d124a057403289c90202271c03e845d112222dc00389c101be270a000c0651392272c0e088f5008a000402489251386038403e88b701be27041da80cc81c301244e189c9038223d440983230dae270458783b50c6d027e4e58083139e0e1c03389bf02ba01944e48003138a01740e088f5032a2d042ae80e1116e017c07b813712d605e404f820f137903de0ae8003138a01745a0855d0ac6163407088b702021b0c0f940e183822da447a40838106270407088b7150201f2070c0590106270403389bf040e01944e489cb032a207406f89c3009203844e3837906aa0cac232839a81c3057400189c500ba04040ca80a708ba15ac31885bb026a056c41440df863a2c42041c0651392070447a8101076a020c0228001124a1d3445b8059019b000c4e282b3038223d40168101059616cc2dc85b10ae60cfc0708411026a04dc5e2896a8107000c4e2805d00ce26fc0ae8207038223d40418059116e028c63a8b40810701944e48067137e020c050c0a70146271c0f388b68107000c4e2805d02ba081c15981c111ea0ed40168b0b0b6e0b2a033c1c111ea01944e4808313820ed44e58101032a019c4e7821b0eca22dc030874d018225aa033c1c111ea020c4e0802d139605fc0ca806706f221c44dd8181040226f40fe806100be25ac0a6889d116e189425d40839502019e03e88b700ca27244e389cb038223d404189c3014227040338c468143273419880868107065402f817f0706027c10689bc80cb0194041808780fa097a041c9cb00ca06541bc846680fb070447a813d01bd01ee051825e80cb0ce44e64059861a2c4202bc1bb1249013640780de8007000c018c9bd004b2e1c4e6401b96de0f542bf85c70b1d000e0e08025116e00c402b800313820d4c18e81b08007019409a8057057e0df4001896b0036272c0b281c111ea030401288b71392040430b856d009a0474208834506a2271c448805880cb015c01288b7006207040ca807d06a20d4c474825280af009445b80310036272c4e481c111ea06544e183cf00ae) (ReplayFast.packedGroup 6 0x37e092801a81ab0ebc00d40c5885a006a052c4290035028e213801a801b20ac006408b8146022a007c30f001d00ae07d802a805b148c016408b8212065a007c0a5001d020e277865880ef0b1c07c406d94860f4c4a44031867601b40ac401381be00c400983e501a9004e0098077085205e40bb815715d6020c2a2403182fe00c4009815702ee05e4041c083026900c6009807702ae05dc0bc817f0106041429780d5052606fc097827f05d200c44554077802605e40bb87b50036004c0bc80df088a05dc5a283e502ca031406a401382f2004c00d8077011605dc2a2842b02d22bac14980d480ef022c009801b084e01dc0ab816301aa08c40bb8169051e2c64143812703ba0e440d3823905ce17220b4c077025f04bc09e416380ee0a4c09e8177025f2d0c368818080ef059414a8169011605dc56485030dde176c06b82c905b20f7c1dd40138822004c0be8163020a05bc0c382ad0b5a175c1348c38802705e409780d5002612a40bb4013825e0354118808b02ee041409e86d1037e20fc00980770302169c17c828a825f04bc082816e825f0a4c00c80de805700ac0974105805604120c0c02b0fad05fe015878c82fb00ac5db417980561c520bbc02b0fa905d6015840482df00ac371416980561ea20b2c02b0e95058e01587d282af00ac32140df80561ef206ac02b0ecd022e015878a80b30ea400d402b82ca00ac06f81630116035405e84390856006c0ab870f0dfa13e402c861f0d8d0596015808b01aa142c06f8165017a15145758157097a1bd20b2c02b02c7022c37b40df8056022c37b80d501be00aa03cc091009500ae3c480d5017a00aa02cc3f30a22183c2eb86090bd6176412a405796522b9c0fc40138026007400f80bd0452092402c873b04ba01e402b889882c3107c00d41379726006a03ec01f00f904d609e8ae5057504c643588b8807b2ccc00d400d81d6095c1ca8b35007a003442884fe818b1f2c1188531018a218a08bc397002902f616b8ae7111617e419a834e814313d409840958a0e149a031c023130d013e282854300c5006e3e381170036013c04a82950a02012409a8704812b04dc08b801b00921ba2027c3970129006e09b8117003605840b1862d0e822d0c1478293169e1c7411582890386048441886e9009e08b405080bd107e1b6428c888682c7058400d899d0e12013c3c14161826e059439f41378036045c60280e504f604f411485890a0e0b6c01c811704f604f409b84c3048d04de3508117027a09ec2838c550a561a143df83db08c10206075840b01020eb459a413588aa196c37f81db026e0fa4349411782c21f3200dc01b0e0e045c03a801b0da6058c13d82290a0e16240db816909320e5c0af813507b61a84342846082d31f145a1828f052609c4196875a82c71cfc0b18165933a1f120b1c499026a1a243d5411782c2006c3e440758e6e01a609e829a80371c2c0df88e50036045c36083690446082c018813d01da21342e783c10d560d2c056827d001214640d7401b8e1606fc0b087850036258426287cc80371c2c0df88e50f0a143c121813d0036012413e401b82c21c2c3c28163027a056403a81650666006c36a87c100d21a8a0b2c13d0992106200dc70b00ea0ccc26784fd00362d0c39e86bd00d2199a0b1c13d0f361cbc024899d0f3105863e3808b0e15057e3ba813c82bb20d42c58ba482b3056439b415b960e1dca0acc06b02b1035609e80d482b304f406a877c82af1c3c1f986fc813f09dc1ae40158f021ee4381863f00ea06fc04585030a1e082c3eb80bd013e01ac00a8960812b150c035809482a7291c22c899880630b5401840c585c606e406240e19102308424a40398ffe12042608153064a0c742608a95007203845e384af05fe0c042848bb3006a18ec5ab87eb04e103862608b3e8073038424080390982054e0028c3281c3130407083251441054611485e88297039416d41418a1230cc0e684b2827b220430540538122014a09dcaa303d220ba09bc85d0e09046608c8c2a826b1f141cb87be826321ac535412f8d821c5208ec04105f5046e1158176801314c400441198332078a082c7d50f16013c38a4101864e2e1207ec0fd0e7103fe262884881fb0e0c3fa84c3153903de52b8a6301d3126c4eb40e187f205441ed83eb01c203a416e8855075a0eac01c80fd07de03da07ec62714f103de3208a7881d31eec1f786b081c319e41f7877681bf0b6410940d18b4615d2066c6470522194a061c27b18aa0a6a060c0c7102e050407740bd837e090a05dc23f130224c408488fc80ff01fc32281870cb9029e2828acc81431314116409f837e1622042c4090a8610bc54c80eb010a2bac01e409384f6091a043c1890125021620382a680530c3c014408385ba0bb2040c43704b101f600b823280f700cc403406987fa0e32033c55509c21562032c2a90b3a089a031c52704f60e5c14d4061852a1d1202fc2d11565017657288811079016610886b503f1015e5c48b4b01761ff45c08bde809b0b8426284ac808b01143794049897e3092022c0450ebe19bc0eb85990b560b14362804f0e9d01160da875f00721d8c2c48049008a1d82024c71f0cde01243aa829b01e60132024c057009230f414e8b8713b5015e54a84c30e6d01362618c3d053a27bc4a48b4b0209012661e829d1421)) (q (ReplayFast.packedGroup 6 0xa7402d808b013e10ec425408b853a198448480bf011621fc516408b876a038c068812e80b70a74072805b0cc219c44c9890915ce230c04583d107c9031e1ed80e101ca20f457a883d045600fc04782a303d2031a072c10b021a23aa063c03f17f202444f4809b043900de03a80c70ff600dc070c1d9107900de03a80c70ff6030401f82a11526250c46a803710960ed44a540c7807e031c2348b29125d037e000823d007e184c3ca8805011e023404885c5125d031e1ed803f018e08ac41e886d071224ba063c01315ce030401f80c7019a30f4634847708de1de464280f50c6903360118992818f004c57386610ce2250c4c98909044a22940a6864f072e0332060c03f053a02ee5fc880501732bd441e40b7900a23aa04fc09f1192250a04fc10b021a24243fd89928137004c634847702b2028a04ac013014a01641e282cf014e03f462d81568127004c205807480d7004c00080bd00d501a60578bd9060d01962b081731015018601f806080c7004c2a1840b015e2baa030c01300c203ec05e872c80c301845a2806501ae018a032c013087a102c07d8135088a1ec4009840b015e0f342a1811c80c7004c21e840b015e03ec031844500261a5c3d882810a8622bc3ab817f08f1018e009843d081603ec09b811500c61a9c328813f0b162162031c013015e150c0b380b908f10186009840b07da10f42208137026a045406b815c80731e4c01f8039004a1a2401284430cc603842304039807e0184000806900c6212c298803880c7004c1cb8b430e6901860098295000201a41cb8061149a1a32030c01300021e4c034840d072e0a542a1818301e60dec42c8065087a11142d480a30b3e2bdc23c825102e205b40e388b50ea5012e0098543000201a40df840d01fd00fe009827b000100e6009817504f6150c53a8726800b135c25b800700c200e400a80f312ad000600287ff000100160028013000208a4283827504e205ec0a84001800200fc551829c807f062c000c03f00022e5c4ed403f807e01d400980010096130c508404b800205d404c8a0f185e012c5a180618d52110c00a404d888a02ea01fc08f007d012e0008062807f0a7457a8aa28073005422187448003004c14781750002141c114813d04e209cc01c815f0396130c2058095180a16242fe803f0d7203945f888371596026c17f81408073004c0008229051e141c13980130126004c09e82290a0e00e426280fb155a30140a585fc8003004c000804d00e9000603a80010d3e00040308175187a19841f4804b067200cc55589e28097004c000806109861c8c1258965048a13d427784e9045e027c0de801309862aa4193804b09b6103a04fc24b000218ac3c78ac280c3018400089030cc2092c122822f020624ec08481d913210186000869f02ea30f403080eb0cc2212c06b8c7e80c3000431a8175187a01840ba8193132101860c286608003004c14781750a6222d44178aa3183a08ac309805d018e068c01f8021000221b420580ef0182037c0a28147023e043c59c85150a3a0b0c2a98aa70ad100060098aa3183a00fc147882f034622d4063805d0c26000456784c51062123a000c01300ba184c60e828f116a031c551882f03463194115853102ea02dc29b81770986144c24e855310b6027c00081c7049e018409d8bbb02ca06841ee801482cb059460e413b88d224f204fc0130a62184c60e828f116a031c551882f034600fc010822b016e05dc28985370aa6216c560809f027605d44f187270e520f743954177851e04ec4f240b780260a3c4178c1d1546068c01f8613116a031c010852d15d602dc0a3873a82eb004c2a1817502fa0a3c03a840d0a52138c0bb88b5105e307430980c7034600fc40c80210ef21cea0bbc01300ea2a340bb84c50e4205f60bb817502fa062e5fc8af4830f037c2d3418180260174206822b02ee150c182847e82ff08ac1f0417d82ea0e244ed41778026150c562840d027905d6009854300ea103453e416f8026150c03d4131815e11a43d383c681c30fa41f18024815f004c29b80b70a4a139c2968437015e10bc10f806901f6064c08040bb88821a5205bc0130a6e02dc5628398816f1bc405b808d0bba2bd439240b78176004c05b843501f61a0205dc7e301c213d41d683ab077e04c421b80e1077e02dc1938337086a207c378842f0326087c05d40e1816e0c9c19b8435086e207c378842f032602941d980af0792087c402809116f208fc4fb89f113fe22fc498816f140902de0348013016e14dc29484e501c102de009853700d202da057c0af07860da421a8788820319444c240af878a21540d683c9162605d408080af02ee0e7c0bcc24103f105de00985370e3614b2080c013078a029429b8855035a0f2458981770a5214b40bc801301f6141c08784690202207c0c98651094105e600985370a5214142968223098d05de0bb8241079105de0d68b13103e06b4589817508a602b20bac0370c79055e02c815682df0f54014409981322aea038c18d00e105a6222801482cb089430288b481ef28ec07b872282c719b40d2802082c33184416415984562fb44054157814a0582033c3e908860a54033413580b202941e340b988da02e42518136825f0c340ba4129861e0562093c31302b1049617a8158820b10441a4401b882e006a07cc1290035) (q (ReplayFast.packedGroup 6 0x1d407d8093026201ac022829d0256025400f804f012e003422280190d7e274a00bc011085e02dc23f40118a6e022c01d8011002e0f3401880ed0111005e02b801700ea00ec0758041043e03a403f8064802f01d416f80570076010401f8131002202f40158537011603a409a83c7021e13d412481c5002e00b40f1800c805b087c016809d1309015e03a853700761a0c02b82df00f201f41e5407980ea0b3c16f8081017a14cc03b80a701ce0f040b140578a6e00ec1e680a700ad01960458984802301d429b803b0022013c32680788023022c074800900222a64341895d00fe2612008c0750056022c074803b0022019412b821f00120402032c31d00e9004603a82ff017a00fc29b808b00ee00ec04081d1002202842f14011802206dc0568c65019101063fd82df059e01040c9867b017a317c0b88119001901063fd80af078e139c09a80bd01d20444020808500c90006061800081330814000408381ca000203bc0e3000101ce11d800080df0304000403b817e000201cc19300ca0472017c0390d65002600480cd00e900b601782f104ce06aa004c03f001200ec23883e7063e2c1c617805f039e135c24480fe801300b4004871080bf03845a6404395ce1fec1ce400980262c1c617819301c2002401f8613023608ac34e8c2901e2048411b4009800200ec0098b070326038401f80c7017e01bc00480430d5a2a4a021c001032630bc07084f5047608f433d804318120edc0394043807e017c099400989de010c004406f96a2256c53b404380ee2dda016c03b00262c1c000803f005900ee000803b01c203cc0748193076e010c0a4817880bf0bfc03a4043807e038407980e9185e00ec03e81cf076e064c5f8805f018e2c1c29984d7096e020c25a86ad058609240378119028607d201dc03b01c203cc074819301d6038407980e90076064c29b83c70246010c05e8b1080bf03a40c9853701bd00ee07080f301d230bc55a803f018e00ec09786e6807703840798ba301d2064c09b8c2f156a038407980e917e200ec32f83f5140d00ee00085370a66038408b8481025a017c53c8241013200ea09bc0e101e603a46178ab5007e031c375812f852a27ba091c123078e300c0a18042825b032c096407380e61d0a04ec2630eb20a7a00fc1d303aa007c04e40ef81d211e2067c0af019d037e2a7814e818f2fe4408409981a62ada045c0ef0001018601c86cc800f001c03a404f815e0c2c30a83ab0789001e00180d1009e0264000803f04820e543fd880501162fe400380c700c218d406f810d052a191a027c09900022b9c5948805048200fc08d8adb18ca031c0f886e48027013c00940818102004a024c049002503f607e80128187030c0094085810a004a016c02d0025010e021801282470ffc009411f85f6004a08ec76f0025045e6338012822731a4009411198aa004a083c3970025040e5f5801281ff2ef400940fb8c36004a07bc40d002503ce292801281df147c00940e98a86004a072c51b0025038e28b801281c3141400940d18816004a066c4c30025032e26280128183148c00940bf8a42004a05bc4090025029e120800081330264001409f822e004a04cc913002601d420580af06620f3201bc0390d75001601c864a800700dc001800480b7110c34f40038006035c060805b02260304001818900b5001e0008b2900ea0904003408f830e22d202dc001165201d4120803f01c2198407a800780b6280a001c013017e000c000853108ea02da002c013006e03040028075000e000c484808f0132029c083809f1459029e3788a3e813f0ed43454099813e0332047c45503b22bd430c8996800f01d4060803f000e038c0704007802601d4002803f0002212c330808f0a460c9434f8123099a02643f684b7000e1c8a04cc03f00ea023c34f8399064a198422a89f5125e23ec1ea81091402056c4bf408f802600fc3308ae700ea115448780db0c6a0e94053808f088214ec0628a6302220552047c013007e01d457384550cc2243c06d8635074a029c39184fd08be17dc2f985e114de14f452f803f0e461a7c04c83a307ae07540744003807e000a002c013107a03d4060882f007e08ac436805d08aa076457a8091000a24744c98977049e15044d580ef01a20cc433180cb11dd0016009883d15ea024404780f5105e00fc115886d00ba115400080e501de148c19280cb000a2992072caf501220e24115845508b2032c50040d1923a03944d34037807e01d401b80d101e6038414e8bf9100a20f2070c0e100b628fa070c013007e000407080f5807e046a079c0d1007e038a070c29d01c1038e009800115ea2fe4070ca3b0a4628fa068c01300ea00fc000828f01a208ec12080e101c621b441780ef081a0874009840d0002148c0ec832515ea023c0488619000a25544d48109122103be0f489fe81c7004c03a80d10002090401f8c3d109619842068865121e036c3bc863481c3004c01f883b12ca0e5c61e40d180260a3c01f80d118ca20bc61e839703aa074c047843e81a3004c147803f00b629842068c3d107a02de5948a0280b7004c01f80010a46130c4ff8327165202cc5c7883d01ed00de01f803700b602dc05f8661043a1fec0c040bf817e031e59489e8817f00fc5fc8804816f035c08687fb011702dc059897e80b700dc03a803f018e) (ReplayFast.packedGroup 5 0x3410f803f0012035c01281890022020c2748249073207644c0810b122d00460068017004a062410f8075007e002406b8ae7074a03cc1cc83db066a0cbc19280190086076429a883d002100660aa814d115225fc4bd897d01b2260c0144017801a00ba008c00d043e00fc425829d13d625e401d877f14ee064a004c009002208ac00b849d00560a1c0ee8019172e282a00cc02b007e005c2678749052a0062015c28f0056002200bc011001201740838049007e1f4400b81890bea1eea00bc00d002d002603a803f0012004c018803907c6027c34f8b428073003414e884b093a2eec52440318012004402580f7007e0a743908a42805b008c4cc4009807e002461e801116861f44612882305b21e1a004c009001a00fc016871900ce1d42016c00d010e1e4a004c1890bea00fc14e869f03120af400a8009133100ae01f80bb0033008c48687fb1331004603a803f043e004407b88ff140e11a449a810d0ff62612008c03f00221bb438680670e01005e39980670f21004603a821f11fe029c4b086f6800b0014006c011001a03ec03a400d80ea005c031800c802f00e400b802b19060062015c02b16e202d45408b7f0735006600b8039061200c400c802d013a1b6c09289fa805b005c01c8309005a00644d589a3024e04a44d78aef134100e6029801781a2005a018c02b086e00c40688abc806310dc44a402d801a14c40168437014a11ac01c402d80562e8c0688041078900ae008801909ce024c079401980de005e057800d00222baa006c03f001a115400b809300ea010412b8192802f01d40068455002e043c30c80d10031005e03a80d1015e003414e802b005a265400b825b08820162016c02b00b60032015c075001a0a74015866100ea0a7400680d100561a7c1f48189135900ae068899501a202bc00883370656301c079401782a6290a006c075001a30f40158017016e004401680f309ce0cac550402d801a30f40158337002d00ae0068c3d016e10bc0088075008201ec1e6400d80ea004407d800d003f2d0c00a400d853a0044006801f00ea0344057802b08d20f341e38329020500ae05e80d100560c844cf812a80570344057801101e6139c1e2831700da28e200fc29d085e02dc00f80ef005600b4018832900e900c605b811f147211a4036402d816e00441a6885509ce03cc19b8b70805702dc00885e701fa0eac42a401f816e002423680cf02560ddc027400d801a007c05b842f002201d403580850761007e006829d01260024067801f008201a4095861900a9007e0578009078a0164583810f009e04aa006c0170126003408786190033201409a400d8022)))) (q (q (ReplayFast.packedGroup 4 0x2b0445a80110002002c01e882102aa03640268a088017006441e8023051e20bc0d188b50c2608ac2988011000200fc57a8035011a024405a802118da035427b80770106213c04d801b00160872012c83d045600fc24f8160804700244f74019800200fc330829d13dd0046000803f0012076441e866113dd002601f829d17f202e2000c0090002036c01f80d7002e006400889ef03b220f43f1863510fe124c3904011807e0a745fc80c70c02004441e4019807e002406b801900460a74016803f15ce20840aa814d187a031408a818902721a7a011c0170012000406e803f01ae08ac07a883d10da00f40088ae715ea2e0c0aa814d012202d45fc80d9005a05ac08289850212248c449892f125a011c0134019802e002400080db007e035c0118073003221b44c280170012042449a4023807e20f400cc29d0c6a008c4bc401797122b9c059838907b1004657381d910410006006800901ae004424f803f0e6600340008017004a062400480d7007e0a5415585a514de2afc0628019008600f414e89788033035c1b082b6802f00340128189007e064c01b8985052a01444cc4001801a004401f800901ae004c00084e90492005c06b843300e22bd2008c03f0012035c0088013000213a4573801909ba208200cc00d002f00dc4ce80608023) (ReplayFast.packedGroup 3 0x1e0458000800b032c000c001007e001407a8661053a2c6c4f74005802e001c01f8005100a2fe44f74007801a001406b8001100a02d400387fb130a00fc5fc809100661774330808f03022de410e845b14110016000803f0022006402e883d00460a3c45a882f004a002c07c8121110a00140ee8af5012202d40ac801b0026017c10e804d0caa0c9418e88ef1359006e00c8023051e20f4115800b116a03e4000802500222bd40488159016a034c00e853101562824041809b0099002e00c8023001613c4272883d051e20bc0d186130a620264012822b00022bd45618af301521a02005c019107a008c147882f004a)) (q (ReplayFast.packedGroup 2 0x28c0b48012800b001400887ce800f001c05881128017001400a800b07c61aba008c00d00220a540338019003d004603a801700220014357401980ea005e0668000801700140054013807e00145a2872c8023001401f866b16850036002803f0e8d00160028074800700340014007800e063a005c00d0f45) (q (ReplayFast.packedGroup 1 0x1d401f8ae70016001407b8001000e0cdc19883270866000c0b7811300122a4c0ec87b70e4628d4462800f145d001e03a800501ee000419b80070862) (ReplayFast.packedGroup 0 0x3a80170002267400640018022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17886 : (runProg 6 (evenMask 217) (s17886,get4 s17886 0) p17886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h32 h52 h54 h56 h63 h64 h68 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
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
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u26 := (R u90 Z1288 90)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s17886 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6260,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z1145 7),(R Z7724 u24 24),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2262,Z3823⟩,⟨⟨(R u7 Z305 7),Z6892,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1470 u30 30) u61 61),(R u121 Z2535 121),(R (R (R Z4853 u38 38) u50 50) u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z7128 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1797,(R u63 (R u57 Z3031 57) 63),(R (R (R Z5279 u22 22) u50 50) u107 107)⟩,⟨⟨Z758,(R Z7440 u24 24),Z758,Z758⟩,(R u71 Z2019 71),Z3439,(R (R Z5720 u38 38) u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z6424,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z7764 u28 28) u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2344,Z3885⟩,⟨⟨Z334,Z6924,Z334,Z334⟩,(R (R Z1603 u96 96) u127 127),Z2645,(R (R Z4877 u50 50) u76 76)⟩,⟨⟨Z631,(R Z7200 u52 52),Z631,Z631⟩,Z1850,Z3116,(R Z5425 u50 50)⟩,⟨⟨(R u65 Z840 65),(R Z7466 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2081 u120 120),Z3589,Z5772⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6512 u24 24),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1328 90),Z7791,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u63 Z2404 63),(R (R (R Z4608 u53 53) u107 107) u117 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z6999 u28 28) u52 52),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1700 65),Z2695,(R (R Z4962 u53 53) u117 117)⟩,⟨⟨Z679,Z7258,Z679,Z679⟩,(R (R Z1894 u38 38) u53 53),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5483⟩,⟨⟨Z909,(R Z7589 u28 28),Z909,Z909⟩,Z2171,Z3645,Z5818⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6664,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1375,(R Z7844 u52 52),Z1375,Z1375⟩,(R (R Z2477 u46 46) u64 64),(R Z4799 u76 76)⟩,⟨⟨Z462,Z7064,Z462,Z462⟩,Z1754,(R u57 Z2947 57),(R (R Z5047 u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),Z7300,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1977,Z3380,Z5567⟩,⟨⟨Z1070,(R (R Z7692 u24 24) u28 28),Z1070,Z1070⟩,Z2245,Z3719,(R Z6060 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6304,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1158 71),(R (R Z7730 u24 24) u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2280,Z3859⟩,⟨⟨(R u7 Z317 7),Z6896,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1496 u94 94),(R u121 Z2548 121),(R Z4861 u76 76)⟩,⟨⟨Z547,Z7140,Z547,Z547⟩,(R (R Z1816 u67 67) u107 107),(R u121 Z3059 121),(R Z5287 u22 22)⟩,⟨⟨(R u32 Z777 32),(R Z7445 u28 28),(R u32 Z777 32),(R u32 Z777 32)⟩,Z2024,Z3451,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6448,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z7768 u28 28) u52 52),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u126 Z2380 126),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z6935 u24 24),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2652,(R Z4884 u76 76)⟩,⟨⟨Z644,(R Z7240 u24 24),Z644,Z644⟩,Z1856,(R Z3120 u122 122),(R (R Z5455 u38 38) u107 107)⟩,⟨⟨(R u65 Z849 65),Z7480,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2115 121),Z3616,(R (R Z5784 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6576,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z7796 u52 52),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R (R Z2448 u107 107) u127 127),(R Z4739 u76 76)⟩,⟨⟨(R u65 Z421 65),Z7017,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1712,(R (R Z2717 u84 84) u120 120),Z4992⟩,⟨⟨Z689,(R Z7263 u52 52),Z689,Z689⟩,(R Z1921 u117 117),Z3318,(R (R Z5499 u53 53) u117 117)⟩,⟨⟨Z943,(R Z7593 u28 28),Z943,Z943⟩,(R Z2186 u122 122),Z3661,(R Z5826 u50 50)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z6684 u52 52),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1384,(R Z7849 u52 52),Z1384,Z1384⟩,Z2487,(R Z4806 u76 76)⟩,⟨⟨(R u90 Z483 90),Z7075,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1758,(R u121 Z2957 121),(R Z5214 u22 22)⟩,⟨⟨(R u7 Z723 7),(R Z7305 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1987 7),Z3386,(R Z5653 u38 38)⟩,⟨⟨Z1103,(R Z7700 u24 24),Z1103,Z1103⟩,Z2249,Z3732,Z6108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),(R (R Z7739 u28 28) u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2295,Z3864⟩,⟨⟨(R u71 Z322 71),Z6900,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 Z1554 32),(R (R Z2608 u118 118) u122 122),(R Z4866 u76 76)⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z7164,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,Z1820,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117)⟩,⟨⟨(R Z806 u76 76),(R (R Z7451 u28 28) u52 52),(R Z806 u76 76),(R Z806 u76 76)⟩,Z2058,Z3471,(R (R Z5755 u50 50) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6468,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1274 121),(R Z7774 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2388 126),Z4393⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z6939,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,(R u1 Z1663 1),Z2659,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117)⟩,⟨⟨Z650,(R Z7244 u24 24),Z650,Z650⟩,(R u68 Z1860 68),(R u126 (R u121 Z3157 121) 126),Z5466⟩,⟨⟨(R u65 Z856 65),(R Z7486 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2128 121),Z3620,(R (R Z5796 u50 50) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z6596 u52 52),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1362 u28 28),Z7812,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R Z2452 u107 107) u127 127),(R (R Z4745 u50 50) u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z7036 u52 52),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1741,(R u63 (R u56 Z2834 56) 63),(R (R (R Z5025 u53 53) u107 107) u117 117)⟩,⟨⟨(R Z702 u94 94),(R Z7281 u52 52),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1954,Z3323,(R Z5542 u107 107)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7601,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2196,Z3689,(R (R (R Z5839 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨Z287,(R Z6712 u52 52),Z287,Z287⟩,Z1389,Z2498,(R (R (R Z4822 u53 53) u76 76) u117 117)⟩,⟨⟨Z493,(R Z7080 u52 52),Z493,Z493⟩,Z1764,(R u121 Z2961 121),(R Z5227 u22 22)⟩,⟨⟨(R u71 Z739 71),(R Z7390 u52 52),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1995 7),Z3415,(R (R Z5668 u53 53) u117 117)⟩,⟨⟨(R Z1123 u94 94),(R Z7708 u24 24),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2253,Z3756,Z6200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6404,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1174 71),(R (R Z7752 u28 28) u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2332,Z3880⟩,⟨⟨(R u71 Z330 71),Z6913,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1591,Z2613,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z615,(R Z7192 u28 28),Z615,Z615⟩,Z1846,Z3106,Z5421⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z7459 u52 52),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2074,Z3512,Z5763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6492,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1280 121),(R Z7780 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2394 126),(R Z4524 u38 38)⟩,⟨⟨(R u71 Z369 71),(R (R Z6982 u24 24) u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1692 65),Z2663,Z4952⟩,⟨⟨Z654,(R Z7253 u28 28),Z654,Z654⟩,(R u68 Z1864 68),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R Z5473 u107 107)⟩,⟨⟨Z897,(R Z7537 u52 52),Z897,Z897⟩,(R (R Z2159 u46 46) u58 58),Z3637,(R (R Z5802 u50 50) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1369,(R Z7825 u52 52),Z1369,Z1369⟩,Z2461,(R (R (R Z4775 u22 22) u76 76) u107 107)⟩,⟨⟨Z444,Z7059,Z444,Z444⟩,Z1750,(R (R Z2876 u120 120) u127 127),(R Z5036 u50 50)⟩,⟨⟨(R u7 Z707 7),(R Z7292 u52 52),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1973 u118 118),Z3341,Z5559⟩,⟨⟨(R Z1044 u22 22),(R Z7625 u52 52),(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2212,Z3708,Z6032⟩⟩,⟨⟨⟨Z293,Z6888,Z293,Z293⟩,Z1393,Z2503,(R (R (R Z4845 u53 53) u76 76) u117 117)⟩,⟨⟨Z517,(R Z7119 u24 24),Z517,Z517⟩,Z1788,(R u63 (R u57 Z3019 57) 63),(R (R Z5268 u22 22) u107 107)⟩,⟨⟨(R u71 Z746 71),(R Z7435 u24 24),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2012 71),Z3424,(R Z5678 u107 107)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R Z7715 u24 24),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2257,Z3762,Z6236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6284,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1146 7),(R (R Z7725 u24 24) u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2264,Z3830⟩,⟨⟨(R u7 Z306 7),Z6893,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1487,(R u121 Z2541 121),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z7135 u28 28) u52 52),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,(R (R Z1813 u67 67) u107 107),(R u57 Z3034 57),(R (R Z5280 u22 22) u107 107)⟩,⟨⟨(R u32 Z770 32),(R Z7441 u24 24),(R u32 Z770 32),(R u32 Z770 32)⟩,(R u71 Z2021 71),Z3441,(R Z5727 u38 38)⟩⟩,⟨⟨⟨Z35,Z6428,Z35,Z35⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z7765 u28 28),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,Z2346,Z3886⟩,⟨⟨(R u7 Z336 7),Z6925,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1604 u96 96) u127 127),Z2646,(R Z4878 u76 76)⟩,⟨⟨Z632,(R Z7216 u24 24),Z632,Z632⟩,(R u68 Z1851 68),Z3117,Z5426⟩,⟨⟨(R u65 Z843 65),(R Z7472 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2086 57),Z3613,(R Z5774 u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6516 u24 24),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7792 u52 52),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u63 Z2407 63),(R (R Z4716 u53 53) u117 117)⟩,⟨⟨(R u1 Z398 1),Z7004,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1701 65),Z2700,Z4971⟩,⟨⟨Z680,Z7260,Z680,Z680⟩,Z1902,(R u126 Z3302 126),(R (R Z5484 u53 53) u117 117)⟩,⟨⟨(R u90 Z910 90),(R Z7590 u28 28),(R u90 Z910 90),(R u90 Z910 90)⟩,Z2180,Z3647,(R (R Z5819 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6672,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1378,Z7845,Z1378,Z1378⟩,(R (R Z2480 u46 46) u64 64),(R Z4803 u76 76)⟩,⟨⟨(R Z464 u26 26),(R Z7072 u28 28),(R Z464 u26 26),(R Z464 u26 26)⟩,Z1755,(R u121 Z2954 121),(R (R Z5052 u53 53) u117 117)⟩,⟨⟨(R u7 Z719 7),Z7302,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1981 7),Z3382,Z5570⟩,⟨⟨(R Z1072 u117 117),(R (R Z7693 u24 24) u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2246,Z3722,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6308 u24 24),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1161 71),(R (R Z7732 u24 24) u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2282,Z3860⟩,⟨⟨(R u71 Z318 71),Z6897,(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1497 u94 94),(R Z2556 u117 117),(R (R Z4862 u50 50) u76 76)⟩,⟨⟨Z550,Z7141,Z550,Z550⟩,(R (R Z1817 u67 67) u107 107),Z3071,(R (R (R Z5288 u22 22) u53 53) u117 117)⟩,⟨⟨Z780,(R Z7446 u28 28),Z780,Z780⟩,Z2030,Z3452,(R (R (R Z5748 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6452 u24 24),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z7769,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u126 Z2382 126),Z4316⟩,⟨⟨(R u71 Z362 71),(R Z6936 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),Z2655,(R (R (R Z4885 u53 53) u76 76) u117 117)⟩,⟨⟨Z646,(R Z7241 u24 24),Z646,Z646⟩,(R u68 Z1857 68),(R Z3121 u122 122),(R Z5457 u38 38)⟩,⟨⟨(R u65 Z851 65),(R Z7481 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2117 121),Z3617,(R (R Z5790 u50 50) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z6580,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z7801 u52 52),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R Z2449 u107 107),(R Z4741 u76 76)⟩,⟨⟨(R u65 Z422 65),(R Z7020 u52 52),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1734 u38 38),(R (R Z2718 u84 84) u120 120),Z5014⟩,⟨⟨Z693,Z7267,Z693,Z693⟩,(R Z1922 u117 117),Z3320,(R (R Z5504 u53 53) u117 117)⟩,⟨⟨Z958,(R Z7594 u28 28),Z958,Z958⟩,(R Z2187 u122 122),Z3663,(R (R Z5828 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6688,(R Z269 u38 38),(R Z269 u38 38)⟩,Z1386,Z2488,(R (R Z4807 u50 50) u76 76)⟩,⟨⟨(R u90 Z485 90),Z7077,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1759,(R u121 Z2958 121),(R Z5215 u22 22)⟩,⟨⟨(R u7 Z725 7),(R Z7322 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1990 7),Z3390,(R Z5656 u38 38)⟩,⟨⟨Z1105,(R Z7701 u24 24),Z1105,Z1105⟩,Z2250,Z3735,Z6112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6340,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),(R Z7741 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2310,Z3866⟩,⟨⟨(R u71 Z324 71),(R Z6906 u24 24),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u63 (R u32 Z1557 32) 63),(R Z2610 u122 122),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z7165 u52 52),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,Z1823,Z3102,(R (R (R Z5303 u22 22) u53 53) u117 117)⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z7456,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z2061,Z3472,(R (R (R Z5757 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6472,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1276 121),Z7777,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2390 126),(R (R Z4405 u53 53) u117 117)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z6941,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,(R u1 Z1666 1),Z2660,(R Z4927 u22 22)⟩,⟨⟨Z651,(R Z7245 u24 24),Z651,Z651⟩,Z1861,(R u126 Z3195 126),(R Z5467 u50 50)⟩,⟨⟨Z859,(R Z7488 u52 52),Z859,Z859⟩,Z2136,Z3632,(R Z5797 u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z6600,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1363 u28 28),(R Z7813 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2453 u107 107) u127 127),(R Z4746 u76 76)⟩,⟨⟨(R u65 Z431 65),Z7044,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1744,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z5030 u50 50)⟩,⟨⟨(R Z703 u94 94),Z7283,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1957,Z3326,Z5546⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7602,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2198,Z3690,(R (R Z5848 u53 53) u117 117)⟩⟩,⟨⟨⟨Z290,Z6884,Z290,Z290⟩,Z1390,Z2500,(R Z4839 u76 76)⟩,⟨⟨Z503,Z7086,Z503,Z503⟩,Z1765,(R u121 Z2962 121),(R Z5228 u22 22)⟩,⟨⟨(R u71 Z740 71),(R Z7393 u52 52),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1996 7),Z3417,Z5670⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z7712 u24 24),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2254,Z3758,Z6212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6408 u24 24),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),(R Z7753 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2336,Z3881⟩,⟨⟨(R u71 Z331 71),Z6919,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1600 u96 96),Z2632,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117)⟩,⟨⟨Z620,Z7195,Z620,Z620⟩,Z1847,Z3107,(R Z5422 u107 107)⟩,⟨⟨(R u1 Z814 1),Z7463,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2078,Z3519,Z5766⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6496 u24 24) u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1316 90),Z7787,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2396,(R Z4548 u38 38)⟩,⟨⟨(R u71 Z370 71),(R Z6983 u24 24),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1694 65),Z2664,Z4956⟩,⟨⟨Z657,(R (R Z7255 u28 28) u52 52),Z657,Z657⟩,Z1865,(R u63 Z3231 63),(R (R (R Z5477 u53 53) u107 107) u117 117)⟩,⟨⟨(R u90 Z899 90),(R Z7568 u28 28),(R u90 Z899 90),(R u90 Z899 90)⟩,(R (R Z2162 u46 46) u58 58),Z3641,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6648 u52 52),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,(R Z7828 u52 52),Z1372,Z1372⟩,Z2463,(R (R Z4776 u22 22) u76 76)⟩,⟨⟨Z453,Z7060,Z453,Z453⟩,Z1751,(R (R Z2877 u117 117) u127 127),Z5037⟩,⟨⟨(R u7 Z710 7),(R Z7297 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1974 u118 118),Z3372,(R Z5560 u50 50)⟩,⟨⟨(R Z1049 u53 53),(R (R Z7688 u24 24) u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2242,Z3710,Z6040⟩⟩,⟨⟨⟨Z294,Z6889,Z294,Z294⟩,(R u90 Z1424 90),Z2504,(R Z4847 u76 76)⟩,⟨⟨Z518,(R Z7123 u24 24),Z518,Z518⟩,Z1790,(R u57 Z3022 57),(R Z5270 u22 22)⟩,⟨⟨(R u71 Z748 71),(R Z7436 u24 24),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2013 71),Z3425,(R (R Z5698 u53 53) u117 117)⟩,⟨⟨Z1129,(R (R Z7716 u24 24) u52 52),Z1129,Z1129⟩,Z2258,Z3763,Z6240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6292,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1148 7),(R Z7727 u24 24),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2268,Z3854⟩,⟨⟨(R u7 Z312 7),Z6894,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1490,(R u121 Z2542 121),(R (R Z4857 u38 38) u76 76)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z7137,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,(R Z1814 u67 67),(R u121 Z3046 121),(R Z5285 u22 22)⟩,⟨⟨Z771,(R (R Z7442 u24 24) u52 52),Z771,Z771⟩,(R u71 Z2022 71),Z3443,(R (R (R Z5728 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6432,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z7766 u28 28) u52 52),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,Z2347,Z3898⟩,⟨⟨(R u7 Z338 7),Z6927,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1605 u127 127),Z2648,(R (R (R Z4879 u53 53) u76 76) u117 117)⟩,⟨⟨Z635,(R Z7217 u28 28),Z635,Z635⟩,(R u68 Z1853 68),(R Z3118 u122 122),(R (R Z5427 u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z7477 u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2089 57),Z3614,(R (R (R Z5775 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6524 u24 24),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z7793,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u63 Z2413 63),(R (R Z4734 u22 22) u76 76)⟩,⟨⟨(R u65 Z415 65),Z7005,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1703 65),Z2706,Z4972⟩,⟨⟨Z683,Z7261,Z683,Z683⟩,Z1919,(R (R (R Z3315 u96 96) u120 120) u127 127),Z5489⟩,⟨⟨(R Z913 u84 84),(R Z7591 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2183 u122 122),Z3649,(R Z5823 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6676,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1379,(R Z7846 u52 52),Z1379,Z1379⟩,Z2482,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R u90 Z472 90),Z7073,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1756,(R u121 Z2955 121),(R Z5208 u22 22)⟩,⟨⟨(R u7 Z720 7),Z7303,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1984 7),Z3384,(R (R Z5577 u53 53) u117 117)⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z7695 u24 24) u28 28) u52 52),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2247,Z3725,Z6092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6316,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1163 71),(R Z7737 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2285,Z3861⟩,⟨⟨(R u71 Z320 71),Z6898,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1498 u94 94),Z2602,(R Z4863 u76 76)⟩,⟨⟨Z553,(R Z7143 u52 52),Z553,Z553⟩,Z1818,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5292 u22 22) u50 50)⟩,⟨⟨Z799,(R Z7448 u28 28),Z799,Z799⟩,(R u56 Z2047 56),Z3469,(R Z5753 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6460,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z7771,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u126 Z2384 126),Z4340⟩,⟨⟨(R u71 Z363 71),Z6937,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),Z2657,(R Z4887 u76 76)⟩,⟨⟨Z647,(R Z7242 u24 24),Z647,Z647⟩,Z1858,(R Z3123 u122 122),(R (R Z5458 u38 38) u50 50)⟩,⟨⟨(R u65 Z853 65),Z7483,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2119 121),Z3618,(R Z5791 u107 107)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z6584,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1341,Z7809,Z1341,Z1341⟩,(R (R Z2450 u107 107) u127 127),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u65 Z424 65),(R Z7029 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1738 u38 38) u50 50),Z2825,Z5016⟩,⟨⟨(R Z699 u94 94),Z7274,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1923 u117 117),Z3321,(R Z5534 u38 38)⟩,⟨⟨Z961,(R (R Z7595 u28 28) u52 52),Z961,Z961⟩,(R Z2188 u122 122),Z3665,(R (R Z5833 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z6696 u52 52),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,Z1387,Z2489,(R (R (R Z4809 u53 53) u76 76) u117 117)⟩,⟨⟨(R u90 Z486 90),Z7078,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1760,(R u121 Z2959 121),(R (R Z5216 u22 22) u50 50)⟩,⟨⟨(R u71 Z733 71),(R Z7341 u52 52),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1992 7),Z3412,(R Z5663 u107 107)⟩,⟨⟨Z1108,(R Z7702 u24 24),Z1108,Z1108⟩,Z2251,Z3737,Z6168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6348,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1171 71),(R (R Z7746 u28 28) u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2318 u46 46) u61 61),Z3868⟩,⟨⟨(R u71 Z325 71),(R Z6907 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u63 (R u32 Z1560 32) 63),(R (R Z2611 u118 118) u122 122),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z599,(R Z7172 u52 52),Z599,Z599⟩,Z1829,Z3103,(R (R (R Z5308 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z808 u96 96),Z7457,(R Z808 u96 96),(R Z808 u96 96)⟩,Z2067,Z3500,(R Z5759 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6476,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1277 121),Z7778,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2391 126),(R (R Z4408 u53 53) u117 117)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z6942,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,(R u1 Z1672 1),Z2661,(R Z4930 u22 22)⟩,⟨⟨Z652,(R (R Z7246 u24 24) u52 52),Z652,Z652⟩,(R u68 Z1862 68),(R u126 Z3198 126),Z5468⟩,⟨⟨Z864,(R Z7491 u28 28),Z864,Z864⟩,Z2151,Z3633,(R (R (R Z5798 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z6632,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R Z1364 u28 28),Z7822,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2454,(R (R (R Z4747 u53 53) u76 76) u117 117)⟩,⟨⟨Z436,Z7048,Z436,Z436⟩,Z1746,(R (R (R Z2873 u117 117) u120 120) u127 127),Z5031⟩,⟨⟨(R Z704 u94 94),Z7284,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1963,Z3333,(R Z5552 u107 107)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7603 u52 52),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2207,Z3691,(R (R (R Z5858 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨Z291,Z6886,Z291,Z291⟩,Z1391,Z2501,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z514,(R Z7097 u28 28),Z514,Z514⟩,Z1773,(R u121 Z2963 121),(R (R (R Z5231 u22 22) u53 53) u117 117)⟩,⟨⟨(R u71 Z742 71),(R Z7413 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2007 71),Z3420,(R Z5673 u107 107)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7713 u24 24),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2255,Z3759,Z6224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6412 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z7758 u28 28),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2339,Z3882⟩,⟨⟨(R u71 Z332 71),(R Z6922 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1601 u96 96) u127 127),(R Z2635 u52 52),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z621,Z7197,Z621,Z621⟩,(R u68 Z1848 68),Z3114,Z5423⟩,⟨⟨(R u1 Z817 1),Z7464,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2079 u120 120),Z3572,(R Z5768 u50 50)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6500 u24 24),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1317 90),Z7788,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2401,(R Z4595 u107 107)⟩,⟨⟨Z387,(R Z6987 u24 24),Z387,Z387⟩,(R u65 Z1695 65),Z2665,Z4958⟩,⟨⟨Z663,(R Z7256 u28 28),Z663,Z663⟩,Z1871,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5481⟩,⟨⟨(R u90 Z907 90),(R (R Z7578 u24 24) u28 28),(R u90 Z907 90),(R u90 Z907 90)⟩,Z2164,Z3642,(R (R (R Z5812 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6652,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1373,(R Z7838 u52 52),Z1373,Z1373⟩,Z2472,(R (R Z4777 u22 22) u76 76)⟩,⟨⟨Z455,Z7061,Z455,Z455⟩,Z1752,(R u57 Z2941 57),(R (R Z5038 u53 53) u117 117)⟩,⟨⟨(R u7 Z713 7),Z7298,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1975 u118 118),Z3373,(R (R Z5562 u53 53) u117 117)⟩,⟨⟨Z1051,(R (R Z7689 u24 24) u28 28),Z1051,Z1051⟩,Z2243,Z3713,Z6044⟩⟩,⟨⟨⟨Z295,(R Z6890 u24 24),Z295,Z295⟩,(R (R (R Z1445 u76 76) u84 84) u96 96),Z2505,(R (R Z4849 u38 38) u76 76)⟩,⟨⟨Z519,(R Z7124 u24 24),Z519,Z519⟩,Z1791,(R u63 (R u57 Z3029 57) 63),(R (R (R Z5273 u22 22) u53 53) u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z7437 u24 24),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2016 71),Z3427,(R (R Z5703 u53 53) u117 117)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7721 u24 24) u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2260,Z3764,Z6248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6300,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1149 7),(R (R Z7728 u24 24) u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2279,Z3858⟩,⟨⟨(R u7 Z315 7),Z6895,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1495 u94 94),(R u121 Z2547 121),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z7138,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R (R Z1815 u67 67) u107 107),(R u121 Z3048 121),(R (R Z5286 u22 22) u50 50)⟩,⟨⟨(R u32 Z774 32),(R Z7444 u28 28),(R u32 Z774 32),(R u32 Z774 32)⟩,(R u71 Z2023 71),Z3445,(R Z5733 u38 38)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6440,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1248 57),(R Z7767 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2377 126),(R (R (R Z4036 u53 53) u76 76) u117 117)⟩,⟨⟨(R u7 Z343 7),Z6928,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),Z2649,(R (R Z4883 u50 50) u76 76)⟩,⟨⟨Z641,(R Z7239 u24 24),Z641,Z641⟩,(R u68 Z1854 68),(R Z3119 u122 122),(R Z5454 u38 38)⟩,⟨⟨(R u65 Z847 65),Z7479,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 Z2095 57),Z3615,(R (R Z5779 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6532 u24 24),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z7794 u52 52),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,Z2423,(R Z4736 u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z7007 u52 52),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1704 65),(R (R Z2715 u84 84) u120 120),(R (R Z4975 u53 53) u117 117)⟩,⟨⟨Z685,Z7262,Z685,Z685⟩,(R Z1920 u117 117),Z3317,(R (R (R Z5495 u50 50) u53 53) u117 117)⟩,⟨⟨(R u20 Z926 20),(R Z7592 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,(R Z2185 u122 122),Z3651,(R (R (R Z5824 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨Z247,Z6680,Z247,Z247⟩,⟨Z1381,(R Z7848 u52 52),Z1381,Z1381⟩,Z2485,(R Z4805 u76 76)⟩,⟨⟨(R u90 Z476 90),Z7074,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1757,(R u121 Z2956 121),(R Z5212 u22 22)⟩,⟨⟨(R u7 Z722 7),Z7304,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1986 7),Z3385,(R (R Z5582 u53 53) u117 117)⟩,⟨⟨(R Z1075 u117 117),(R (R Z7696 u24 24) u28 28),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2248,Z3727,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),(R Z7738 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2291 u76 76) u107 107),Z3863⟩,⟨⟨(R u71 Z321 71),(R Z6899 u52 52),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1553,(R (R Z2607 u118 118) u122 122),(R (R (R Z4864 u53 53) u76 76) u117 117)⟩,⟨⟨Z559,Z7163,Z559,Z559⟩,Z1819,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5294 u22 22) u53 53) u117 117)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z7450 u28 28),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R Z2052 u38 38),Z3470,(R Z5754 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6464,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7772,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u126 Z2386 126),(R (R Z4356 u53 53) u117 117)⟩,⟨⟨(R u71 Z364 71),Z6938,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1659,Z2658,(R (R Z4889 u50 50) u76 76)⟩,⟨⟨Z649,(R Z7243 u24 24),Z649,Z649⟩,(R u68 Z1859 68),(R u126 (R u121 Z3156 121) 126),Z5465⟩,⟨⟨(R u65 Z854 65),(R Z7484 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2126 121),Z3619,(R (R (R Z5792 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z6592,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1358,(R Z7810 u52 52),Z1358,Z1358⟩,(R Z2451 u127 127),(R Z4744 u76 76)⟩,⟨⟨(R u65 Z428 65),(R Z7032 u52 52),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1740,(R u63 (R u56 Z2830 56) 63),(R Z5022 u107 107)⟩,⟨⟨(R Z701 u94 94),(R Z7276 u52 52),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1951,Z3322,(R Z5535 u38 38)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7596 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2194,Z3670,(R Z5838 u50 50)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z6708,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,Z1388,Z2495,(R Z4819 u76 76)⟩,⟨⟨(R Z488 u76 76),Z7079,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1761,(R u121 Z2960 121),(R (R (R Z5218 u22 22) u53 53) u117 117)⟩,⟨⟨(R u71 Z736 71),(R Z7381 u52 52),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1993 7),Z3413,Z5665⟩,⟨⟨Z1114,(R (R Z7703 u24 24) u52 52),Z1114,Z1114⟩,Z2252,Z3752,Z6188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6400,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),(R Z7750 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2325,Z3875⟩,⟨⟨(R u71 Z326 71),Z6908,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1590,(R (R Z2612 u118 118) u122 122),(R (R (R Z4870 u50 50) u76 76) u107 107)⟩,⟨⟨Z609,(R Z7191 u24 24),Z609,Z609⟩,Z1845,Z3104,Z5419⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z7458,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z2071,Z3505,Z5761⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6484,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1279 121),Z7779,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2393 126),Z4473⟩,⟨⟨(R u71 Z368 71),(R Z6961 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1689 65),Z2662,(R (R Z4931 u22 22) u50 50)⟩,⟨⟨Z653,(R Z7248 u28 28),Z653,Z653⟩,(R u68 Z1863 68),(R u126 Z3202 126),(R (R Z5469 u53 53) u117 117)⟩,⟨⟨(R u90 Z895 90),Z7535,(R u90 Z895 90),(R u90 Z895 90)⟩,(R (R Z2157 u46 46) u58 58),Z3635,(R Z5800 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6636,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1366 u28 28),Z7823,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2459,(R (R Z4774 u22 22) u76 76)⟩,⟨⟨Z440,(R Z7058 u28 28),Z440,Z440⟩,Z1749,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5032 u53 53) u117 117)⟩,⟨⟨Z705,(R Z7285 u52 52),Z705,Z705⟩,(R Z1971 u118 118),Z3337,(R (R Z5553 u50 50) u107 107)⟩,⟨⟨(R (R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28) u52 52),Z7623,(R (R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28) u52 52),(R (R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28) u52 52)⟩,Z2210,Z3696,(R (R Z5864 u53 53) u117 117)⟩⟩,⟨⟨⟨Z292,Z6887,Z292,Z292⟩,Z1392,Z2502,(R Z4842 u76 76)⟩,⟨⟨Z515,Z7098,Z515,Z515⟩,Z1787,(R (R u121 Z2964 121) u122 122),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117)⟩,⟨⟨(R u71 Z745 71),Z7418,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2010 71),Z3422,(R (R (R Z5676 u53 53) u107 107) u117 117)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z7714 u24 24),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2256,Z3760,Z6232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6416,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z7761 u28 28) u52 52),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,Z2342,Z3883⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z6923,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,(R (R Z1602 u96 96) u127 127),Z2643,(R Z4876 u76 76)⟩,⟨⟨Z628,Z7199,Z628,Z628⟩,Z1849,Z3115,Z5424⟩,⟨⟨(R u1 Z823 1),Z7465,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2080 u120 120),Z3575,Z5769⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6508 u24 24),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1322 90),(R Z7789 u52 52),(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2402,(R Z4604 u107 107)⟩,⟨⟨(R u1 Z389 1),(R Z6988 u24 24),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1698 65),Z2694,Z4959⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7257,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z1893 u38 38),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5482 u50 50)⟩,⟨⟨(R u90 Z908 90),(R Z7588 u28 28),(R u90 Z908 90),(R u90 Z908 90)⟩,Z2169,Z3644,(R Z5817 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6656,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1374,Z7843,Z1374,Z1374⟩,(R (R Z2475 u46 46) u64 64),(R (R (R Z4778 u22 22) u50 50) u76 76)⟩,⟨⟨(R Z461 u26 26),Z7063,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1753,(R u57 Z2946 57),(R (R (R Z5043 u50 50) u53 53) u117 117)⟩,⟨⟨(R u7 Z714 7),Z7299,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1976 u118 118),Z3375,(R Z5566 u50 50)⟩,⟨⟨Z1054,(R (R Z7690 u24 24) u28 28),Z1054,Z1054⟩,Z2244,Z3715,Z6056⟩⟩,⟨⟨⟨Z296,(R Z6891 u28 28),Z296,Z296⟩,Z1461,Z2506,(R (R Z4852 u38 38) u76 76)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z7126 u24 24) u52 52),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1794,(R u63 (R u57 Z3030 57) 63),(R (R Z5277 u22 22) u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z7439 u24 24),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2018 71),Z3430,(R (R (R Z5713 u38 38) u53 53) u117 117)⟩,⟨⟨(R u7 Z1143 7),(R Z7723 u24 24),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2261,Z3787,(R Z6252 u24 24)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17886 ok17886)
