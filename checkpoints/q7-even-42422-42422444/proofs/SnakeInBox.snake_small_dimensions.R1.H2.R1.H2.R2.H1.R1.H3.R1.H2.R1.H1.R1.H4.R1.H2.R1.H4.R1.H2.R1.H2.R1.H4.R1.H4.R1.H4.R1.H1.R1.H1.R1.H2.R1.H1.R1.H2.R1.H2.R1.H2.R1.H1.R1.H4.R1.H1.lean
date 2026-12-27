import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s36419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 57349) (lf 57349)) (node (lf 123156108132508) (lf 126455380754476) (lf 123156108132508) (lf 123156108132508)) (node (lf 14564335813) (lf 6125012663782550487052) (lf 14564335813) (lf 14564335813)) (node (lf 1876069) (lf 828753601907441700) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 136353133035596) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 720658405899026452) (lf 5436465223) (lf 5436465223)) (node (lf 1941733) (lf 1071957878195994672) (lf 1941733) (lf 1941733))) (node (node (lf 14026940553) (lf 16643981323) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 999876090942701580) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 828750302432985110) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956054201) (lf 8781623061066245931070) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120409073901723) (lf 1026943867054456856) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015844192430) (lf 7010555456314998652936) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832803997) (lf 1044926383350136858) (lf 14832803997) (lf 14832803997)) (lf 3195163))) (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 8265123224305089069100) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 7010501415318493364236) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 7674701308757696561188) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 196619) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 125359358771296) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 792721498568917012) (lf 14966972615) (lf 14966972615)) (node (lf 7449747505) (lf 1044949474571059248) (lf 7449747505) (lf 7449747505))) (node (node (lf 945853788618670227) (lf 954848888546885656) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015777091751) (lf 7453115184498247565320) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 1044928582104989718) (lf 66526426865689) (lf 66526426865689)) (node (lf 210014640652350) (lf 1071984267951456326) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 33537050976269) (lf 8264961085922410414108) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161600707) (lf 8191210127429340741640) (lf 14161600707) (lf 14161600707)) (node (lf 123160269373646) (lf 1044949473094664218) (lf 123160269373646) (lf 123160269373646)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 6912598055) (lf 126456051843126) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921925) (lf 7010555458514021908492) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 936849888703545382) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 837769595577647158) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 8412724216084984234060) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 855780690384781332) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023603) (lf 127556503666756) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 1026920777309929496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 6493929528659879837704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765561280206010400794) (lf 7674701301061115166742) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3178761)) (node (node (lf 2214846491) (lf 8043699236229295472668) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 1044953869933281288) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 7010555469509138186272) (lf 123710025212113) (lf 123710025212113)) (lf 3522871))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (node (lf 162730271342600) (lf 12482953274) (lf 162730271342600) (lf 162730271342600)) (node (lf 114912724082829) (lf 7453367388276404027404) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906463915) (lf 8191327237512327004198) (lf 15906463915) (lf 15906463915))) (node (node (lf 1140957193) (lf 14228217940) (lf 1140957193) (lf 1140957193)) (node (lf 401425) (lf 1035947767908483158) (lf 401425) (lf 401425)) (node (lf 51133264076869) (lf 127556636950548) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798679) (lf 1071975470918910040) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573011789929414664) (lf 1035940071326973976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104466155454618) (lf 828750301493461000) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241869901) (lf 7969930271034297679894) (lf 6241869901) (lf 6241869901)) (lf 3326223)) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504854511622) (lf 909804095509004300) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9445746397716005191840) (lf 8191210140623480274976) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260743)))) (node (node (node (node (lf 548869) (lf 3473749) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 8043699245025388494892) (lf 1335331) (lf 1335331)) (node (lf 14564237449) (lf 7453178237092054122508) (lf 14564237449) (lf 14564237449)) (node (lf 107598678076771388835266596) (lf 7010528450110397169700) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 125358553464916) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989323) (lf 936831191234035732) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 7969849220534656024624) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 1117004867103031372) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 999887086058979360) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215151126) (lf 7969714098252183502870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 8191291225207982391364) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8043618172539944263818) (lf 1117018059967332376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 860289795624386718) (lf 8191147077034557440008) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034775) (lf 1044931880908357658) (lf 53332690034775) (lf 53332690034775)) (lf 3326235))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 6778363941) (lf 8412724198492798189612) (lf 6778363941) (lf 6778363941)) (node (lf 12175256455500821782538) (lf 7674593209172499939340) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108608643271) (lf 7969885242734605287460) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046280383705464964) (lf 123154362794008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 136354743648356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465229) (lf 936836688792256532) (lf 5436465229) (lf 5436465229)) (node (lf 202317387923504) (lf 882809992917844030) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10182728842672787832836) (lf 1026906483658555416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 675614712372822024) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987498008) (lf 7305703369191469744150) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17249009888) (lf 8191327260602071187536) (lf 17249009888) (lf 17249009888))) (node (node (lf 85837127663780156267462668) (lf 8264979100320919928860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 7969876220142187741192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269275294) (lf 6493992592248802672672) (lf 123160269275294) (lf 123160269275294)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 8265060179407863906358) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140421) (lf 8191147079233580695564) (lf 51132727140421) (lf 51132727140421)) (node (lf 8781695141208057757862) (lf 1071957877524906022) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695889) (lf 954863185621057590) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1008922871206690900) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 127555160375316) (lf 5704933395) (lf 5704933395)) (node (lf 135255098540210) (lf 999907981276201030) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 819742003734659206) (lf 13690830872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638710399003) (lf 7969669054559328321544) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066955) (lf 8781505945485701529622) (lf 122610245066955) (lf 122610245066955)) (lf 3326217)) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 1071984263790706696) (lf 15369674949) (lf 15369674949)) (node (lf 123710025179297) (lf 7969786161343779700768) (lf 123710025179297) (lf 123710025179297)) (lf 3522875))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 126456320278586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 1044943974596919308) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723248842) (lf 7010555475006696325162) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 2214731785) (lf 14630469639) (lf 2214731785) (lf 2214731785)) (node (lf 97318457409680) (lf 1117015860944044118) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974708232082422267924) (lf 127557308121108) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130743) (lf 7674728344649111994430) (lf 16712130743) (lf 16712130743))) (node (node (lf 32437539397651) (lf 1026937269984591896) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124077) (lf 8191075019440519381000) (lf 4094124077) (lf 4094124077)) (node (lf 6510321693) (lf 1044953870872805398) (lf 6510321693) (lf 6510321693)) (lf 3227925)) (node (node (lf 1318945) (lf 8486529180390187106332) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 127552744226828) (lf 15503843527) (lf 15503843527)) (node (lf 6913040483) (lf 8191237162221244547104) (lf 6913040483) (lf 6913040483)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3408215) (lf 548875) (lf 548875)) (node (lf 6644097059) (lf 9150503889449974857772) (lf 6644097059) (lf 6644097059)) (node (lf 15638077577) (lf 8781343810401557757964) (lf 15638077577) (lf 15638077577)) (node (lf 128108474179749) (lf 7305703376888051138596) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 15033172054) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 747682203089190932) (lf 7449862223) (lf 7449862223)) (node (lf 7449927727) (lf 7674737344151785357360) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 119852807929867) (lf 1812127763) (lf 1812127763)) (node (lf 1458340) (lf 936853183950094398) (lf 1458340) (lf 1458340)) (node (lf 53332287348821) (lf 6493992586751244533782) (lf 53332287348821) (lf 53332287348821)) (node (lf 761917) (lf 8781560015069509140550) (lf 761917) (lf 761917))) (node (node (lf 18143888236557) (lf 7822194192156302082076) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644342851) (lf 972878683709308936) (lf 6644342851) (lf 6644342851)) (node (lf 6510338127) (lf 7674701303260138422298) (lf 6510338127) (lf 6510338127)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3244383) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 102266795671606) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 7010528436916257636364) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777063) (lf 828759099599880230) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 837764098019508268) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 8412670172889455689804) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 855774093314916372) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 972881985465417790) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 954857684640038936) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 855758700151996424) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1044931880639922198) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 8781650092559614853200) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 10469687324) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021381) (lf 1044943974328483848) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018337) (lf 828753601639006240) (lf 53332690018337) (lf 53332690018337)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 8486457137089800208438) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458639373) (lf 936849886958714892) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835916005) (lf 1044939578295173158) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302663) (lf 12482723851) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 8412697198885266473044) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 891817184522125332) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 999910180299456586) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 15033171992) (lf 18143619768329) (lf 18143619768329)) (node (lf 11584834534455804051482) (lf 6272586614173472079880) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 999920078253867210) (lf 1044942875756363798) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260685)) (node (node (lf 6375596055) (lf 8412670146501176623132) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 738667307118788620) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961569) (lf 891813892027105312) (lf 123709890961569) (lf 123709890961569)) (lf 3178821))) (node (node (node (lf 1677860873) (lf 3449251) (lf 1677860873) (lf 1677860873)) (node (lf 102815948431523) (lf 1026922976333447226) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 1044946173620207628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857051963562) (lf 1044949474168406058) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5436088337) (lf 15033171979) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 8486511200076538052698) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 1071978764487606292) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988264583256) (lf 7969885257028256448574) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590957989897410068490) (lf 123151745466392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 7969732104954111623176) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305051) (lf 1071984264730230806) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 10625473221738958618640) (lf 8412553061706957799468) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15637995717) (lf 7010438364923710062604) (lf 15637995717) (lf 15637995717)) (node (lf 1876195) (lf 7969930276531855818784) (lf 1876195) (lf 1876195)) (lf 3391821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 981879282807259180) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476048404616) (lf 7010483400919983849484) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1044961022799544484) (lf 855785095276511268) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 112710479126669) (lf 1105931) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 123159932829786) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 909811792090447892) (lf 16040730831) (lf 16040730831)) (node (lf 16040911023) (lf 8781541988576371720240) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 1026943869671735392) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 999910175803162698) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348761) (lf 7969741119849947774998) (lf 53332287348761) (lf 53332287348761)) (node (lf 1941725) (lf 8191327255104513048646) (lf 1941725) (lf 1941725))) (node (node (lf 33537319477269) (lf 8486276978811053899804) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624713411) (lf 7231979435594699227144) (lf 13624713411) (lf 13624713411)) (node (lf 6376054815) (lf 8191246166121964421146) (lf 6376054815) (lf 6376054815)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 12214517814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 7969759128750899150860) (lf 14698537163) (lf 14698537163)) (node (lf 131407143526567) (lf 855785095410728998) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 918828891312324652) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1026932871938097228) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 936839987327189012) (lf 15101206733) (lf 15101206733)) (node (lf 679987) (lf 891820490707484740) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 1116987273641295896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 127552475791368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 999900282413105174) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 1071984269159415896) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084556) (lf 126454307012636) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931139) (lf 7969930263337716285448) (lf 13758931139) (lf 13758931139)) (node (lf 12986944728738600517664) (lf 8191102054232423186464) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457325))) (node (node (node (lf 882795696314450053) (lf 3408241) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 2617548809) (lf 8412724203990356328502) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939109294114897932) (lf 7674701295563557027852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136355080093924) (lf 8781541983078813581350) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695903) (lf 13690830859) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 8486529211176512684116) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1071961172301299732) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 127557308973136) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233365) (lf 954875276826345496) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911276699) (lf 1044919785072312328) (lf 105015911276699) (lf 105015911276699)) (node (lf 999919527894007962) (lf 1044943975268007958) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211535)) (node (node (lf 12819112095) (lf 1008892084881113116) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 101164465160204) (lf 1630279) (lf 1630279)) (node (lf 141302345441441) (lf 1071957877122252832) (lf 141302345441441) (lf 141302345441441)) (lf 3342661))) (node (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 11745452195) (lf 119860458373196) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 1044949472155140108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892973) (lf 936849889374634032) (lf 892973) (lf 892973))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 8486529217773582450784) (lf 1532083) (lf 1532083)) (node (lf 120960574963908) (lf 8191048005539336503318) (lf 120960574963908) (lf 120960574963908)) (node (lf 141303956299961) (lf 8191291221909447508030) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 102814874558611) (lf 1008926169741606936) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 7674593206973476683784) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305045) (lf 7674566195271317061658) (lf 15101305045) (lf 15101305045)) (lf 3326231)) (node (node (lf 123705863954589) (lf 11543429164) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027382921) (lf 7969669056758351577100) (lf 14027382921) (lf 14027382921)) (node (lf 15504007363) (lf 1044953871543894048) (lf 15504007363) (lf 15504007363)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 136350985551916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638077637) (lf 6272586616372495335436) (lf 15638077637) (lf 15638077637)) (node (lf 13134604257418382426180) (lf 7305658340891777351716) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 14227783764) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 792716001010696212) (lf 6376005711) (lf 6376005711)) (node (lf 1941709) (lf 7305766433879904206896) (lf 1941709) (lf 1941709))) (node (node (lf 11879587985) (lf 16644137080) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 936831193717538838) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 7010483406417541988374) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 1044957172092092478) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073868947) (lf 1035951066443415576) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844192414) (lf 7305703361494888349704) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832738461) (lf 7231889373497756303386) (lf 14832738461) (lf 14832738461)) (lf 3244315))) (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 8412697176895033917484) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 1044925282898968588) (lf 50033081294923) (lf 50033081294923)) (node (lf 13208400242012121219142) (lf 7969849213937586257956) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552966797) (lf 112155286503435) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 126458870415456) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 101165807435796) (lf 16040714439) (lf 16040714439)) (node (lf 202317522370640) (lf 8191327243009885143088) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 46730922074131) (lf 85767678558232) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091735) (lf 7674476113383164837896) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769369) (lf 828759098526138390) (lf 66526963769369) (lf 66526963769369)) (node (lf 210014640521278) (lf 1044949476315889738) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 51129237020685) (lf 8412535038512355262492) (lf 51129237020685) (lf 51129237020685)) (node (lf 15235342531) (lf 1044939576281907208) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708908190) (lf 1044953871141240858) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3375461) (lf 1409392645) (lf 1409392645)) (node (lf 6912663591) (lf 136351656640566) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921869) (lf 7453277316283856453644) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 972878685722574886) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 12214919222) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 9150593979034708475980) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 936845484885409812) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 909835988728627270) (lf 1859795) (lf 1859795))) (node (node (lf 86871553228934) (lf 12482723864) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711622839) (lf 828744803935240200) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 7969849206241004863510) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211529)) (node (node (lf 2214846487) (lf 8265060165114212745244) (lf 2214846487) (lf 2214846487)) (node (lf 14295867589) (lf 8781623031379431981064) (lf 14295867589) (lf 14295867589)) (node (lf 123710025212065) (lf 7231916398394055458848) (lf 123710025212065) (lf 123710025212065)) (lf 3359035))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 162730942431240) (lf 119859250413626) (lf 162730942431240) (lf 162730942431240)) (node (lf 121509793849541) (lf 7453376395475658784780) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040878251) (lf 1044953871946547238) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214731789) (lf 1106006) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 1117012562409111638) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 936859778536783892) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 127558248497246) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421438472) (lf 1117004865827602456) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 104466155389082) (lf 7010483398720960593928) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241869853) (lf 8191291199919214952470) (lf 6241869853) (lf 6241869853)) (lf 3424531)) (node (node (lf 12819095703) (lf 8412724189696705167388) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 936825693675880460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9445746397715736690848) (lf 1044939577892519968) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293511)))) (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 8265060173910305767468) (lf 2617548835) (lf 2617548835)) (node (lf 15637979273) (lf 7674539165976971395084) (lf 15637979273) (lf 15637979273)) (node (lf 13134604257418382180388) (lf 1044928583044513828) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 42333143932933) (lf 3359103) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 126458065109076) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 972859988789870612) (lf 7449731147) (lf 7449731147)) (node (lf 15906480301) (lf 8191210149419573297200) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 116557292945492) (lf 1543675923) (lf 1543675923)) (node (lf 12349489316) (lf 101166210785318) (lf 12349489316) (lf 12349489316)) (node (lf 103367511405016791359471638) (lf 8191075027137100775446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058409375531192) (lf 8191327254005001420868) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8043618172539877081226) (lf 1117019159478976536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 1044931879700398088) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 855785094605422618) (lf 6510338139) (lf 6510338139)) (lf 3391773))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 9150593961442522431532) (lf 11611185315) (lf 11611185315)) (node (lf 12175256455500754599946) (lf 8191102043237306908684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608643239) (lf 7969930278730879074340) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046286980976582794) (lf 126452897726488) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 136354877866086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223439) (lf 972865486348091412) (lf 6510223439) (lf 6510223439)) (node (lf 974965) (lf 891817192172601406) (lf 974965) (lf 974965))) (node (node (lf 83418980732527781374738436) (lf 1116978477548142616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669463) (lf 720650709317615624) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987481624) (lf 7674638250666331865110) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162371) (lf 1044953874765119568) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 8486340029205837201436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 7674737322161552801800) (lf 1613893) (lf 1613893)) (node (lf 122610177917086) (lf 7969732118148251156512) (lf 122610177917086) (lf 122610177917086)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 8412634131997808754742) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1044931879968833548) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076843046387410583718) (lf 7674701309857208188966) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302667) (lf 1008906381149601846) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 1026937269984608340) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 104465953177620) (lf 6107619411) (lf 6107619411)) (node (lf 991349) (lf 127556637884486) (lf 991349) (lf 991349))) (node (node (lf 18143619768341) (lf 14227767320) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576115739) (lf 8191029983444245594120) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066907) (lf 7453367393773962166294) (lf 122610245066907) (lf 122610245066907)) (lf 3178765)) (node (node (lf 4228112411) (lf 954848888681562140) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 675616911396077580) (lf 14295801989) (lf 14295801989)) (node (lf 141302345490641) (lf 8191147090228696973344) (lf 141302345490641) (lf 141302345490641)) (lf 3309887))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 136351925076026) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724033677) (lf 8781541968785162420236) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723248810) (lf 1044931881982099498) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288473609) (lf 14630838362) (lf 3288473609) (lf 3288473609)) (node (lf 11879694480) (lf 1117018059967332438) (lf 11879694480) (lf 11879694480)) (node (lf 102762974726246480931749908) (lf 999917870841004052) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 7969876249829001691198) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 1035944469373550616) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 1044923083607244808) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 8781623039076013375510) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 53328528793629) (lf 100067101294636) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035941177349128326) (lf 1071933684510261260) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778806339) (lf 7674737335355692335136) (lf 6778806339) (lf 6778806339)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 954857684774584364) (lf 11208532131) (lf 11208532131)) (node (lf 15638143113) (lf 6125039685380314759180) (lf 15638143113) (lf 15638143113)) (node (lf 130307497435301) (lf 7969786163542802956324) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 15301640278) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448523) (lf 765696601867108372) (lf 14027448523) (lf 14027448523)) (node (lf 909391) (lf 7969885249331675054128) (lf 909391) (lf 909391))) (node (node (lf 3422740499) (lf 123154362794070) (lf 3422740499) (lf 3422740499)) (node (lf 1507492) (lf 936857581996605510) (lf 1507492) (lf 1507492)) (node (lf 66526426882133) (lf 6494001593950499291158) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711431637323710524) (lf 7969930297422576746566) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 33537319477275) (lf 774704903586414620) (lf 33537319477275) (lf 33537319477275)) (node (lf 5033746499) (lf 999900281473581064) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 1044939577489866778) (lf 6376087639) (lf 6376087639)) (lf 3178785))) (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 8264979114614571089974) (lf 15369347237) (lf 15369347237)) (node (lf 13758980291) (lf 7231889365801174908940) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288199) (lf 7305703377987562766374) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385041) (lf 11543085063) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 8486457149184428113996) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 972867685371379732) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 999903583229689918) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 94563771711512) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 936823494652624904) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 8781442895090918227990) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 1071984268622544976) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 119857237147676) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953868503918561476612) (lf 8781541966586139164680) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332689952801) (lf 7010510433512864399392) (lf 53332689952801) (lf 53332689952801)) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 1008906378532274230) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114947140) (lf 127555697999884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257893) (lf 7674728331454972461094) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433735) (lf 12483387450) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 9150566961834990714964) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 936853181466918932) (lf 14295916739) (lf 14295916739)) (node (lf 991351) (lf 127556906319946) (lf 991351) (lf 991351))) (node (node (lf 48930482233367) (lf 15301640216) (lf 48930482233367) (lf 48930482233367)) (node (lf 11584825526706189451290) (lf 828747002958528520) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 999920078253867162) (lf 7674737329858134196246) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293453)) (node (node (lf 6375858207) (lf 8486457122796149047324) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 747674506507747340) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890896033) (lf 936849888300892192) (lf 123709890896033) (lf 123709890896033)) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611234467) (lf 8265123232001670463546) (lf 11611234467) (lf 11611234467)) (node (lf 8117504253868195217548) (lf 8781559983183671934988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1044953872214982698) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 9150593986731289870426) (lf 3959840803) (lf 3959840803)) (node (lf 990910679573217476) (lf 5903651740395191353366) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 206716307161204) (lf 8191246185913173721150) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 87421711769747) (lf 125351037157400) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 1044925282630533128) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 6125039693076896153626) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 87046200935750735069642768) (lf 8486340038001930223660) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277897) (lf 7231799293808627335180) (lf 13356277897) (lf 13356277897)) (node (lf 15369789635) (lf 8191291205416773091360) (lf 15369789635) (lf 15369789635)) (lf 3440973)))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1008900880974135340) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874094915720) (lf 7305631306099873546252) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1062975421309026468) (lf 891813892295540772) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 112711552868493) (lf 100064618266648) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 125358956118106) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 936833390257324052) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 1044946176036126768) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161207443) (lf 1035951068658057312) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 999913474338046032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882073) (lf 8191102048734865047574) (lf 66526426882073) (lf 66526426882073)) (node (lf 17181802716) (lf 1044953874094030918) (lf 17181802716) (lf 17181802716))) (node (node (lf 51129505521685) (lf 100066027552796) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161584323) (lf 7305766411889671651336) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 7674755346455666966554) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326241))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 8191120057635816423436) (lf 14698504387) (lf 14698504387)) (node (lf 127008828350631) (lf 882806693175001126) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 1008900883859898412) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8265123241897275113548) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 972868784883023892) (lf 14027432081) (lf 14027432081)) (node (lf 13651122103079349665842) (lf 909834889216999492) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84023517546404981246148614) (lf 12214255640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 5903633718300100444168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625001034) (lf 127555698081814) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3514795) (lf 1071984269562069086) (lf 3514795) (lf 3514795))) (node (node (lf 120956816408716) (lf 136349911810076) (lf 120956816408716) (lf 120956816408716)) (node (lf 14295802051) (lf 8191291192222633558024) (lf 14295802051) (lf 14295802051)) (node (lf 12986944728738600452128) (lf 1044926383752790048) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522861))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 3288653833) (lf 8486511180285328752694) (lf 3288653833) (lf 3288653833)) (node (lf 114912724082885) (lf 7969849200743446724620) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960227) (lf 7969930279830390702118) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695919) (lf 14227767303) (lf 1695919) (lf 1695919)) (node (lf 3288719405) (lf 9150611997831264501844) (lf 3288719405) (lf 3288719405)) (node (lf 981901281160872082) (lf 909834881834975252) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974951) (lf 1071971072872398928) (lf 974951) (lf 974951))) (node (node (lf 48929945329673) (lf 112155958018072) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911211163) (lf 6051252706886319079432) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 8781541974282720559126) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 14966595743) (lf 1026906483659030556) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 855760899175251980) (lf 56630687883331) (lf 56630687883331)) (node (lf 141302345375905) (lf 7231979448788838760480) (lf 141302345375905) (lf 141302345375905)) (lf 3162439))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 12550791339) (lf 123158993305676) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 1044953870201716748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 972878686393663536) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 15435874315) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 9150612004428334268512) (lf 1466531) (lf 1466531)) (node (lf 120960776315076) (lf 1044919786011836438) (lf 120960776315076) (lf 120960776315076)) (node (lf 136905775456441) (lf 1044949475510583358) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407060603027) (lf 1026940568519524376) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 7969741112153366380552) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 7969714100451206758426) (lf 15101305037) (lf 15101305037)) (lf 3424537)) (node (node (lf 123705863938193) (lf 119858310889516) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638143175) (lf 8191029985643268849676) (lf 15638143175) (lf 15638143175)) (node (lf 15504007331) (lf 8781623044573571514400) (lf 15504007331) (lf 15504007331)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 123156108132496) (lf 7822338316140471222316) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027366537) (lf 7010456379322219577356) (lf 14027366537) (lf 14027366537)) (node (lf 13134604257418382426148) (lf 7969741127546529169444) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 101165136265236) (lf 7449747535) (lf 7449747535)) (node (lf 1941677) (lf 7453340386469849055280) (lf 1941677) (lf 1941677))) (node (node (lf 14027071633) (lf 1026932874555457612) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 936833392740794394) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 7305631311597431685142) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315186392) (lf 1071984267414585406) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6862900449933387776138) (lf 1117015860944044056) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 7674638242969750470664) (lf 105015844126878) (lf 105015844126878)) (node (lf 8265136760400524181660) (lf 7969759136447480545306) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277083))) (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 8486484153190006341676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 828753600296828940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13208400242012121219110) (lf 1044939578160955428) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 6346382602072256233604) (lf 5771558919) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 136354475212896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 855771894291628052) (lf 16040845519) (lf 16040845519)) (node (lf 202317522370608) (lf 1044953872617635888) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 46731190542357) (lf 981870486713761816) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505339063) (lf 8190984947447971807240) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210438565912) (lf 7010555464011580047382) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 210014103650366) (lf 1044953874362466378) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 85837127663781805736280084) (lf 102265050841116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 7453367386077380771848) (lf 14161633475) (lf 14161633475)) (node (lf 123160269373598) (lf 1044957169676173338) (lf 123160269373598) (lf 123160269373598)) (lf 3408169))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 7822338321638029361206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 7674638245168773726220) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266394310) (lf 999900283486847014) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302673) (lf 12214255627) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 9150611993433217990732) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 972874282441244692) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 936857586492899398) (lf 1859763) (lf 1859763))) (node (node (lf 100065692762246) (lf 1008908577555300376) (lf 100065692762246) (lf 100065692762246)) (node (lf 16644513974) (lf 7010438362724686807048) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 8191210135125922136086) (lf 122610379350171) (lf 122610379350171)) (lf 3227913)) (node (node (lf 4228128799) (lf 8412634117704157593628) (lf 4228128799) (lf 4228128799)) (node (lf 15369609413) (lf 1044957168468213768) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179345) (lf 7305703374689027883040) (lf 123710025179345) (lf 123710025179345)) (lf 3391803))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7674737324360576057356) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040681643) (lf 8781623047872106397734) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473613) (lf 704523) (lf 3288473613) (lf 3288473613)) (node (lf 11879694508) (lf 1026943867054456918) (lf 11879694508) (lf 11879694508)) (node (lf 102762974726248130400632900) (lf 972891874627551252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 1071978769453793374) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 116554004594712) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 7674566185375712411656) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510321749) (lf 1044949472826228758) (lf 6510321749) (lf 6510321749)) (lf 3178773)) (node (node (lf 14966579351) (lf 8486511165991677591580) (lf 14966579351) (lf 14966579351)) (node (lf 13893165251) (lf 972854491231715340) (lf 13893165251) (lf 13893165251)) (node (lf 9445746396616225063072) (lf 7674728328156437577760) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3539285) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8412634126500250615852) (lf 2885984291) (lf 2885984291)) (node (lf 15638143185) (lf 7969687071156861091852) (lf 15638143185) (lf 15638143185)) (node (lf 128108474425509) (lf 828759099465662500) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 136353669906516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989319) (lf 999881586956746772) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 1044939578966261808) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 981901273039798279) (lf 1812111379) (lf 1812111379)) (node (lf 1507506) (lf 999895882152001584) (lf 1507506) (lf 1507506)) (node (lf 103367511432038389123694614) (lf 1044923084546768918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 893021) (lf 7674755370644922777670) (lf 893021) (lf 893021))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 855785093397463048) (lf 4765294659) (lf 4765294659)) (node (lf 6510338135) (lf 882806692369694746) (lf 6510338135) (lf 6510338135)) (lf 3440925))) (node (node (node (lf 1335435) (lf 3162463) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 8486529189186280128556) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 1044926382410612748) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726957799) (lf 1044949473765752868) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046286980775231620) (lf 10470088732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 8043735291414593568844) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223437) (lf 999887084514967572) (lf 6510223437) (lf 6510223437)) (node (lf 958563) (lf 909831590682116158) (lf 958563) (lf 958563))) (node (node (lf 10182981044251920580612) (lf 11543085080) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841239) (lf 792708304429285384) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 7969786155846221561878) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 8781623070961850581072) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 112160655638556) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 7969885227341442498568) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 1044925284241145888) (lf 1843297) (lf 1843297)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 8043735279319965663286) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140365) (lf 882806691430170636) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266164902) (lf 7969849215037097885734) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433739) (lf 12482723847) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 1035944469373567060) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 15570763796) (lf 5839151171) (lf 5839151171)) (node (lf 958565) (lf 1071965575314260038) (lf 958565) (lf 958565))) (node (node (lf 13745439023113) (lf 704536) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 1044917586049024008) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 7674728322658879438870) (lf 122610245001371) (lf 122610245001371)) (lf 3195149)) (node (node (lf 6375596059) (lf 8043735265026314502172) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 693631310173995020) (lf 15369543813) (lf 15369543813)) (node (lf 123710025113761) (lf 1044931881311010848) (lf 123710025113761) (lf 123710025113761)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 10994520702000933650442) (lf 8265060181606887161914) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323533) (lf 7969903243938975268876) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723052202) (lf 127555698245674) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5435957257) (lf 14630469643) (lf 5435957257) (lf 5435957257)) (node (lf 11879678096) (lf 1117019159478976598) (lf 11879678096) (lf 11879678096)) (node (lf 102762974726248130400518164) (lf 127557845057556) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136356019617974) (lf 1044942878440718398) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 85231410240267290920763402) (lf 1117009263874179096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 828752500516749320) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1044957169407737878) (lf 6241820701) (lf 6241820701)) (lf 3326229)) (node (node (lf 53328528777241) (lf 8412535047308448284716) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382981) (lf 6272568601973985820684) (lf 14027382981) (lf 14027382981)) (node (lf 6778806307) (lf 1044943975939096608) (lf 6778806307) (lf 6778806307)) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 8043735273822407524396) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874766020804) (lf 6272613637970259607564) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1062977070778040516) (lf 8191147092427720228900) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81000834017453136398098442) (lf 3506559) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 15435874390) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 855768595756695572) (lf 14027448519) (lf 14027448519)) (node (lf 909359) (lf 8191246178216592326704) (lf 909359) (lf 909359))) (node (node (lf 82814444134824463330082835) (lf 123151745466379) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 999907976779907142) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 828753600967917590) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105581) (lf 8191291226307494019142) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 8043555121041219354652) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 127555697967112) (lf 6644359235) (lf 6644359235)) (node (lf 6376087631) (lf 7453367395972985421850) (lf 6376087631) (lf 6376087631)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 112162400469046) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698520779) (lf 7305676342096147333132) (lf 14698520779) (lf 14698520779)) (node (lf 135805324288167) (lf 7969786164642314584102) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647185) (lf 11543830572) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 9150539935839179931724) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 101166210138132) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 127556101013566) (lf 811091) (lf 811091))) (node (node (lf 47830836371475) (lf 1008900880973791256) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 972852292208459784) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007636) (lf 855785094336987158) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 1044957173836922968) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 123155772080156) (lf 87971467575436) (lf 87971467575436)) (node (lf 11953940561512599404548) (lf 7674755336560062316552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332287299617) (lf 7674593220167616217120) (lf 53332287299617) (lf 53332287299617)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1026920777310191670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 7305766414088694906892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712016103) (lf 7674737338654227218470) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695879) (lf 13690830855) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 8412724220483030745172) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 972881979022753812) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 972891881070067792) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 15435874328) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834533905444192282) (lf 7453178234893030866952) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 999920078253801626) (lf 7969885235038023893014) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326221)) (node (node (lf 10805829787) (lf 9150539909450900865052) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 765688905285664780) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345441489) (lf 999900283084193824) (lf 141302345441489) (lf 141302345441489)) (lf 3227973))) (node (node (node (lf 79174032212100) (lf 3506553) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550774955) (lf 116561923440716) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 7969930265536739541004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893029) (lf 855785096081817648) (lf 893029) (lf 893029))) (node (node (lf 9731940489) (lf 15301640203) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 8486529214475047567450) (lf 3959840787) (lf 3959840787)) (node (lf 120960776315090) (lf 7010456384819777716246) (lf 120960776315090) (lf 120960776315090)) (node (lf 1693419988264583256) (lf 1044943977952362558) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102815008792731) (lf 126450683002904) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 828753600028393480) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 7010483408616565243930) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 10625756950164884652048) (lf 112161729380396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564335815) (lf 7453160222693544607756) (lf 14564335815) (lf 14564335815)) (node (lf 15369789603) (lf 1044949473497317408) (lf 15369789603) (lf 15369789603)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 1026915279752052780) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766020744) (lf 7674566187574735667212) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1062977070777794724) (lf 127555698196516) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 95118293049477) (lf 100059182202891) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 972862187813158932) (lf 14966972619) (lf 14966972619)) (node (lf 7449976913) (lf 7969930285327948841008) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013756563) (lf 10469212184) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 630578715964833800) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1044926383081701398) (lf 66526963769429) (lf 66526963769429)) (node (lf 7449862207) (lf 8781623065464292442182) (lf 7449862207) (lf 7449862207))) (node (node (lf 33537319477261) (lf 7527091322972686172188) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235326147) (lf 7674701293364533772296) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 7969903251635556663322) (lf 123710025195727) (lf 123710025195727)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 3691307043) (lf 123157516910646) (lf 3691307043) (lf 3691307043)) (node (lf 8043708269824413548682) (lf 1044928581433901068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941383) (lf 891813892429758502) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 1026915279751708679) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8412697194487219961932) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 127554489204756) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 936856486981271620) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 954863182198259736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 6051207670890045292552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625000986) (lf 1071957876451164182) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3547567)) (node (node (lf 120957017759884) (lf 7822338307344378200092) (lf 120957017759884) (lf 120957017759884)) (node (lf 15369543875) (lf 1044949471886704648) (lf 15369543875) (lf 15369543875)) (node (lf 12986944727638820388896) (lf 7674611234566125731872) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359031))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (node (lf 3288637449) (lf 112162668904506) (lf 3288637449) (lf 3288637449)) (node (lf 121510062301387) (lf 8191210129628363997196) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040960203) (lf 8191291208715307974694) (lf 16040960203) (lf 16040960203))) (node (node (lf 7600842271574581133446) (lf 14228185172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 401455) (lf 9150621005030519259220) (lf 401455) (lf 401455)) (node (lf 1744981) (lf 936856480001851412) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 999917876880851032) (lf 974935) (lf 974935))) (node (node (lf 48930482233353) (lf 1008918473160097816) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816351084699) (lf 6125039683181291503624) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321755) (lf 7674755344256643710998) (lf 6510321755) (lf 6510321755)) (lf 3260687)) (node (node (lf 10671579287) (lf 8265123215508996046876) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512300269574) (lf 882782497342128140) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397716005191888) (lf 7674701306558673305632) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211591))) (node (node (node (lf 352267) (lf 3375485) (lf 352267) (lf 352267)) (node (lf 12550758563) (lf 125358016593996) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 8781623033578455236620) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 999900284157935664) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715081) (lf 16643981319) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 999873891919446024) (lf 1466515) (lf 1466515)) (node (lf 48934106587207) (lf 6125039690877872898070) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775325369) (lf 8191327250706466537534) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073885339) (lf 1035947767908483096) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 1044926382142177288) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304989) (lf 1044923084815204378) (lf 15101304989) (lf 15101304989)) (lf 3522841)) (node (node (lf 88521290514576) (lf 123156845821996) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564253833) (lf 1044917586317459468) (lf 14564253833) (lf 14564253833)) (node (lf 1859779) (lf 1044957170078826528) (lf 1859779) (lf 1859779)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 286725) (lf 286725)) (node (lf 123156108116112) (lf 918828887755554860) (lf 123156108116112) (lf 123156108116112)) (node (lf 15638143173) (lf 7305604284502109274124) (lf 15638143173) (lf 15638143173)) (node (lf 13134604253569890156580) (lf 1044926384021225508) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 123159530176596) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 855766396733407252) (lf 5302214727) (lf 5302214727)) (node (lf 15906676941) (lf 7674701315354766327856) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1117004865827602443) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 936836691275677728) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 7674566193072293806102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315186360) (lf 7674737355146901635140) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043492070650799079562) (lf 1035953265466703896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 7969786148149640167432) (lf 105015575691422) (lf 105015575691422)) (node (lf 1826911) (lf 7010555466210603302938) (lf 1826911) (lf 1826911)) (lf 3293467))) (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 9150566939844758159404) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 7453232280287582666764) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777123) (lf 7969876235535350530084) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7526974222789667537028) (lf 5771558923) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 126459138850916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 891800691847462932) (lf 1712209) (lf 1712209)) (node (lf 1657385143260282928) (lf 1044957171152568368) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46730922074117) (lf 1008892084880637976) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107859607) (lf 1044912088490803208) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900403601495457816) (lf 7231916392896497319958) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 17249018081) (lf 8781650089261079969866) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280076) (lf 7527109337371195686940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 7674728314962298044424) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708908190) (lf 6125057710773940551712) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3424613) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360931) (lf 8043699250522946633782) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 7969786150348663422988) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394278) (lf 127555698212902) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 12214951990) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 981901273039814740) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 999895880608120852) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 972886383511928902) (lf 1728691) (lf 1728691))) (node (node (lf 100066162565254) (lf 1035930175722176536) (lf 100066162565254) (lf 100066162565254)) (node (lf 1531963) (lf 7674521149379438624776) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1044939577221431318) (lf 121510733373595) (lf 121510733373595)) (lf 3260681)) (node (node (lf 6375612447) (lf 8486421093999130017820) (lf 6375612447) (lf 6375612447)) (node (lf 13758931077) (lf 8781650052977196253192) (lf 13758931077) (lf 13758931077)) (node (lf 141302345490649) (lf 7674638256163890004000) (lf 141302345490649) (lf 141302345490649)) (lf 3506491))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 125356808634426) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849485) (lf 8191246158425383026700) (lf 121509793849485) (lf 121509793849485)) (node (lf 15235375275) (lf 1044957170481479718) (lf 15235375275) (lf 15235375275))) (node (node (lf 5435957261) (lf 1138774) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 1035951066443415638) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400632852) (lf 999913472794427412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 130857454469230) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437673631771) (lf 1008922871206674456) (lf 32437673631771) (lf 32437673631771)) (node (lf 855786745484361882) (lf 7969714090555602108424) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 8191327228716233981974) (lf 6510321741) (lf 6510321741)) (lf 3195157)) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 15503777987) (lf 999876089398591500) (lf 15503777987) (lf 15503777987)) (node (lf 1859683) (lf 7969876233336327274528) (lf 1859683) (lf 1859683)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3359063) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 8486421102795223040044) (lf 2886000675) (lf 2886000675)) (node (lf 14564335753) (lf 8191048000041778364428) (lf 14564335753) (lf 14564335753)) (node (lf 125909316706469) (lf 7010555471708161441828) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421184014633310388236) (lf 14630469718) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449731143) (lf 127553415331860) (lf 7449731143) (lf 7449731143)) (node (lf 909415) (lf 1044942877501194288) (lf 909415) (lf 909415))) (node (node (lf 3422724115) (lf 1008922871206674443) (lf 3422724115) (lf 3422724115)) (node (lf 12349489316) (lf 127555160940592) (lf 12349489316) (lf 12349489316)) (node (lf 1777753) (lf 6125057705276382412822) (lf 1777753) (lf 1777753)) (node (lf 892989) (lf 1044946177512521798) (lf 892989) (lf 892989))) (node (node (lf 18143888236565) (lf 7527046286976412385308) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 891813890416492552) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001951) (lf 127555698114586) (lf 53332690001951) (lf 53332690001951)) (lf 3490077))) (node (node (node (lf 1597579) (lf 3211615) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 9150611975841031946284) (lf 15369281699) (lf 15369281699)) (node (lf 13893214411) (lf 828755799320117260) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777095) (lf 828755801064947750) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 139275) (lf 10469212171) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 8265096220299510841420) (lf 1433647) (lf 1433647)) (node (lf 6510223377) (lf 127554086502420) (lf 6510223377) (lf 6510223377)) (node (lf 958515) (lf 936853188446388286) (lf 958515) (lf 958515))) (node (node (lf 10182981046451145187332) (lf 918828887084204056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 101164196724744) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 8191147084731138834454) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 1044957173300052048) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682651) (lf 116558702215196) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 8191246156226359771144) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 6494001599448057430048) (lf 53332690018385) (lf 53332690018385)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 8412670160794827784246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 909828289194442764) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870067985174806694) (lf 8191210143922015158310) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 12483354682) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1117009263874195540) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 882809985133166612) (lf 5839151123) (lf 5839151123)) (node (lf 958549) (lf 936859785516154954) (lf 958549) (lf 958549))) (node (node (lf 48929945346069) (lf 14630469656) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834534455804051498) (lf 8781325793804024987656) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 120410684874907) (lf 8191237156723686408214) (lf 120410684874907) (lf 120410684874907)) (lf 3244301)) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 720652908340871180) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490593) (lf 855785095008075808) (lf 141302345490593) (lf 141302345490593)) (lf 3547567))) (node (node (node (lf 1677795333) (lf 3424633) (lf 1677795333) (lf 1677795333)) (node (lf 11745468587) (lf 1008908577555529786) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 8191264172823892541452) (lf 130305886822541) (lf 130305886822541)) (node (lf 129757540335786) (lf 1044943976610185258) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8412724223781565628506) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1071975465952673812) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 7674737351848366751806) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 119852807929880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 7305649318299359805448) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 8781650060673777647638) (lf 6241755165) (lf 6241755165)) (lf 3162391)) (node (node (lf 53328528777233) (lf 102266124582956) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564253893) (lf 6493929530858903093260) (lf 14564253893) (lf 14564253893)) (node (lf 15504023779) (lf 7674755349754201849888) (lf 15504023779) (lf 15504023779)) (lf 3375437)))) (node (node (node (node (lf 548899) (lf 3178841) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 8412670155297269645356) (lf 12013838499) (lf 12013838499)) (node (lf 972891882010476680) (lf 6493974566855176880140) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1062977070778040484) (lf 1044931881579446308) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 16643981398) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 891797393312530452) (lf 14966989007) (lf 14966989007)) (node (lf 16040911055) (lf 1044943977012838448) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 1117012563684425818) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 936859781019861066) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 7674593214670058078230) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105565) (lf 1044949476047454278) (lf 2105565) (lf 2105565))) (node (node (lf 18143888187405) (lf 8264916049926136627228) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 1071957875511640072) (lf 13356277955) (lf 13356277955)) (node (lf 6376054863) (lf 7674737332057157451802) (lf 6376054863) (lf 6376054863)) (lf 3244321))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 116560447045686) (lf 15369281669) (lf 15369281669)) (node (lf 13893198019) (lf 7453250294686092181516) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 1044931881713664038) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 11543085067) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 1008918473160179788) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 855775192826560532) (lf 15101206735) (lf 15101206735)) (node (lf 811059) (lf 1071961177267748926) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 1026915279751708696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 999873890375335944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 891813891356016662) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 8781650096957661364312) (lf 3449251) (lf 3449251))) (node (node (lf 120957017759898) (lf 125354795368476) (lf 120957017759898) (lf 120957017759898)) (node (lf 11953940565911115702276) (lf 1044946173351772168) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 12986944728738600517712) (lf 7969741125347505913888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440941))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 3288653861) (lf 8412697182392592056374) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939107644646129676) (lf 7453340366678639755276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712016101) (lf 8191246172719034187814) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433759) (lf 13691314252) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 9150593983432754987092) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 127556100014100) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 999913478834339920) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 16643981336) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 8191047997842755108872) (lf 105015911276715) (lf 105015911276715)) (node (lf 990912328639266970) (lf 8191246163922941165590) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162383)) (node (node (lf 10805829783) (lf 981870486714236956) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 792710503452540940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709622460577) (lf 127555698163744) (lf 123709622460577) (lf 123709622460577)) (lf 3260741))) (node (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 102816082649251) (lf 13690912844) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132620) (lf 8191291194421656813580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893005) (lf 891813893100847152) (lf 893005) (lf 893005))) (node (node (lf 10805715085) (lf 15301959780) (lf 10805715085) (lf 10805715085)) (node (lf 1499315) (lf 9150612001129799385178) (lf 1499315) (lf 1499315)) (node (lf 118761551708356) (lf 7674539171474529533974) (lf 118761551708356) (lf 118761551708356)) (node (lf 206716307144792) (lf 7969930293024530235454) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 120407194837147) (lf 136347495612440) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 7305658325498614562824) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 7305631313796454940698) (lf 14832853149) (lf 14832853149)) (lf 3293463)) (node (node (lf 10625756950164884619280) (lf 116559775957036) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15638077639) (lf 7674521151578461880332) (lf 15638077639) (lf 15638077639)) (node (lf 1892579) (lf 8191327234213792120864) (lf 1892579) (lf 1892579)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1116987273641639980) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766004360) (lf 7969714092754625363980) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1892455) (lf 1071957877390688292) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 1105944) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 136354072559706) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 747685501624123412) (lf 16040714443) (lf 16040714443)) (node (lf 7449976881) (lf 8191291214212866113584) (lf 7449976881) (lf 7449976881))) (node (node (lf 14161240211) (lf 918820090991050776) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 7231754255613330292744) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 8781397859094644441110) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640652382) (lf 1044957172628963398) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 51129505521677) (lf 7822239228152575868956) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624729795) (lf 7969849198544423469064) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195679) (lf 8191291202118238208026) (lf 123710025195679) (lf 123710025195679)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 6912532515) (lf 125356540198966) (lf 6912532515) (lf 6912532515)) (node (lf 1679437) (lf 8781415867995595816972) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 909828290939273254) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 1026915282369413164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150566957436944203852) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 101166881308692) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 999906881764573252) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 1008906378532012056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 6124994647185017716744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955624935450) (lf 7305766419586253045782) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3383707)) (node (node (lf 1302559) (lf 918820091662532636) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 8191327221019652587528) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212121) (lf 828759099197227040) (lf 123710025212121) (lf 123710025212121)) (lf 3424567))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 162730942447652) (lf 116560715481146) (lf 162730942447652) (lf 162730942447652)) (node (lf 130306155323595) (lf 1044939576550342668) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960171) (lf 1044949473899970598) (lf 16040960171) (lf 16040960171))) (node (node (lf 1187857) (lf 14227767307) (lf 1187857) (lf 1187857)) (node (lf 401453) (lf 1026940568519524438) (lf 401453) (lf 401453)) (node (lf 46734814781461) (lf 999907975236206612) (lf 46734814781461) (lf 46734814781461)) (node (lf 974903) (lf 127557845844056) (lf 974903) (lf 974903))) (node (node (lf 10330573015638421454868) (lf 1026932871938015256) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 104466155454634) (lf 6493974564656153624584) (lf 104466155454634) (lf 104466155454634)) (node (lf 6241869909) (lf 1044946174291296278) (lf 6241869909) (lf 6241869909)) (lf 3293455)) (node (node (lf 12819095707) (lf 8412697168098940895260) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 891789696731086860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8302034753247350751392) (lf 7969849211738563002400) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227975))) (node (node (node (lf 614411) (lf 3391869) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 126457528238156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 8781650055176219508748) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 127555698294832) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 792710508083281932) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 6493974572352735019030) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956185273) (lf 1044953873557159998) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120407194820755) (lf 1117012562409111576) (lf 120407194820755) (lf 120407194820755)) (node (lf 860289795624386718) (lf 828759097586614280) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 828753601236353050) (lf 14832804045) (lf 14832804045)) (lf 3162395)) (node (node (lf 1008894837821505680) (lf 125355869110316) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15637995657) (lf 8781325796003048243212) (lf 15637995657) (lf 15637995657)) (node (lf 1859747) (lf 1071984265401319456) (lf 1859747) (lf 1859747)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p36419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430e0278f96a183041c24a80dca17f041c85ec49701b901d6013802100e9407e80f8092a17342e40a050bb80ce050c85cc01f1fbd42de081908585960baa3b9c1290ed721543b5475b80ba02fc02e875b10d21dcc8428136a16b01f481550b3819242c606d82eaa15f1f6c3a050ad80ba01fc39a908ea1571e043ee50a9a0ba07da853c393085542963658382a147041c84f50a18fba1fa643d87e8a13f021416280dca13b03241025009817e402409c509b80d20b1c06e5095839601ec84a50998192036c1735097911e1c7a84ac111062e40aa849c0c905d5424601d8092a11f11fc02e839307bd423602e83dea1170b5c1c247618ec202fa844c05d02a204e2843c0c501ae0b8a842c3150499420e3a287fca0bf054482f47578eae02fa840c5ad0b41217606b80d110b91e8605f87a103ed41fe06280d705d541f61b988d0a0f70a041715079a0161e0a7fec019017e3ff439647b1906a1ec283bc06703ca050a3eac8690fa91f963e687e4a0eb03e4175501fa03e02fa3acc759017d3ffe1a680bf1ffe05b27b6c0bf09623db43ab5073807a0174074818f00e641c63b38128a00b084c802506f80ba0384047807320db1d143a74269869a09a2835c55d0996162429e504f80d2413a7fdc1df1ff541a603e8268a0cf412c12f90658f5221ca831c10320b1412e365904aa0c3223c3e2c8810f89417e02e80e9038607c409b905da0161e5a82dc8010f9a1d523a9c7b1106a1d4a82cc2c705d5409604080f9053a409282bc22706214156163824ca0a71bcc828c71310da220443f47a990be1ea237ac6cb098e14842af86f48e771cec405504f858e2172826cf9d0b71412e36986f2a093223c411c881104521be438886e8ebf1d7c05f5047902a210444a480591022012822c6dd0b1a1c8a821c1df07114106178837306a140fe11c83108ecf1d9c43d8742a07b126406e503b894a169a81cc1df0709407607a901c9fd3019c0f18fe8a06f03f40fe47ad84d602fc7fe87ac8f5721e43d55035841e1884122479f90d21e7a819c1e30646051a818c7970e8b21a43a2414780ce051a817c0f500e940b60a881f0a057017c05f9009027d1f0e44687c2a05304142eb82048e9b21ec3a64f5f8e46222e3898f5f1115409e7a688429fd7181435d8feb1085409602980a4a04721ec3d650218382064405f8091203f1d5c43c874aa03b020402680a48e6b1f9405f87350ec1406e3ad80bea0330e3480bc0bf07be1d6c3efc8690fbd1e8e3d188350fc540561c9850507c5404e0889006a023021c807c49301b9403680480bea00f401c05f500b90d21dca804c77310d21d6a803c75d1f1e04da3b7c8790edd3f9605f8fe50e8140161698069064209323c2c8550f09400e0e481368f0321ec3c04fe1818a3f82800c49d0b551f6e43c87da9fff1e047fec87b0eb13fee16483849ff31e4c0f94ff781de07c47fac0bf0f433f943c94189810606223bac77510aa1e827f9c76f10f21d027f8c1f102523fbe3ca8fed90f61d9a7f5c88d10c51cce39987a29fd30c8c0a04fe78f4602fc399875e8317020c08b818a9fcb21e43ab4fe380d20b4c42ec21304991ce639c885c9fc3031c1c24fdf81fa01d27eec08303153d4625085aa87071b4c7a843818706035c1c047c1878615fc279473d8e7a1f0210fc21d043e1b227edc5311fb3195438246f589ce202c37a873b8e7621d27ebc56903da16e27eac09908f51cfe435873f11163f4e36987229fa30bdc1864fcf83ce3f141c24fbf8e2616ec7df887e9f9b1ba41a187089f973e0401b4fc9842a014c11c4fc78dbe1c8a3dec88d0f793f1606d85a89f8716dc7e0c8051f7f220441d4fbd8aea1c6a7ddc1330635201e43888069f73047436447c7905221043e34fb79006208644688209f6b040c17147378e6e1efc18d48658a7a1aec412887110c93ece401880f911a203a7d8c583013207ec0dc4faf8dca14647d6c1330a113eae167827e9f5315fc34383cf08e13e9e29787270e093e963418575086a11c27d1c71f0d46222c44688569f431bc47cfc5b71f3b21bc438883c9f37185438c84f29f33085c10a83649f2f019407f80748ba70e7c2e94f95818a03242d34f93819203640ff40018012001400084810a060f7409c8f918fc23e3e42a87749f1b18a431986c89f170be41854f89819e035401b4f878cea3e16366860b1f071c4c423887111053e0610b82190d913dfe03587050dce0faa7bec0fd03ae07f27bdc4a501b933ae2bd847699bf33ac646850319bd3de60ed85a29eef03f40eb81fe9eeb03f47b9c06500e920b643c882c840f15ec23d4201840e03141004f718d161c6a7b7c10305d53db643c87f88bb70b2c34d45d3810e126c21e45cb8bb6174c38d45c18b96170438d4f6983b607f22d2c08707323da22d0c5a501b216827b5c1db0b9a125c2d34f6988b6124c21e4f67846e08bc01b4f658d163d8e2c1871a9ec31c4c4108f5f911a21f27aec21b04fd3d6e36586f30c0a3d664368845910221127abc28d0f731c4c3dc885f11093d56345857b0e353d4e25b84bf01b93d4637987211e9f21ac7a6c88d11153d2e36586d70a361bd27a4c11f030d3d1e36186bf0c96191416a824c9e8b1b2c36c86f49e87134c26a80369e83086c16682549e7f15742c48f3d899614ea229c6770ace114a378c6cb0de1) (ReplayFast.packedGroup 6 0x115633b84548be717d42f98036a383129c2db51bf89a215428d5c55f235546f60fd81f901b946ee13a866aa0a3414437851b984ea0d7a8dbc275236b0be41af51b380fe01e42568454a36341ac41291af90de1bc28d6c2f106e60d528d5c4c70a81410e167835b208546a603f848b0ead469e04080f701b946962ba8556a23f07c488f808ea347015405351a181da03840758c448bc712840ea85e30a9607ec2d1519f80be141443d8f91027d4676021805f01c6466c434876f0e95466e0cb808ea3330ad41bc51978bee19a28cac2b50ebe1f2c1bc51938afa06f28c8c04107be463e8578072a31b0134053518b83ba045c0c251898d1611e22f1c54b1e91177e2f187170bbd461e047911f03e5461608e82f90309460e0e78317026d460630883d7080e15cc27a517f84720bec186517d81ce011c2258092a2331a0488c517b830a062408f8550a2f30764102517783ce16a28bac10705cd439e2ff90e6a2e7125c2d451718a6e16aa8b7c0d722c545b604081baa2d7160438d43a387460e843644fff80fa0aec7ff51698592458a8b3c5cb05d60bb406d80a3098111b6150846ca2cb0bdc1855163820e0baa8b0c4a107d5457e2418756a2bb019c0f180dca2b7173410251598076112c0399157a0da02428aac1e50291454e341866ea2a33fa48a7c01f1ee5453600e8f72a29717c430a51498aba1d8a8a3c2cb05cd433e03390cea28b035c0fe514385923dba8a0c2bd203544fe08181fd227b035c7b7513b8afe1c6a89cc34d05761dfc3d59137002609b289bc34d039605b289ac385070e44ce17f8364a263089c155512f85920baa896c2c903ce42fa895c1e71ef544a634d91278bee19ba892c5b50961448e1c683dca2431a14155511f8e9a1e5288ec56b0e25446e25290fe9ef70b5c7bd51198be219ba88bc5f70c95445684184b0a22740c40f951118efe05ba887c74500e544362258090a21716d40f9510986121b2200cc1391f1e0062883c2a30e3544167c08238a0bb16c428081f320ba04e2881c505027d3fe63ab8ff8a203138c09550ff85ae1a6a83cc13920f205ba87ec79303e90e5e1cb83eaa1f70be41b250f98c3e0faa87bc34702d943d60278f72a1e70e341ef50f18b960812236c46d0151435634282a6a18307640fe50ad8cea206a853c0a90b0606da84ac6830e3542460f18146a11b0d1c1bf5089811e41ce3a7876902511aee39e86ba873b03ec23580a887370e741cd86c8a0df014c151846f015140d60e68756a0430b5c1c3501f90fe20fc2db50158fee21fa19fc15120050cde19b86c1067d1e8e3d183de8eb701a43ad488d80f2407a444c0e32041221e24390ac84d301f4134488581da12c2441c07f214d220615f909490fb018c81a487b8912405243cc10d20e521c603c906e90d3070c86a485f80d6430242ac1c32111214e240908c90a301e4848407380ba01ca303c6cd0c0d1826366860882db01ec0b6409380f2024a135c07d04d505be03d816e82e301ec0b843df80c60f7a047c079011d109e03f842687bb018c1ee43e380c60f8a1f0c06307c109160308244827f017c09f413980be04e209dc05f027504f602f813c826f017c09b442580fe1092214c07f0851024603c8090812b01e404a4453895a114a274c6cf09d113b636784ec89d71b3c27544e78d9e139a136c07d04d910ae03f842a8de71b2c37946f78d961bda272c6cf09c9182e366860a8c071b3430146058d9a181208ac8710229211e4388850902721c440947bf90e21efa3d3c8710f4d1dee438877a908321c4423481b910221f23f8c8810fe11ed644087b48f1722043c5472f90d21cba3f3c86910351da643487688eaf21e43ab472b90f21caa3e7c8790fcd1f263e787c88f771f3c3dd47918f9e1e423bec7cf0ef920fe420883e90532104414481590822052405c84110151fde42087f68f1f21043c7484d90be214a3fac85f0fe9212642f88488e6322343984837911a21323e6c7cd106d207e3e6881e90031f3440047d98f9a1f62419c8551065207642a881c8f3321543cc472d90f61cb23e9c87b0fa51c4e444871290ff221c389487d90fe1c4a433c87d0e25218e44287128ec7220c38946bb90ce1aea398c8630d7504563b1811480331cc400c472f8e5e0062396c72d00311cae3958018a1df0d340e582bb06f1400e088805f200543a60e090e8a0ab01a482a503783b240da7edc6e71fb53eae0428faa887b021c21e40ad810202b2054c08101510936034824c84ab01a412a425180d20942127c069049d094e034825284ff021413f4f5d810a3d720a4c0670291029e04080a6814b020405240ab810202aa0a1c06702853d260418f48830f020c0c34185810606127a0c0691e8143b63cb81f09fbf019c7ef50eb82ba07ca0a2c067028943a603d810d031e05b2873c5fd006d4396394871a8283019c0eb8140a1c71a2c15350b980ce075c85c4fdf809a3f7a870c68b08e1437e2eb82008ba317442ec871aa1bb076c2e481fea1b7172410043eb80d60faa41ac68505511f2e41a87caa1b3288450cc58d14311fb63e687eca1af1d2c3bfc8790efd4356085814b026d434e04181e1217d43461fe8644a19f075c06e50cd842608e2865c0c5019216aa3aec59314c102fe3ae80bea19301347ba502f809a019481750c7809e3dd2862c4a50b55)) (q (ReplayFast.packedGroup 6 0x96c8b18e94975f01ac0338065177e2d2c2818bae9947035406880650b522e4a5a1c14b16853216651815102ae3212651cca3029a3402994c2450eea04fa993cb4702962cca992c0d501a216a2991c06700ca2d2c5b48b3782962cda79dc0d101aa16a499180671ada034406a85a9113e4c8c0328bc501a2030c0a882051bf93c7e7338f1f0c423cea991c703081a3b5a764cec90c423b92990c57702fa06da987d30f1f5d4c7e0a88157191122ae12188aaa63b034c06182eaa6370a5417153198aee1c6a98bc06900ca2dd4718825d1c01383612d82591c1947fe344823323fe0c2a98ac06900ce0bdc19e53138bde192a988c25b1ced4c3e4078838a61b3dcc010824ca6171d1c3f083dd001201ca984c6650cce19128ccc1c523314c1e36186c704494c1617f8360a5df07740a150d781ce07340ca8539221a435c97753038aee06f2014c023005200bc01a8f4309ed4c0623f8441084a0ecc3f5c7d50fd54bfe2fb8670a5fb18dc93e52fb9b9a096c6dd509d81b2427297cc69725ef17dc32252f588ca4bce1cc843ca5e31e4c0f852ef821a06540b752ed856e039480d47538a963f72134c21f0499001e1a68285000e05b400280130ea5001e3c387850f621d441348007011d4bae29c81708ea70ac43a952e98392044409f52e780be07443af52e5874e1b22971c54d0ba54b8615c8244a0f30724088818f029641e296fc069049e00b406e48658ac60bc40b58864a5bb0764922521b8aca486a96dc43508f14b062f792c0a5b31c5c38a842f08ed4b5e17e8310a02b15742c5853a88a7159c80a8452a5ab1a2c05182a8a5a70ef41e68036a5a301540565127810e021489352cf85b21a92966c68d0d4a1814965c84110b54b266918e31062e39d2629ce6d18a60a1473f52c790064b164078508a58715b40929298a583194c30a52bf8452182a894c087010a19b406780cd010e02148944bf3a57e2fdc2208bf2a57f110c2238d4ca57b0e4c7fe52bb805a093295cc4ad203d4ade363830ca48f491c2dc52b589721792954c08701021a0c95452b390161392958c56b20a14abe2c18476920b19fc48252ad8d1a1c82955c56320a54aa625c8476917f021c042867b223222fa953c6d320a5325604080850d123252952c52d09e54a8e04080830b0206ea950c51320a14536060914c87071b2c1b9838283ff15c40ff4e0f850e0a0c6204c2198420a1470750538d96414a94fc763253b21bc37b4905810e021433e8904a537131c2735297810e020c2b992969f771b947dd5299898a14542734fb38ada1b940998515024a14247d984e6a52f13442ab52958e3206e2949c6270d914a4643187390d45231e1b988c6a51f0aa4944c0cd01820baa64ac23305553066894866c9117222c3904905a232241243bc6c506211cf643b873c86371b6418d4877a51232940ca8c188e6f1cdc448473d992a35d218dc31b0de21cf443b528d8b1614f2836c03b00e641b44284c0b832e063c605528b8e72218a8e5d1cb0ec547f68fe84e4992b32540cb8c04a513063c0c88bda983f065460f5287859a086c12752859fe604da941c2c724f94a0602a80a88447088411186c8a4ff208c41d85b8a4fb084c127527b8b52031426050a1a14210aa93cc5c90b5149de08384c08e570184105872aa4eb18841f0527382224022785c07f09121d5a6f4c32d0291379e6f385af0b6a37a26f3cf0b0b66379a938c0f9052e02a2937c1df06b60612936c6db0e4149ae081926983b20372933c10324cb076c06e5263858a0a54930c21504fd497e33a92269eb3182c7ac86f2a4bb110c2208bdca4b71a9492cc73910e5463e8c783dca4af2f940aa8bcaa4ab412429e52538ce21a0c21e525184b62f4a927c10501ee2f8a926c443012141a629c84248ea70a14047875320d1492e0e4811102d949261648386a48f20fc43f510180924402922c085059e0372921c5d324831a0c335523f89c614923b3c4e30ece01ca91ec10b02222f323b3c767025548ee08e8fdca013017c804523980ae00da91bc5f9246b1bac364523385620834141826aa463077408b8148a01b070c806813c9e9f0d6c7d542a185420bb607c80a885cb0bb406382e485470a8c1884f4586e63d147a78722a45f160c05181bca45b12942ed522b8d1e1a92914cf4d0e3d489e2f48604a44b131428884e6a4471894910c8371085486e262921a9fd717a47f5521f8b1a41142dc921d907e225290dc511208a139c4038890a433055c5cf52178af213ca90ac3c309f5484e2be91fa88af19ec22b521189e61b0c30a520f89a21f02906c2751805482e1678386a413134427952078d0a1c6a902c8630e721aa2901c0fb0151480638286bd0c2d47fe362861aa3fb202c43f51fb8e4e1c6a8fcc58b0aba16e28fbc57309a213d28fac86d209547ce40288450c061ad42724457875e115a2a1c5930a8547c6340871aa3df134427c51ed84660c428f5c2f90621479e2ba86d30be210d42a891e70cd147a61e484faa3cf1a342c3871ea3cb21b437b51e38756478625c8fa4a3bf21bc82551dd85f2476e13a8364a3b317c433451d786de0d828eac575086a15428e8c57723a1474e41d85b6a3a305f42a951cf9f3a1bc27cdc3c91f3514fe2c5853ea39b21d437851cb900e139a8e4c2cf0709471e3e987faa38b21b437851c3895a) (q (ReplayFast.packedGroup 6 0x3e767ce86f6a79b12e429985dca797195432353c9878a186a9e3c05708f54f161e3847a87a70f4c11a861aa7871a3c93653c183aa03729dfc3d308f54ef640d91f4a01b017c80653bb8cea1c4a9b9c2c505d54dc60f68952a6571b6c121937092cb145c4b24f0983aa080a6f3c50f1e1216bc2da8de709c632b2784d32b1e1216c46f2532b89c6339c2d88ca8a0a3145c8284007856a001a7a2c6df1e89460602b9180a30f038c8c351e78d06479a82ec1c720b93ffe0e58ffe825b01240964735891a1cd2985c6db26554c06076930a9c1f0e3c9804c219c1e3082976c07925d943ae07490eaa4f7125c93d519f83a2467a443c0ed110d3dee0408f7a83ff07540ff53338d0a4dca022c04526654cde0309336a7730b1c98652eb839a4baa96dc57525b549d62479274a21b039c886526b859249aa7d9c4c51f6549e60ed9278a337010c8cd45438996150a29fc55d0a7d46ce33b91b2a2b3039c8ac53b7891610aa9dac487110521f615e887c90f7018c43d487982ae21e2438c03b10e14a962bc92a4a75f15dc9d75399843a4e629bec05726f94dde23f937692270784489535183c24d4299ac0432669242e2c1890aa55315ec95453b383ae050a977c11725dd4ec60f39020a44b1594912446d81f611b28a8c0ff22a121a602f886890a3038442851d98d0247623a9c1e10ea54dbe315936e917f19fc45f4f5d859a3d729d7c17d0aa94eb60be93ab8aa61b1c1b253a9894a4e9e16880dca74b12b42db4f4b8e763d2a9d1c2130499485e29684d1242d4e86114867d244d4e7e1638252a73b0984913939b908a1e92096c4e302594e6618e8250a72f084c12853958cea180a9c9c5f10d02185a929d2530cd54e4635492590ded3fce7f98072a71f0be41b0538d81f602aa9c5c4a503ce169a970c20f25c14e2652f836b135d35ee1b589b0983f157c2b6856b138130366068c1f1af54e1e2bc84f4a70b1bac2f78644a70703fc17553818cea182c9bfd2cb0d491d4e08f87529ef7019407a8f7aa31b03d48c6537d852a18449bdc21504714de62fd8036a4531b4c9145377871e1104212533b86ca0e227f4c11f0a9e3f72701ce0304b64cea489c49d12250e9e08b8fe8866b1a0c2fe84330cd107fe0d781ff030d087e0438067066a0cbc10f86c9074e00da9bac1e3070d4dce13a82a6a6e31a3c39088910f7e211c18c86b70c49488e2f4925f0d1e488a9b7c6bd0d86087c9b6c2c7049d4dae02a80a4a38f112c02380e709020e348e391230fba1f7c3e987fd0766147c25851c78896011c07385150a320ecc8e384b095af145428c851b15ad1cd603d806309fe073439a9122a6d319ec30153678cf63d6a9b2c25b1a554d8e2c181bca6c315fc27c535f835a029a9aec4c309c94d6e2af84c709c94d6633a86a2a6af19d43054b7396fa2e2c12b8b72a6ab17149a9c5370b454d462a68186a69f070c0779008a23f065c071911ea69b136c3644c0d832e063c606534b8d0e3d8a9a4c6bf0d8e0d029a3c5c904094d1618a8386a68707449a0c50502714cfe0859182a67b15d423b51cd8dae141c40a91cca67709647085335832e4cd299cc29901494cde03e820f0e594cd60718090a1af012486b53338516024a998c25b1b8d4cbe5e9932d84b62f5a995c68f0c454c9636b86f0a60b096c73d473f8e7e412a5c1c25717054b1e0a981c303ed2ed65da844716454afe0be9304a537157c94d52298de248a443552738fc21f7c7c7901b001a04e28c8c5ef0c2d222603d88889aef46a43a04c1b8fd21e72326c5e90c05192632686bd0c91301e6038d77032a306a603c197031e301a79dc68d1e2b1b4c38f491b886a19a2489c54d0b4d242e34580a308f5232e2c084f891930724939489b8ae61c6a274c89f1946226c27487030caa230c034806711c623e409982431a2913a644d85311e2a227c48581331e7605340a8889b0a1e246c253806b00ca10641d588cb09d2328c46444e9898a13a4402883b1225232e65188ca922715942dc490b9e76227c78a814d02a2226c287891b094e01ac03289130a62106448583ab0aca16e47e084ec9e2b3cec06880c3113e081444d850f1236129c03580651e2a46440ab8531083223741d588e30dca131496384e8a323035406880670b52342a79dcf3b00ce019406880d50b522d2a79dc89f1e2a04cc4714f159946230a5b4c67d257d22a633a924691374c9465180d1018608145b488a900d2019c6b38e611bee054479a865511352da64548065264a2efa455c4c509c922a678a88ab04b6246c65184a700d601944548b6902aa3cec44d4ca38dd20d0c98a4b6981a2030c10280d300ce0bac67f48a98b6a057445448ab9e2a246c25380d1018601ac033806519460d0c1028b69167616d44558f3b8caa10725b4c91b01a2030c03282051e7622a42da932516d13cee06880c3040a01940a7815316553c5606880c300d2019c0328205113e3c5459f815316b93c56034806702aa057467e4d0f8a06343a719c38d2321380e701825d1c65395e12b8259170d246e992891a975f2d040a78b2c92373cec48d8f2911c62ebc0348e6101a6096c8b18ea292373cec47180671cae246c6b14d1b8fa60eca48dcbaf00ce01a468d80d304b6458c69748ab9196090c48d489b9156226a72bc06b11c6140c78a8f3b175e01a40358e5701a6) (ReplayFast.packedGroup 6 0x93a78ccf190c423982a86ca6b06e6290aa85ceaf0b6a373aa84d2d706220bec01b54e584ba095c5ba4a13a9ca284aa83cb951cfe541612d8e46aa0716047a184f4aa03161c8ef54ff86260c4417b8344a9fb08cc15654fb81464aba4bccd43029a2e7a4b7c96f12f2164c4b854f99c6238345bf54f783661c6aa7aca5f06e628da3aec75d14c553ce1818338a9e3076c2d451898b064622a77c20503694eae3428233275553b626c8552a7570aac153809721094ac63658513256144d633b905287a717c434282750cd60f4c0be857727560d8c16b81e722690f4ea7685f10d0a09d433780870cd6028c2c183d325aa10cc15582cb045a0bac0618103006e05e40dc54ed8be21a1413a866b0cde127c21e83990466186a8efd1df1e2953ae3d587929427284c54654e5a9ca144ca728521129953a602980a8a9cf128420e54e59506146c4a54a13952e14544ab49319262144c29089329263284c28d893088bf117c38d53f1883a4fc47b954e382fa155aa70c6bf09e5537e36d8aeca9bb031c06283869cc7398c752825b17813eb62c98fac948f157c2b58a46a9b7131c2628a8e9f5b132c7d654d99d122e7c12d8e4ca90f521c43354d78dba411c38f54d5868a0c2aa69c7e90ff5534637394d09f6f3edc29e54d18e4e14cc7ec52558dba164c26592550e3d4ad639385332569533e4478720a99b131c2658acea99712f425a80dca993160427a54c79302146c57254c58a2e148c4b950518d9641429bcc5f926f150c6a188036a987089c7ad54c182fa0d82a5fc5932821411e8238508a82321b443588231e9a504429e54aba95641aa94ed045253a2242962d2c510d546c628b91b0a97b015c88254bb884214eaa5cd05b096152de3e7874a9f17089c7c554b58a42144c4b854b3868a0c327c5c3451f1550d626594350a7952c626585930a7920ce05f88330b3552be36e84cb0b26495439154ad9082497a8fec51123f952ae0b281b6a953053469646098756182250cc58b143125be2c5858d12dd51162c59444a7374e6c13154a7a5961aa2a52c2430c4950d6a1a8508a94712742d153dd89664f72a50c03509b5527e11489faa93b0e8c1f5426985aa09a28d8c6d72361526e08d8144a61f4c3c2db5499820a0814a4bc0d909815256a1a8f3ea8cf19e43479466a927052c2dc549185be1a92a47c58d15c54e4616f9390a35f162c2b286d30a3a46bc4128891251a3f4c0b2836f271d52364379412a9173fb43ee548986863f42a43c8210a79521611b83109f873f0c9ad5483904a201c9ad54818b1a4f4aa3fd46d28fb01540dd547b899616247d75479a5a61852905c36524160d82a3bc3cd0c3151d616f89fca8e7084c32550979036425aa38c4a70b0e16daa37c5ef0c314a8636b92a0a8db06dc0dd80f7015151ae2f79234a51b131c94653bf8b061a1c04f93bea8d31b7c390546785be50fa146c2df051951962b2855f1531518e24e85a8a3fb13148fe54619e5637e42d98f34a60b514c1af51d38aba474a5c8ce43260a2e42a2fc143066d474e835858923a55176a25836128b707640db4a1f86c20d8c0429452927324e428c8a1ea8b3020c0428362a8af515c77c85b51bc1515e2d885af1bb951566ef8ef70b663bf2a29c305060e00da8b6c08322d95146378944f8db21b5c51c544d840a06e2a25c1b7037603dc102544982563fbc0f952b98ace4ae2a23c58923a63cfa809c05f202551162c68a8ea8871afc2778704a883164c78a543fa4b6412aa1ec68f0d454f5e34393d6a877163428b9228a87305942a053e589964f92a1bc58d1fad50d6409882495bf162c56f54338ace157455e54318dd617ec364542f8b26162c57449e7a85e2bcc2b189e6a85f15742b489e0a85b15fc04f83d108f550aea158a7b0ac22a62a15c55d0ace29e2560cac10ac22bbaa14c9b30aba26d2a13c59315c95096362835ea8470eac27c529f8d964a7aa10c2710555507e17f837b06bd5076a0e89c90ace279aa0ec56f0ad22b0aa0cd4190ace15a44e2541ba83629ec2b789b4a837159c2b489aca8332b042b789e2a82f15cc268941580ae13e2a09c58b104a224429f94119fa6475e0b291d69f3f3e7c37b52b38cfa206a425d2b310953f562c18fd4836306c415553e9a7d21bc2a07c55f0ad62af2a06c67b075e47f2a05c4c723f950261d791f2a77303fc9dc480b9016212aa03c58d0e3d50162b58862a80720dc43554018bd21b547ad535d87564d729ffc54f0d9147f636791fca7fb04cc406877d02bd02b602980aca75b15dc9d652e5874a4b92557d3fd155e26f42b389ce955f15a42b78aaea7fb15ac2b2856d13854fee02980a6a7f327542b78ab4a7ef29d42b789ae9017202c2764afb89b2060c2a94aeb95f6144457553f585fe48da9f9c58d248d4fc620a805108394fbe17f837d06bd4fb61af81df030d4fae7c18604a7d321b44118f3ea7cf3cfc4bd53e58b2614ea9f1c6dd0b263d7a9b8d371136d4f8606c8386a39f473c2dc4adf8b1a2b7a828c6d720a14f7e1679038a3a7208c8e953dd897603729edc17503713d867b091aaa7b34f4c8efd1df11214f5e1e292c0a7ab077408b81869cf319442f78e78a7a71b6c347871e9cfb497c35282570c4939e637386449b7f39e46df85b31cf94f46263901495cf164c57346f5824a1bd29e7c0d70409)))) (q (q (ReplayFast.packedGroup 6 0x1f42b0cc41b083a5864235c46b23455876076918eac3714844b9561981f603d420e558b8092562ab0bc6eb0681585634296138bee19aaa52c27504fa08e2371c6e3294947ce8f991c4ac230bec185560f8d1208cc8c8555b8d12185aa9cc4a52ab5529ea53860aa75f10d49d74e37894a12748cb4e0783c254e25b9cb731c0e096c12c8e169c0f381c12e8e36ac1b07240e68d6cac174f0c50056098b6607d2b03c0ed01d2371ab02c05d01d60ac405f56038b163c52b00c6d70b123e82823c6dd208e1c8aaffc4c50dba41142c68511208d512608581c328911fae1c784270fd60ed2aa8c04d2aa157f632c8ea6abf70dcc178834ea7ff4ffc1b24c018db21bca30ec6870c392bb634786db1f452b760cb818f1801262e576898b0a2a2b72afcca6906e62902980c503260157de0e280f10ec157d670e8e7f04ae391a88bc57f09f5329e367856d1035325e64b8bde992332445e94c9fa22e1a6a64ecbe5193a06446554c97994e064464b4c919922064464f5259a4b21aa295dd2bb01b930b612d8c2cabe700fc03955f18076023aaf7c111027157b6088816e84f31a6413c866a8447088c13f55eb893a153497955e983be0d6c8bd55e7893a4bcaaf2c5790b8a079427a84d50285578e10d8631049d578629b81868f430ad43d055df8c561b2267ac1c519e957761c9848707bd576e01d8072abb3046c0a4435185e20d42ac2c1e10309553e0f28146965b5614aa78b2cabaf01f403d8c02abab12142478c64aba7070c8548136aba31f643aa55cf8d0a484aa2bc7270bc9442e078910aa8ab515ca2a49e59342090c4f255cd84360b3412655cba746572602795c7818e3dcaae2c0ff20b1570ea2595c183ae06daadfc0fd040956f624d839f07d556ee2c695b9929a07b44d850938596424c2ed4491892212142db53238d024c8aadbc435234956d634985910e3d56ce16a82528e771cec99255b18ad2491a94ec517253956be2b6812509d956b624e843c905f166c0b78781105d56ae3478382ab530bdc19c55a78bee191aad2c36f04760ce2ad1c84d1125568621d8550a04f4f0c813925eab3f0dac40d53bd8d960dac2b793bcab3b015c645559b8e4e14cc38247c78f8e14f2807c1d501060414807554d807a04340c780e902de55340395599a7320faca4e803506520942acbc1d10a02549aacac48d2245564e2408503224542f6080806503ce42f2ac8c48707260f72ac7c5b1038e43aaac6c11726a11d9e01e8766a2070744881558b871a562627183b2ab0f03ec2498461014e008c21e558582ae054464153238be219aa685c7031a1932b62fb91ba991b019c9918d0b195a05446464d0b829a055c68547378dba1cdc82255838e660912229c67708a5560669a85051d5555fe2b3881aaafb042c2678508aaf73adc3108eaaaaf310843344e6180d2019c73083171acd4e962b393a4aaef05ac83555758d1a48a2ab9c0e903e240c68188072aae31f141a74f839f064da28e7c5650a3a473a92cd2590de555be0a6814b16d52e3e5ba8621171d356e3478d5aaadb0bfc8dc556b900a22aa98ac6eb262939f62f48675111e22444498845108e1ce473e5425a37609d4a12556985be19e4a1f51bb8d0a46eaab3c3c925815596320950ea79b15ec9e652238db6488a980c14b260154c62bb9530a313028c8c452b58af64ad2a71c57729c53dee0f38f7a808b039402252db8d064b6a8cdc0e3233546ce2b391b2a9db15dca76554b8d12552a904c5732411443e0a7910ea4e70c141af48a98d9a22a2803c05f200d46560e29194a2cf03ec8b3447580be49ca239c4750e3211ca980c1c32a4d463e020807290ab05449808f8f10aa0054002918e9f97013c7e552b38d9a4aca90ec5b7243a1c8aab1c6cd103555862b08762aabf0bf4186555d844e182aaadc2cb24cd55662c58fc6aaaf01540da544d81060204a2655558102021c23c55538106021c2ab54ef8106020406080cb29dd554607a80a8945728ac53c856b1509001e0728006a817157ca05554f82ae052c5a0554d8f021d0aa6fc6d329bd544e31f86c887ab0f54a89554b8bea08b430b5549818e4f3aa47c1d51fb92bcea17948f15e5551e5c6825b1c7155160ec81b4aa8738e412c8b8caa8300dc0bc8a1eaa7f162ca08553d8b1a407aa8cc2372a3154ee9c781d92415520ea4193d0990b0bdc91b4b4386561b22515c55f0ac229d249cc93914552cbe6428b6116862cbaa23c55d288d39a61e084d309f13826041808506c930866108e6918620a2c704544d8182032ca264c8b810e322aa9cc1e706c154de0bc81baaa6b15942b38a7485c7030406682e2aa67040c102553182f606eaa76c17b29d954be16282cb0cd554b61218a9ca21b011c886552b85f20c32a94c1df1fb9322e1cc803696932d246558b3502a2322aa93c10b02712d265b38b4902ae34225b3c14b029a2d9aa92c3a508794eae2f893aaaa471a3485254df8dba537aa90d4630aad05ce0b981b703ae0482464c5051191547e1b49040aa3b10ec8ec551b9d623b7438e8ee082ef05dc2a9497992f23352a8cd5150619539637594f90d91383633f829296db53945b68e0d1c01545e08d86c8aa2b0bec17e8036aa270f04a8454f98602544a1cec05507395396a7294f8a7574eac3355513860600daa88ce8d1746096c728550f85aa) (ReplayFast.packedGroup 6 0x10445ef8be301e21cd2b70cbe524ae05740eb8bceadab5b540a896d99796078c5ed81e52ce95b565e781d917b6076cb3a55f38a0a0f823adcbe9163a03a45ed81bf01ae01743ad8315274657341298bd117aa18dc3188bdf17d6123cb5187452be556668b18be28eb72fa458e80e917b603643ad8bd104ba2f5c5ec912117d640345ef86372b3144860628631228e4a1c890500d837e0b0c247900d0a0a2f9c0f08bcd247a01ec803500d88ea403403e801117aa0f8c30f92868eb72fa458e80e917b6035c10992fd24fa2f7c3188beb0586123c3ad8bcd03c259d23adc11100f606fc06b875a843b0c54126402784362f5403e821317a22f2cb6a82d30a0a2f9c0f382090c3e009c10e8be12db25b7e5f1810704ba2f5a10ec2490436087416981e72196153499d56dd8a92494a013cbd1179614145f38209005a009c01080dd092e12745f18be12db25b6e7b98b1cadb30e4c031803f211e221c3ee81350e595b5610d8bd504262f4401a802d004e0af45f596d522562f9c2828bdf0c825b5e25183eaadab0af45f582b117ae5aecb5c56d383c60522b68c2b505862f5c5f581070932426a198c0ed0902018c16392ef179a01ecb66861f0c620f7c5f587df2d9e0cc45ed82c30396406ab67c24d00620512b66c2c72506094cb508bd0ad97040c86756c980d20cbc364839b02363d0c26d442788fe0e3c21356c787260f7ab45c71d17d559f65f483ff17be5a2c5e9967d17d65b1c12b90b717ad5b1e8638bd0ad8b5b045f182cd17aa01f416a8beb00be0abc3ab87932d87036c06b871d17ce16a42d685cd0b8a2f3c5f2815303ed5b061638bd705aa5a32994c1cf00be0c5c007901b20561e7c0098244801f00340079328ad7f0abc16382c917a62f6c10783172d7b09143ba92e8ad7718c45f455178232545ab5cc10717c65adc07f8b1d04b22f4c06396bb17be5ae412756bb82062f3c07f8b1d02a2070c03e805d020e2f8c06f88550a0a57cc5f387410e8a1d5cb5182bd17b6446c5f556b9806a03241f556b788fe1204b5acbe12b7a2f7ab59c3f717d159160f386652c8a16aab58c3ff17d15abe5ec900517a15ab60438be117d210445f183ff2d2a2f7ab55c61f0d355aa603280ff01b95a9e1a3818d03095a960e282b50ead5a8e03e82bb2035428e15982b917ae428c5ea56a184b25a7e5ec832717a548e61cd9238ad3b2f641938bcaad2b5a74b4a8bd6ad3b5a745f3840b24ba2f7407f80f108fe104c7b98be5003e44943fe87df2b2641dc5e5569d88164974078847f0b6612c43fe87df2b2213fcb44569b8d362faab4ad695038607045e59699a5de2f32b4ad5e300c601fc23f80f10eae1fe420980f108fe2f94b4a9124ad2f031c064869aabc70abc15882b3056e2f545e995e317d55a56205925cad2703f412e8b1cad2305245e550bd891a42f45f3568bacfa2fac16a8631049e00847ba567d8d1a5a445e5968b2cfa2f5ab45c40b17ba123cb4591230fc61ccc8618bd120c62f4c16086210416091418b914317b55a46b3d8beb01fa075cb468bd71eea0074b4880db1edd5a46032909b213e2f4c3d18bd4ad1b1a845f5568bad165a32b47c6a117c55a365e581d721755a2e281968988262f92b43c0511ee95a161938bd8ad070c845ec5681862a2f548218bccacff096c5f48b1d2cfb1a84b3dc41117c542f6243848117c22f8c04390bcacf34a1c5ea5677963a49f4aeac25d17a145460df81468f472fa42058bdd07fe10445ef95d50c420e343d1840b17ba01f416080610c4221f4247838d062a42e45e78bd922a22f6c20883df21f62f8ab3ac71d17cd4a4e3169292ace7025c0de492b9242249c28e892a95ab14842918ad4ace328fc1b98a66acdf27ac1b989eeacdb28f41b98a64990305540ad815d190140b6074902c82ef15dc0bb566b8b0611c266ed25d19b9338eb358ce3088e2f8ab35c44b08822f82b34c4a32aca190401a83eaaccf070c281813caccb042c803564b80fa592ab31c05707ad41b6070906cacc31fecb2fc7e9084d597618a887cacb74a1c94182aaacb3402423a9657802a0f7270ece1d1c8e09645ca4c2d86ca077c1af4b27989630b4593565583c215140c452fba5f62daa65eccc91672096c65e5653823a0612559c56d0ade2aca958c6d7256116f625685bcaca3131428984e6993b131c09284e6981b303464e51e98af214b48f4564f8a5a4e1ab26c081010a20d2a26c7172899592e15d90069183231c46056498ae21c6ab23c685224d4bfe043808525fd590e36086c50c894af60a68ccaa267121c95e4ffd819a032cb214169899614f20b3c16702d23ff264bc085010644ca609c1951825301e6038c96ac8b16a42b88556ac8742ac1c25641832207cab1fc7df07bd43ee3f295f6a157021404190fa90f721ec85592eaa42b14c490a460989861ad430488ca9a171a1c30a4d019a12342c68055858066135c8d295850aa158f69e189b8ac772a1c2b489aeac7323bc2b488aca85350a42b48563153158de01b8183143d58d6216859d0aa126a62b3856f13510c1e2f8803304ea0c1c8dd911906ca127c0c1843cac6702140439118ac6309d4999962f855603e4053562d86da15a440d562b8cea1a92b14c49f21fd589e2a68f789eb319d47ac56258fb6205ab11c3490a7942be8579590ac4316b4260561f8fb6)) (q (ReplayFast.packedGroup 6 0x18c93a866522362f545ed807d038a0aec80d87590e8a463c0a88bcb2d9a41dc5e98109266d2d0e181811b1685597693a84a717c2338c23f84b0a99f0b5c986c075070d40f6165903ca47b10445f45063871a123c30f83df0fca1d240209115179e418c5e990b7245b59fc5eb506380820e34247861f07be1f943a487df00c6143c8318bd701d609740398bd124ae40141938bdb2b9a4544b518bd4a0c7010488a9063179d445607490f182ba01ca85bd67d163a041c03a8bd3215309645e882e5053e43c282cd05903a6071c5ed9143179d416693a848f00c60af403e80bf0ec23e3c3f29059215218845e9939f062a5b345e585052cae440a854c07d057a123c82c806324ea1d7c39987610fca01d4af98bcb2d9a2f4cb2e8146a0b3018c93a875f0e661d843f280750c3e214caf980171796051c18a82452d3d406693a80632cfa102c5e78bdd038e40627f9c2bd04d511d623a8735a0b22f4a23ac61f0c4248b45f5419388ea0f7205bc73325c101d6b4e8be324ea42a45ef807517a602dc2418be703ca079c0f081db17962f6c5e68bcf062e064c58e8151067e3e3c5f48747261909068c78bdc832742a45ef911500ea2f4cb4e8be3016e120c5f381e717b607945e5831703b62f3c0f0923d24ea16d40a995d2816f5a745f1927500ea2f4c0df8241216e2f3c7f98b1d016e1cd45ed81e303be079c5e58bcd247a2f9c2d9969b2d6e2f94280905d201204e40c982c10ef2200440f84b10a52149433b8ca70da6533ab5bcff32dd55a6e8548bdf02a6445239ad69d17c649d41208ff3163a02dc85b8bcf21522f7c03a8bd300c206fc15f80bf0f325a6c5e581e517ce16cc0fb83fd03ca1cd45f3569b80ea2f4c030969d17c649d405b81bf057e406c3cf90a917be0c5c122801307fa401c8c1c15317c902deb4e8be324ea42a45ef807517a601ec05b8bcd03ba077c0f08bcb17b62f9c9948501222b0ff45f24ff3a16e2f3cb4e8be324ea01d45e9911500f6000c0068bcd03ba077c5e58bdb02a23fcc8c1511597d242dc5e7969d17c649d48548bdf00ea2f4cb4d8beb07e22f74b6a82bf05722f6c5ea81e72d6e19945f3918f19c616cc88a56d5a1522f7c1f88bdd2d3a2f8c93a807517a601840df901b0e8a463c1fd96e0ad375a745f1927521522f7c03a8bd300c206fcb6a82c120361d14986d18f07e22f7285bd69d17c649d403a8bd3037e59f40eb81d503b22c745e58bcd247a2f6c03d82bf062e401c12d96d517ae42dc5f5527581da03c49864241a1522f7c12096b11639090693a807504822f4a93ad0a917be49d4b4d96d997ba0fc45f4569badc201d45e98061037e463c3a082430ede1d5c03d800d179a04dc0ee8bcaa4eb42a45ef912187f62fa2854d69d17c601d45e98061037e036406b848121522f2c0f181dd03ca075c5ed8bcd17ce2f3c15f807b01e2406c3ef912109fe2f9493a8beb2d560f7c1c68be9080e2f7293ad69d17c649d458e807517a601848548bcb03ae2f3c078848103ba2f3403d81bf03c62f6c15f901b0e8a1f7cb6a862100e600241ef512180ea2f4c8548bcb03c62f6c15f81bf03ba2f3403d969d17c6075c5e780f100c2120480d87df01b2035c8905275ad3a2f8c24090a9179607745e6807b037e01d45e9806103ae2f3c07881e317b60afc80d87df03ca2f9c06c80d72db22f9427f912187c249d430f969aa1535a745f1848100ea2f4c0df90a917ca44845e780f12dd214145f381e703c22f6c5e6923d057e0c5c03d900702a25baeb6c8b1cadd35a745f19121179e12040788855163a42a4b73cbe52db3104c5f45121ad3a2f8c240807517a659f40ea81db03b22c745e68be717b603b42828880a1535a745f1848100ea2f4c28190a9179e59f40ea81d9163a2f345ed80ed110142a6b4e8be3037e03c42da815321524482b4ed6d917d144860a9807517a6599c890969cadb35b642088b1cadb3035cb6c916317ad5b6603a9250ad6f07640f18bcf02a22f2ab50c5f70cca191ab4ec31717b54d0607780eb261b2f3cb3e8b1ca24306fc0f181df03ce2f2c91e934117cd4036b418bda827b18dc1274075818a035c806813d261a01d4b4e500d80ea2f2c06280d7201a2c747b980212d0a0932806c0751796035cb6a8beb17b2448419393a280eb035c806831500ea2c7409e96d502a22fac5e7912103aa076c109927d247a2f9cab2861f17be440c282848d2cf71de43f283e0a01b031406b824d0042084c8068f73163a5b548908beaa01b035c1268021018a3dcc09e407580ea187cb3e8bcf17d218c431b8beb17be40340a99688a01b102c5ee83152cfa2f3cb3d848f071a03c480683df17b61f840ef81e71f1e48f48818be680eb031406b8075049d1d6e2478bea827b06fc06b8b1d027a49f4943825317a244845ea831504ba5a845f5807d057a2f5c5e58bd90642458c3ad8be3179e5adc07681d5247a401a09ecbe90c622facb6c8be90c622fac31b8bdf091e5ba409e8be703ce076cb7356e9963a031406b824d04262f4412e96e2adcf1d6c5e7413d97be141430f81bf062a04f43bc96e58fca57cab71c2eb17ad44865e8825d17d244845eb473597ca031406b96e1163a59f45e78f7302a600845e58bd90e6a2f4c193824c8e6b2f94b708b1d2cfa2f3c0a98bcb03ba2f3415f8be902ba2c742058bdd07fe) (q (ReplayFast.packedGroup 6 0x2f2c03d81c9021210a4815850317ca14145f3805f0eb21e0489b834d031a465486d8bcea25b0724b6096c317c544861208bdf17d6123c0388bcb039201ec02f8429021200cc0188315201a2f5c9a0824d2b9a1d6406d8bd50f020d340b890ef8a6e494a85bc49517c5178e08e811f2cd109060388bcb0482178c5e9831717b65ac458e831500ea0e1c164932c8bc7178c31b8be89f1b01c45e58025005601d47c645e38066178c1f54f8da25a041c5ed909b062e2f4a2f1c071179610a4084847d0942126c24a8be717c22f8c0e8807f24ea178c80490ef1795178e24a8be324ea01c45e5805f08fa12845f381d10852126c5f0807f0eae1d0412081330a022f941f783fd17ba463c58e424180e22f2c2148109048211f4250849b092a2f9c5f08be303a201fc93a902b0a0244845f2424180e2178c7c787472d622c741208bd31f1a2f5c8c19341231e5b627c6c03100ea3e3416390b684835ac458e85e31f1e1d1c12d824117ae02d47c6424180e22fa41fd83f124ae09022f1c0711796577c5ed932f0176070c7c68bcf17ae59f458e925105a6178a997c0711796042499755df80e22f2c08481cf265f04dc877d0ef163a460e8909256a1df59f41fe9183179d3e360388bcb00be10a401990ef058e0b241628bd317b62f540e7807d1f1a406c93a90f9ad662f8a3bac77525c143be0388bcb08520424012802b00ea0374b5480df02062c745e78151038604dc8038f8f00061d1c03945e38056009403a80dd00e22f2c01881d1038607245f38bcf179a178c08e9669049d42de42f8beb0c82093a806c2c7006208727c6c79f21f24b824a3c31504a11e1e3c387cb062e43ba038d00d00e22fac16a8bd3003e031c165836717ad1e8e1028bce86cf096cb6d4071a65e403408b8bcd00f6046c08c84292bbe2f5c16282c717aa2f4cb3080710f462c745f483671f1a2f7a1b3cbd300c2123c3ac927501d22f8c85b8bce80e3598480695df17ae0b1c5e98061022e2f341648bdb058a2f541a6811906ce4cbc03d84292d321d64b3a8bdf0c421e8c58e8071128d59d680680db00660faab30c117179a4034aef8bd705922f6c1628bd5069a0b1c5e9820f0852408c13655dfacfe2f4c018811902362fa45ec832704a218d4aef532fa01a036c08b8bcd004a00ac0e081cb179e2f6cb3e926b05a64cbc58e500d8056009403a900d01ba59d45ed8bd9064653728a8c3932cc21d82806d1512cea2f6c8068bd324ea5a145f18beb2cfe45a45eb5151acea2f6cb4f8bd906464542b4fc47d019240345e98061022e2f3403d84290ec21fb44418beb2cfe5b8a441c47d0946129424f8bdf17ce220c5f05675a01a2f4c0308117179a01ec21481cb2cea5a14b4f847d0946129424f876117be2f9c5f087ed110714e4441569facea046c08c969f25262fa2b4fc69b2ce95a765eb969b84b62c72b42c025005601d406f927501ba12645f15675804a00ac03a8beb2d0a037c93a80dd17c6125cb3a568597d65a14b3a9699006645845ef8bd92a9e40345e9862100c2045c5e6807b0852072c3af87330236046400f831506564b8412286c917aa082cb3f8bd117ae17c4a529262ad33123c24596b4ad0b01d4b4286eb028d5a1608d81192cf317dc364500dad0a4032b34c63b0c861b22a89c031049d4036018824c885310a41578031201a0932975d2eb17c14036214951317d60b0c806551388520abc01896bb049d497631c9512a14716ac5f3442997a60ae45ea82bf17b659e41ad966905822fac03a842917ce1e26b2284d90b5510a65e982b917aa0b045f5866517c20afc5ed967906b62f341a382b317ae01d401582af2cd25aa458e802524d62f3c8518be3017a042429c92eb0f061e243a287ed085610a4004839324ba2f7c1f7911517c959e65e98075057e2f6c15c91c917a959a65e982bf17b60abc03a838505822fac24f8be109462f7c1c984a517ce0ae45ea82bf17b602f4084834706b62f3429c92eb0f1259863f6842aa1470b045f580750932428ab2ec1d322a20c8c5ed563f890a129c5f08ce32cba0e3cb30536f806a0facade847d09422f845f38be907f60ffc1f88be5163a2f7492e85af071e598444253378582141431096bc90bf1214247848b17c62f7c5f0808710bd4a0e0e7805f24ea054494193470e821d143ed876f026e003400a933717d659a45ef848110a65a8c30f9678a68f49d40395283839e017c93a80030012001401f813717a21de480592830fca187c4298bdf0c822fac99bc4850586406a80ccbdb039e2f2c0e596988c4f01d40a14331891e18841ef421f8d1e16cc0f4858717be12042538be908262f942ef84ff0d2a245480c405997ba2f7c1c6848100c6021c93a8075093a189c5f59337179e016403280ff2d52426c84f82c917a62f545ed8621038a58fcb514059810e12743138beb266e2f3c5ef8bdd094e01d458e84190662187c3108bd325060b1c84d936f17a20164943939f049e2f5401880352d725b7410f8bca86630e34240806324ea38cc1ef81510fca2f645e583312a9e4bbc5e98323179a0b045ed807b2bed4cde25380752cfa040c9a384168c4f12745ef8bdd094e01d416596a90832189c7b78bce8c4f01d424e82cb2d522c742409275266e187c71981511796019c83b954f003e00cc08d862729c94cde020838d0902) (ReplayFast.packedGroup 6 0x2f3cb3e85c9163a0d9c12d8bd7213a499a1b3c0db24f101be1f18bd300de2f6c1b382c905ae2f5cb3f8bea86cf0d9c18a806f261a2f6a1b3c00f17ce0d9c43d8beb0e661294b55888080df09045ef80711796140c5f283e317a6017c2148109062e21ec5f587330eb2401c44083db07c62f4c0388bcb00be042411f872d00de5baa440c071179610a402f901b0f3e1f7c1f18bd3048238dc5ef487b86ce0f8c5e9824117be01c45e5805f0852188486d800f17ce05b45e68025005601d403f8be1093a153486580dc8f1315342d543678f122f5c06383e317a6007c1b3478987c62f4c1208bdf00e22f2c02f842905960b145f58bd50c4201f47f392e087c7003c5f383e3059a2f5403e8429058e2f5c9a080711796017c1698bdb039e1d843f6877501b601d42d5477582da2f341208bdf0a6e15349da8be087c705b45e6811f0066007c012802b0062093412794e50c562fa2199c4a524f1095624e9626843b0094015807501be49d406e849717c5003e018800f17a61dd4169821d001e2f4c3ba82d300e22f2c0e8824117be14140b68bcd023e047421481090062440c3bc87e50f1240ac03e807f00222f545f083e30c3e095433383330d911e26018887a8eeb003c5e9803117b61dd43c4934117ae0b1c43dc9470c3e093a3c4cbdb04822f7c084807117961dd40e88505085240ac399968a8eeb003c5e9900d17ae4d0418a80711796074401896c50499003e0388bcb001e0c5c4408bda801f1e245eb824117be21ec5f586210eea01c45e581d10a0a10a40848947001e40aa440c78917ae09045ef887b17d618843ba807526891dd61208bdf00e22f2c08482c505922f545ed83170eea440a43dc7330f122f5c165968500e22f2c0e8824117be1414214810920560c5418b94cf17b51e260388bcb03a209045ef8505085204249a0825b163a59f45e7967f17d61ccc804878782a65b9a399c07d00fe2f543328be082db09045ef80711796017c214807b03921ccc5eb87892682187c0b68be7091a5b943b0416d90f62f6c3998bd70f0e05b45e9824117be220c43d8bdb00561ccc5eb8787004a01d49a0888101ba01c45e581c900f6017c21481090eb21e04464831507120d1c8468170919301ec0b68bd300e22f2c0e4873317ae4d041208bdf08520424815850304b65bac5f2487b8e662f5c0b68bd300e22f2c18b887a8e671ccc5f5816d17a601c45e581c900f609045ef842902120094015807505965a1444080dd2d52040c0838b1d179e2f8c0a884811192401c5f38315062e4ec45ed48818e662fac0388bcb039201ec1208bdf00be10a423e849f094a1d845f08be70fca22023c4c73317d601c45e581c900f609045ef805f08522f5c9a090bd0ec21f943c4849f094a2f845f38881872614141ee478997ae01c45e5816d17a6220418b8bdb062a1e1c0b28033003e00940158075214601c45e5807502ca1ccc5f58bd70f0e220418a816d17a60c5c5ed878917ce4d040e4842900f6017c85e87590f02042403a83890cca0d1c975478980560094019801f0712514c3c48364a17b01c45e5816d17a6220418b8bdb062a2f5c3c3873317d605941208bdf0066007c012802b00ea121c5f0866521470e24a29933a91032f5c3c3816d17a609045ef887b17b62204441d0bd2d3522065eb887b17b64d043998beb00e22f2c0e4807b04822f7c21481092056141488d8be690f71e1c9a0873317d605b45e980711796072403d824117be017c2148025005601d443d8759110244dc3f4850517aa2f9c44180dd0cca2f841c9842b211b14dc865487b84822f7c012802b00ea11f424080dd17c60404b4d4787a6821ccc5f5816d17a601c45e581c904822f7c084807501b60b5c1688bdb17aa0c5c1a68787226e05c4246853721451cce0b68bd3245a21ec06d824117be05b45e9862100e22f2c0e4810900ea0b141648bd517b6083cb5f834d062e4cdc281887d0e662f9c5f2879d24ea1e045f1935502e121ee1208bdf02da2f4c310807117960424012802b00ea448489680df24ea251c06e8be3062e125c2498bdb17ce2f84846887aa25b01c45e5816d17a61ccc18b8bdb22424c32399c24117be123c0388bcb039210a403d805f0ec21f943af873302da2f4c3108e36a24309045ef848f02da2f4c31080711796072403d805f08520c544a390db8ebe1d8439987e51c6f091400b83de928f09045ef807117960424012802b00ea037c93a80dd17c6125c2498be7233e2f820b6c03102da251c9a0936d17ad251e0b2816d1c6e00c486d82cd05a60b1c5ea8bdb17ae251c89b50db82da544a71bc24117be01c4012802b006201d423e848f091a2fac5f382d504aa0374181812109b2432a0b6c03102da0b4cb41824c82db05b493a934117c62f5c163916282db187c5ed8be90c5618c4890824117be2fac24780711796072403d805f08520424012802b00ea1d843ab902b0fca1e4c282850317ce2f94896816d17ae42fc2098be3163a423c5f0840700b105b60388bcb17b62fa43188beb0c56448402f824117be123c0e4842900f61d5c3c98109205644b42818be50a0a2f9c018913717aa05b41a3827f0d0a38dc03a86a10b5217145f1416d84822f7c0388bcb00f6072408484292056140c5f2850517ce017c3ac8781232a05b45e7818d21b544de1208bdf00e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7402e8bdb039e064c5eb8103179e05440078bd3062e09645f4847517a1003e0c98bd7001e2f6c01fc059163a413c5e8803f027a189c5e58103179e05440838be3039e037c02e95cd17aa5a8c3a293468327003c02c8b1d04ba096c0c98bd104262f4a0c9c13d018e016458e825b049a2f4a007cbdb0482003c5e941378b920952007c33f001a000c18a86271796073c09e80df00b22c740078bd702062f3c0a8928500e5003e19f807b179a01f45ea800d062a189c5e581cf027a016458e800f00ea087c9278bcf02a204dc82f8777031a1f2c0c9421f97d2087c943433f862a189c5e581cf027a037c0638059163a01743ab901b0f261f7c805833f0e6a21ec5eb8bdd04ba2fa45e892fd24fa2f7c30f8786867f189c5e581cf027a037c02c8b1d00ba003c03a8be3249e041c5e78bd7067e46545e696a7205921ee02c8b1d027a030c060800f0e6a2f5c5ec831d065257543d1c21324711cd609e8059163a040c3d14241862a189c5e58bdb039e04f406f8059163a0174120825904b62f445f48bd708eb0b1c3ab90070e82001403942c7827a189c5e580df00b22c7403e800d17aa04dc9be8f8f17ba1d1c8c742418c4e2f2c09e8059163a05445e781032659083e14a82e4827f145c28e8a82827b04f409f8bd300b25a6a09fc13d041e0b545f5968f041e0b545f5813d00b22c7412e8bd117d22f641fb840d08062f7c5f28bdd20c604fa10ec3092471083e034813d2682016458e805d00ea083c5f1901117c201fc1208bdf090e0e4c12e821d17a22f645f5927d200a4e8c19382b70c3e2f6c5e581cf202d090687c820f97d204f4107821f8c625a32107c13d00b259da09ecbd717d2090439a8be3041e2f4c16386370279083e39a8be317ae0904035807510fa083c242847f17d62f84165808701b9083e5eb820f210a2faa107cbd708ea21ec5ea82b90e6a2f8c93a8059163a0174464807d20361e7c970875f0f62083c10f82c904da0dcc5ed48c997ae44bc80c487d90f62f5410782b900b22c745ec873517c649d45eb824100ba036c23e84a109462f9c5f5821f2cba07445e5421f80fa1d7c3d8821e90f7016458e825910f51cd65eb8be907ee090639a8bdf17d221f42018bdd071a08745f5848f08ea016458e805d07be1f7c8b488c905d62f6c5e782c501d20902464c87d00b22c7403a90a890fb42c443e88c917a921f643e8be117be2f8c39a847500b22c7484787dd2046083c15c8887210a2fac80c8ff3059241ea43ecbdf17c6120402c8b1d24ea42c402e800f00ea021c84d8bd311922f54175908505922fac5ed90192d461e7c43e8315062e5a42464c07511074c7484f47a388522f3a23ac47517a642145f5862117be2fa48428beb07ee0fec1f88bdd17ca187cade8be300ea58fc2d685b50f4511d616395990c3e4a1c5ea807511922fac16392df11062f7c02c8b1d20b211d45f348c9a28e1a14b2d4883858e04f485b488180a23dca02cc05917d121ee5eb8bd10eeb0b1498d42e7856e406a10fc2e705023fca0c9c7750309016602c83ff17bd016602c8bd72bc610445f192752cfa2f3c3138bcb2d12004624081c302a6140c0c980112cb1064e0a9819280b359f45e796ad043e01645f5421f88222f8cb3e8bcf00ea5ac443d8bdf2d2a2f8202cc40b08222f8cb3e8bcf07fe2f7c10f969517ce01645f0487b893e0b2cb544627801e189a0c9c1c30a06064a3c3c48121e504f65f4936f02791cce03a84a10f0e0b1c39992de8f0f12845eb83eb006a543cb464775868e4662399d39f02062f3c0838be308532f6418a832706422f2c9418bda827f123c15b934108522f5403e813f17ca40149cb8bdb064e2f2c92b8503039e5962214d287027d0f8e2f8861a84832f540e296a2843b09040808b1d043a2f5c5f4849924a2031c318869a848308745eb824117d10d9e0e281f68483126403a824117a6096c91e8b1c84830b5431892de843b0b2c8b1416d8d0a0ab205bc1c71e1501c6083903c804b2c740128071263a2f5a012c0b700ea009416590be816f021c5f08be9090e0fdc5ef407180d24942012c02517ad01be3cb87452229009658e847d00ea00942d480751ea5009616a9250801f00cc1208bdf02da2f34007847d091a121c2408be717c22f8c2a6843d0972244a007c16d179a01c45e58429021200940158075001e2f9c03780b706ce2fac39984a501ba08745f1924f21a604045e78bd7163a05449a7421d86ce2fac1f18bd3001e2f9c012802b043a2f3cb3e95392d39087605b836717d61ccc0078be7043a01bc1208bdf00e22f2c214810903862154804878716390d9e0078be7016e0874037816d179a09045ef80711796007c012836717ae434c5f18775179e21547cb8b1c8eeb02dc1b38f6f17ad0d9e1f1813facfe2f4a05bc06f07c62f4c1208bdf00e22f2c21480b706ce2fac310932917b60b2491640b781b601bc1f18bd3001e2f9c1208bdf00e22f2c08480b124ea4d045f18bd71f1a0b2c162813f17d62f543bb8621016d0d9e03783e317a601c45e5842902120b5c1688bdb17aa073c18b90b480df0f8c5e9800f17ce09045ef8071179601d42818be500de49d49a0821d17c62f5c06d85c51f1a0b2c16285a317d62f5431092e118361dd2037c24117be01c45e5850317ca0f8c5e9800f17ce0094015806f0386) (ReplayFast.packedGroup 6 0x58d22fdc57f242909e62fd8278a6bf03acb03535581c2576a9a3c14f2b2d4d1627f9594a6831c9c9e651bf8ae646fa8a5c68122954cee03c95d6831707740c5446b81f611aa7e5c0651f954a8636792a0a66f1b9c9e54fad8dba3eb2997c67927212d9e0a78b66a387159c8e1528d8abe4a32996c5af1d5d4c96334866f09464e9a98dc0f723454c3607b935ea5fb038cb2052eb839257ba970c489088216cc9bb94d311094b7e2bd85e50e2a11c2967c2852be14b1602f81cf0ebd4a160ef9244a0bb054c82e52838af61a1c25c83c508e10b4e1698252a3e7415c3054fd78ace0ebc28e91f29f3b148c7ce8fd6888b21fca058829088a14ea3d6c7ad06a516f62b385bc99570494655527f8f7e0c6293ac58d06e63d7a39bc1330e6d41368269324a43b162c90e51cf8dce39e4989919105aa4e8a876c4c50dae14742b286f1239e21b44358875100a203c41f965111561424abe85b70092070c0a5812901e21da4876526f883e0e5c20e5269818a16a26e9cdf50e06374a5f1c1db17c51cde1b982f10e6d1dce3b980bea4cb15d42d34d8f8cee363a92dc68f1cfa4f4a7ddc2f11f75472e36791caa4af576427a5251a58a1bc2927c56302d6521a91ed25b0de548b634790a4a3a315aca044ad78d9e2b5a86dc5e921b61a8a8cfc3ab25811b8e2f486e2a3330db433c87629e9715b40928f4b2ca1465626894172209463e33c828ca30719d44db47b986da02342b787b90525385e16f8e16a2d315dc0be946ca2cb19bc334915f85a21a6a3d6c07d0f594516a858eb0a26f1a3c9e195a30c493ebe2c68faea26736c468a815116e90d36717834d1c7144b6ae691b506ca0b4c0ef8386a2430d0c8b251098d821c22881c6c709a613547b38310a1f31a0c7b150f38d020f8a86dc85b217f211c37150bd808e0eccae88090a16f179c35892ad0cd542d631b86c32b6d42c628b9324a153144442f50a385ae079c85181b9094a0e140be85aa90ab120442a50a7838607ca851c5770afa4e2a84fc1592215426e0ac9100a11f055caa644298be218dc34383e325b6014c14c8428a11b18c4ad9461d878a187283dc98d06d226925d3c36d13f92e965d384431749352e5f98d4aa0d3031c8a250658902222205ac525102e1f9c3ed879707ba02ec05a81f2a0c712342d884ff07ba5894292412f89c604ba80fc493087911162208445203d01be037958e9fdf05648858fef2201417e0868766a0b31224834503d80a606ea816c07f2265080e06080cb040540ae17b8c85286140662f9823317ad40366f7844718393f9e17e81449f2744243834f8d89b2135c7b34f0baa2a1b22736c55d0b1649fc29e4e6b8cde0aac24f92f49b5f167c0bb491b8d06246a6d4c03504fe0b4419a4da78bfe18da5adcb5b1b4e2d7c12c8dae9b4f097412b8b5c96b736a45ad825b1b4d38de018801f0471385e33c868f26fe4e82705c68504ea0aaa6c7c4ad0d4535be11b91ea99e31bcc130d06504c1186643b861898970ebc9b443d187a24d8261ec5ef0ca651da611c6b30ada472a60dc56f0cee1d8a5f5ceb51cda0d346c74be7846247aa56bc56d024a472a564cad717ce14842918ac88507021c24e92648327064c6258c23050630f25f3cad717ce2ba25f4c4b9040d2f9e56b851f159d2bc679786a11d4d2b86570858d15e12616347925492cf25944c2896d0a2225da4b2c965296a259a4b2c51d12c92f964ac895d0a3a258a5f1cf930b512f86a87866a97bf35bc5e3814d19e12efe5df8bc30e3a2e7a3d1c0690f452f76250917697b70bf48f64bd98786445a5ebc6890c352f56340956697a705e439a4bd18d1a4c8a5e7c4cb297d2f36340827d25a6452a18dc37305e204cc28d831a97971b0435f88cb163b0c441d5955c928f1a14b0a82a70d1a4b3a464c7291ec521f6340861490f7429c0da485f898a0ebc2b584e48eef4744a718e0728c51d6e37583448e6b007ca3647338d0a09d43374637886a454a313c22b284111d611883108853029407d8fa4867f00dc7a183bf11950b9e07d80a4858f1a2ca7d42b98906074c3ab428785ae49a2120c0ef05cd087e49d83731285064e0c98e6b050e385a0c9c28b050a382a09ec717037902f60ef954480eb03c48af405980aa322a01fc69b093e19ba013c42f004b1a0c8cb400f86b649bc7a78fdd0aee59ca002c00500b22c740078bd305660ae412c8bd717aa083c5e8400f801e2f3c00280bd027a030402c8b1d00ea00945ed82b52da22f5c5f18429007d009600280bd004d003e09e810317ae001415a8bdb05662f4cb4996ae800b003c002802517be04f406480c700ea217c5f58be90c5e176a007c005001e2f4c02c969c801f04f402c8b1d001e2f44b6f802517be016458e8483090a2f9c5f586410e65009602c8481091e12345f18beb004a2f9a007c213027a031c1278be925fa18c43ad8bde800b003c0028bd3004f5a0c3138bcb027a037c0638059163a09341298fe317a209745eb8be9020e040c31b8be3179e2f7c0138854800b003c3138bcb027a037c02c8b1d00ba096c12c8bd717d22f44083810317c62f3c0a881c3043e1d5c80d87410fbe463c0c98bdd00120014803824310a60fc45ef421f8c4e2f2c09e8103179e070c02c8b1d02a201f403d9681058d064e09e80df00b201cc58e400f8c4e2f2c09e80df00b2)) (q (ReplayFast.packedGroup 6 0x49f449586412186572c1ef831d205e575c865914b219a20d4aec89bd9aa235945fe8cfb191e35b486b8d5e92cb29dc36b8cf0925701940278f730182031c93e95cb07be0c744b290c7012a4014375810101920314008821321a224aa4b2c6c314d924ae20a863b07ce00dc78595d71e8624ac7a885de9257168c509892a812b572c1ef831d200a013c7b980c724fa1bac08080df01920314060902f218e0044109806508260ffc329862b0c62433414080950d923d0c4de87150e3217940da85a912c926f637586c91e8606d48cb83a5006e575ca9282070b46259649586131592301c66f8965159d24ae6b58d670e3a350a04ac6eb012a1d56019811f1e15025630f80370716321426b84d3074a061c239818d2326092c3aa809517f1092e5f98d4b04962fd21efcfd12b95092e2258d5c812b02543aa8d6104960f7a3aacac917c90f7e3a787550fbe20041ef84b11aaa16d4682463f8d162fa2008c40b0021184e564892a85ab3b8473d86a11da9093e4de89c9137e307c950424b8902121423f8f108277013c1254011880a004409d8d65080a581476c413b80221024027821300ca430c63c950f05aa18fc9d1813b219a0a04738829905ee431c7b980851fa248e492e80df2c0a047c6478d6919f62ff4686804302b2422209dcc7905aa4e8c109950f0c72187c31f90c3049e0fcc008813b0902013c03283bd0c260f1465780852862577c63496c9191e357c6988cfb2d8e03cc3ee874d19c22ff414c955099c3010c0ca924c995f32bc02780c11ee532be30983bd18f20b549d182132a1e18e4861824f07e6004409d804f00ca50c49698caf02365392657c3bd2a1e18e430f82d50902018c6af8d311a42577c634807f2d8e03cc1588cfb0fbe406c0df90c52c1931e6027821318f2430c12783f3002204ec9cb8caf07e6590c1864cafa72e187c109824d055e3f8c2408063218e58146868d5f1a8e01fc87d96c6849f013c1278caf2b9a4e5c9919615219932be109804f18f34bdc125424f8732013c03282131916021c1f9950f05aa18fc9d194f92bb60f149848e71219904ee6ac96051d950046ae58011080a04ec8638df48277084c027813b0497571c127413b80221024032861f049631e4240813b0ef21f9474b93b507c2140c6fc8f3501fa0a0a09dc315002210248638caf1bf2042c0a78503027531e600883f3218e37b2634c3bd01064b4c08f94e4802310241f98405038631e400883151cde4a1c30f92f719c221a43bc900b0fca1e5c7508f1b213e06340cb8c6905324072750c61f0cca3a5a670cced19c212049d885032cf539be86195c924fa10141f9840918f2004497b86eb0c3e0c54027821300ca3a849b683c505ee3dcc06092390212576c73790051fa139be07881c32c0e052c4348f911cdd3a8620283f3081231e400895c924fa4bdcb078e709cdf3a5c7378ef51e1e11fcb254e9789023c92738d27d0dd6013c109806505ee3dcc81780c105520e6c92e868b1e860f5a008c2132b9a413c12682af05aa3a5c00886a11e71004607881c300be16d40088e6f1e4201f42428ff5258d31e60e1840907e610141098ce91e563c5c0a5810b0a0631e4ae6904f049a39c475082af05aa01f40779009091e3cca63cc40507e63c5c2048f2b0a0633a498087790fca5644791804f062a430c7b9902f018e31e493e919d0dd64c24acb4f2587c25b1c2818f249d2f3a5c75080111d494bde1f986eb25ed581e66b8ced19d2338466482b50021581619395caaa97195caa555f38bca076c2ee55f18be251e48b255ef8e66127c8dd5269819249a26dbcb8b0d422ef26bac6850bfe09cc3354cf582aa36da679ccf30392070c0e78d7499e733cc0e081cb1a0533ce67a8cf2a57b4af45c655e384ea20d2aefc069006e093c12684d928d5576e24f950f25e6136492e55d9ab9a4a1c3759308abaf136409053a9810a4ea281ac07b206933e60ef83592ca5337e27f850319be33e40ca8bfaa8e33e94a3891d4aba357446fa95d58b5e5182ae8c5b128c156662b78958a7f34fe42b6856b13914c0e21c9302ab2f39c463c82851d4156561c0945324154c0e2b8859d0aa942260868195211132ae8128312989706d4981818a986b01f4158901a95d301f403c8c34959f2ba44bb81ed159e14d45648caa901715ac1d7880b189534fe27f85011a7d4dae23b936b08e1563e33b8866ab0b10d4012422584e617fc112557d8d9a19d4acf556783c20622aa6c4ad0d51552e1e2914aaa8b147494d51918ca64642a9cc3ab17ad544e24f843caa172cc40aa8c869653054c59454fb934a158c53154cf9376158c54f54798d32465a3e3d54b28f10d462b6816b098e1f1c1a85487a90e2692a5ac195000d521e1b9899a94db04849bc49a794da15a44d35477995e55bc6865463ac7615b42b289b4a8631b141819478a843332c6e7814b1a69502e33a895ea813199c36442bb857e0aec717540782325b4a9e6c4cb0b26141a822c37320894f2e1b98fc6a5fb070497e51d18cf6474264ec55f1939423e0e0908e80df010403753b5891a57ca008c0f100214ec60a99666a74f1b74a03538b88625612576c67515d94dfe03e9604a2b7076c8ad40078396001a213c441084d4df62409122a6df1a2c7de4fc985323f229b6c04f2199451e2509278820f041c8a352158ae2) (q (ReplayFast.packedGroup 6 0x19ec2f48f8280cf0be4a604065a56e232a02dc89f1c35006e00d88f901a223fc36a80670cb2034c06182eb00b601ac034806516da08cc45a867905be39dc71886212479034603380d301860bac00d88f900b6328c32b88c311e6090c98b82272445006e00d806780b6034c061806900ca0baca83401b80b6034c06880c300d2019c032801b0ca60bac456931511860e1c96488d7119e0dccaa348d7a94a46d2456c05b00d201945b6489f8c42387a3adc5632b3d13a648d86c323a9035628988aa80b71d6c47180d50a1e23bc36e858d09d223fc365805b216248a4456963910da21bc346868f1f42466447c869d116a17dcacf91bb119d035647780d501a201a403388e30b52163427488ff253a145c914836f1cc21a3c4618bb311f11d6e471889f11ae23fc36986f110d63d343ad93d31fa6323447c475b913e235c47f86d30de221ac7a6806b00d22d3c47c8c8d0eb61c82646c36f00d2019c1a28bb385ee585a5a7c0d501a601a403380650c3e1a3c34d8bb30a0a347c5a7931d04b634ca5d9c06b00d2019472c8bb3263a096c74c48eb84ba2dea46eca6d1a851d6e34685f70eb6193a46bc0d501a601ac03394d10a6623e434d86db0d1e238c78e8d6b0a0a235c79c489f81aa034c035806711c6227c47f94d111ba23e434d84ff0a02356a44fc89f11c5237647180d501a6534447c869b0d1e1b74035806711ae3c842818d7091af195c92d88f2913f146c44f405b91de063406a80d10b1a16a487688dd00b615742b388eb11ae226626883c326c1016e8588875107e145c2c69229253a0b0c0c6889900b6337c826849101e207a40e28757191a4bc266fc6d319be3e842c688e299bf148c44f4caf8d8e0cbc64ec27d06c90d8e13a91db06c61b1417f81e7190b40848dd4c7d89a23d22111c6c906ba088a134c6c50d821b1c32582692c8531e602b917e8713036c1c44c69878a342a632c657079214c438287150e2e4842623c58109f5307635e86bf0a623e6a30bc5f50426185a604c44310a1301e6038195032232a2603c005031e30725fec9dd0b2627625fcc08327812b266fe85b51e5d1d568a594a48c77319478684471e0d073e0e181cf1bb918e603c807f181118ae03d90128a93152424e95248bc70d7c7ee43df82d652ba130c48f07c104ee34092c0800f084c003813a80231dc43e983b4800f0f7c10980110c56001c2538309200a431c027806504c251648da83612b9a178c1a184151ee640bc0628639270a529231cc6eb0c72497419d8f431e92464c29a4261ab961bac1ef8213009e3dcc060834304c20c2403285f7067618ec320ca970b262a7a31dc04f0c561bac1ef8213002218ec18485f70d92130c0328f7301820cec863902f0686001c25384150c8214d48c9850f04c2255c5468a6b153e26eca678c9d02d63eda321c6cd0d9e2b6a320c3df04260c2402780650c8118ee02783df04263dcc06480c501820d0c37590c304c2001c18480652aca0ff431d83e70c860cec01b94e50b5613544b38af315911d4e23f84430962416c04942618eaa190c113823b00da143c13086f68c87001c25383df042600443158309218e013c03284150bbe5594321863b07ce0fa4b34875317fa1c642be857b2582463486695c517f12ff6008862b000e129c20a83e907ce18ec32182132aca0f7c18490c7009e01942f281b72b8a1c5496090cd17f2020414c918d0676490c96f4bf985522fa4042833b087a465a5f2c52d0af213ea3aac3df042600443158309009e01948a585f7219a591c81787551e861b2419495ca8eab013c008862b229643343aa95cd209e20d23aac04f002218ac8a590cd2c8e17dc3778007094e0f7c1098309218e0194375833b21863dcc29a8a13018a032420a85a30eaa55940da8c0d159257544da46359e8613e2318ce890a063a0a04ac38d08bd001e0278f730202037c06480c501820f7c10980110c56572c1a186eb205e430c1849005218e0254032863107fa001c3208534800f1bac18a813100be084c2d6919317ca18e492e833b1e924e3c67986351bca32a460e8ddd1bd6371c6bc8049032a001c15a8dbd0cca3d748068def0502121c446463599d2042c31a4be58dd60c543229379021237d467486358296574a318c4150c760f9c19d8f0b0b563d0c2ef89671e5518ae1ef90c7012a013c10980650822104c31a86550ca618ac31890cd05020c24ae5831521863dcc81780c1018a032419d86c91e8616ac5f285df12ce31d46728bf3a33a37c25f2c5ab0bbe259c5f286a11bf633bc8ce8c7c97cb311c6e4919d19892b2679b86a11d45259e5648966959f140c2808e948eab1d547ee4a6d94da14142808ef094db3bcc2818efc88bf018c247901688bb117422f49c989c6418a4dec4cb150924ae27f8d3686771b24197c4d909ae00da04ac0952b960cbcb02830c812b572c0278f73018e49f4375902f2186004404a865505ee0d0c19d87071fc21c5496095e3219919067a19678812b013c7b980652b960304063927d07be0c7404a864104261bac4958965874a3212495c037023e59e2320c04f1ee60404817801100da092c23982270476259454045e387ce178c01b4095ab960f7c04a831d009e3dcc063927d02020304817801104260194495925d0c8200dc26b83a5219626f2320c011012a013c7b98101018e) (ReplayFast.packedGroup 6 0x93e60f824f0ade158c55649d38aba270a4e3c9d31566271a127c711183e4ed412755478dae1b6452a548f83be408223dc3c308f54f768da8c2d070d2b7e56f93dca84f1bbc1a24d73a71e46d4648c17504f603721ebc41d083e0f9c1eb4181830232442aa86c71c0d32460c085569827381c9054add99222b746098d72a81f503c558856115a12b9eaa3942695c32b842c58ae6a84f509c4e849d39566274a4f9d48f136d26ae4d5899906d627ca4d5c36d06d226aaa24c9b906da2802528ca5b0a3a294256acad5289155fe1b48a64aae30194186956b87960eec7cd55659f360c32aaed0ed14c12926518836913d5291652285690ade29229fbd3f70ada15ac4d655478ada15ac4e25541a1da26c2a39c2fb06213c1ea398f06948b26742b389a0933f5504522856f133d55062b6856b1339546653e856f136d2b369c68acca60b4c1415355178d1a580aa8ac22f1e1939a62c08e6919e213d426a8f10a2771a2c89d5509aae2223aa81c9df0ac22712a47c36d13fd2af62b18abc949b29342b08a44a34b0cbc0bf91a48c1f183ca4754fd813611daa7cc0530379283e33c8677141d4c7638a931ca9cb1a24a7e47c78d121f1aa67c0db07d5532e06380db09812f869438be0a95327ec1b689b2a9430fcc0039312827f04fc5488513150d4efe9df8fd51ee5523e27786c8a60b4fec15452d1a60a586c5654acda5a2554420f496ba91e2b3428d896aa91f14842898974938f15ac4e3441b800e106aa2dc9ff06d2299aa29ca0106d229a2a24c9810a3a25a2a1cc67b2afd41ee83d836b06da27baa18c035004608e293ed28724fa0a9aa13c56f15614f76a138aeea78300d413f53b58ac2273227cd64f09f215cc2d051e588ea47929d8c4d10d914ea61e584f6a70f3c348095385879613ea8aed56b111d0cf61bd837d01b90ce619c833d06f645729bcc5872ae94dce977938ea6db0bdc191830ca6d31b0c27a53258b1a287298ec7190bc93e86369855d0b163e8298bc1e701b943b62c690eca62b0ee423847b98cfe1ee2984c4c515ad0f7e2b183dea60b146c2898968a5ef15b42af89dea5e30e4c22f434185fe0d849778340a5bf05ecaeb52dd89a2232c1e583bb25a717dc80952c9865e40aa963c36f216d212e2c1884aa577052ca2452b785f22f9c8ed81791de54ace39490f8a5430db4959528586d24aca935c43b0cd1440e8819386a4cf028c2c181b8a49b063c82052458cea4a9a921c5f724813a5e2c18e96a4731a5c34c80dca4531a5c97c849b232d3b3e6a18b9f02a2377a454c1ed11513af678684f4913f13e444f84d509a608c4115803698a3075c0a34c4f819203640fe4c4d8b0247dc27a84d51ab12ed66288bb5088611046264bb59d76112c6274b1f963e2ed4220844b164131466288ecf088e3af26accd59037548468268310a3df16247df433f8b02028c0dd817922da2f9c8f5822b067d47961158f0ca38b1574b0051bda256512a8d3c2a720ea0aaa8ced2ef2b8545ee91895c2a257077ca2d51038d8e52ca657c1871c6e47aa00dc01b195d18d600d8634a1f7006c9d44bf980362fe219dc01b06750cbe00d832ea1cf006caca50d780364c923e3c01b0f8d434e00d9430a1a3006c88150c580364a125e6c01b1799422600d95089f1b006c7c6501980364062141c01b0505416e00d93789e17006c785502b803640aa808c01b2021016600d8058a09b006c91c421d8036087280bc01b2b3901c600d8070850f006c143433f80360cfa809c01b29c9403e00d96368be7006c2f9500d80364c12802c01b25753fd600d900e9faf006caa04c8b8036322a7dec01b2a313ede00d95029f37006ca8a43d580360f527c1c01b29953d9e00d94f89ea7006c9ee4f518036514a50fc01b143d3d1e00d92d29e87006c96e4f398036499a79bc01b24893c9600d926a9e47006c8d34f21803646f278ec01b22553c6e00d90d29e23006c7b340dd80360372787c01b1ea500de00d80369e1b006c7a14f0780363d1a779cd5f23753b1e1a2952a9d4345ec2aa484b8036028c917890b2312403c0dd40c38ad60ebc06186b10d66212c9b44e99a3a24712730c5211cc13a5e051918903761084a1c4e958d16028c1554e83814606ea738c227224139be01894a09cc347448f24e5980a647aa70fc4a50b51386e34184350c6e19b42fb911a9bdf47549d786c31bdd37962bb8de49bdf15d421a86372bd215526f6c22723d537ae00d832f2b4200da6f2d1eb05f205f49d7903d23b651b26decd5f0d9135c694b8d5f8036439a5e8c26517a1356e3418fbc9ab3523c0de4d5586b606226a8c6eb07d5352e00d86852bc609d4399866d0d8a30b40384d3382064dca5d2d51702852c7e5d28b1e9a430e341d94d1d898a472a689c675194d342e7638e430c423b82682c4410a7533ee422955c913f227c1884cf386221b1c4654cf186221b1c27a4ce184b634721a8c36b06a1337e1d58c8299471a143354bb397660c42646c2df24b1320e28a88aa97671b1c9c34b4f8ae647ba536d4a9198923fe0ad8155190523e612c8d1291e73e9c29786bf270d23be97d8197164d238e17c920a919f044445648c389020f7245ac537087922b629b816e913f1b1c27c473b94da351206ac0a30d160ab2069c5051a5903460588072818719ec7eb406b8a261cec2b680d480d3)))) (q (q (ReplayFast.packedGroup 6 0x2652b5bca650aca297ab5ac6790cea27fa85ac26502ca42d2b59c67b0cfa27d2b41d68314055a064ab9681137537962b59692938f1a3c4e34c1382fa304c6f241e3a462482c0f18360a81b15aca0656b1ad6205740a98b44ad632d8c0aa8d02ad5f02740b656ad8bee49047ae8646877f0eac035424b877e2c7c0a6824a80d7521ca7a962f00d65432b55ccd71a8e052c6f154fba90e158c51d837329f555be0508036945f19e433a8a2e991f323cab78b38ad4f2e8c6f1815719ad5a962bf9094ad3f055c66a569dad12280ab4dc1d724ad57ceaf981fd0bc9196e2ff865aad33157c2b689d6ad2b17dca3c92610cdd5a4e51a969186e6297232dcd5f0cb6021465d568f865e154ab46cd59015203147ee568b87721a0c21984b92cd55a261b48a6aa7c305f42bb84d70876155a910c0db27c1188e2f4862324421812b29c6bf0d7a0ea27c4cc5f1df6112c7764da98bfa36a4a11465b9abe198c32d80cd1f1149fe36f872124fe2242b17ca3906e6298250bc5e90c0d281650b867b0cfa281297bc43b07510f961cf83e522c92ac6b1782a6942f285c33f8ab0920b594c569856313a922fe64a92f69173241445f88b89c0b1a0c8a98e050cd11c2638b870895f715c457d568589721a0c103568386da26eab40c1ed154959fe33b8675158959f606380a4a81719dca054abb8ad22aeab3dc2f91f3636a4b3d53eb8d9a4faab3dc6c528463e6aa90c4ad23a552d613f8e34a8ef126c3384f898bfa32ec7c4869aa84710cc8a952bd893a19b2929d5210aa5106e1f3839b0836192a8f6cb951bae054469d4e7387d217dc9294a0d8cf219dc33a8a0c9c1b146c2918ab69b470c4c118956499c74af469a4bc199da508c5e04cdda3da08cc362955a99b70db40468e0c976f14e45db4c8fa8ee055c0a88c8e98f73a946d18e731dfe33b4a5a8c7a91df23bc65e43bf99c6337466d4065a5460efc032556faade2d32b3cc2290f7159de7128e5104b22e8a846d5cd211a4c8a868d0d128d525de4bb859312fd45d61649174a6e7390c0aa8d149caf4dec65d4e35807e19aa709d03326e53816168827e8bb732ec2ed803f0bfa3e2265dc66b0cda021c6af4add84862b725b8cdf9178205446b448eb91d6395c5b8825b1c2523ae71a88eb1c0929b665d825b14d932ee65d814d1a3159d614c8364acd315c42d5524f86d6493ab33d0ab05f20ceab30c03d00760012b2ec0e903ed58e624b85e09e0f1b0c35f8f069b6f36dc5e443bf877e58e2b2dc3110d8e13dab2cc5051d99594e2b6855f13c10e260f3838922ed594608284c09dcf1a3c773564b8b1a496ab22c7a504c5500ea0186f293bb159c2b0856f13b9590e4c8856f1409144e2898a92ab4356842b78561132956864c78563141147fe8ff8a790ac626b297bc9af0ac62a12568d5a11505274697b8ad10ac6274282dc5630ac2270a526d23720b6404a523ca4714994a3e1b993c29fef0214040928e892312b433b8d8f0b7a4e943548491056e071c7fb56418a263a6274bce9726b50f8e9ad83ab07c532562b68c94a3ff15bc2b089b2849f1c3412750e79fae439c01b4aef95de158c4f14c958abe26ca185c233192a47fc18583bd079a3e6aa6dc563153926f6a6d89bcac7f08ac84450018a9a07848004bb397ca56741158bb2aaff55fc4fe563b9e8e2f5ab1cc3d10619248e49385171245406611983c9203131e61e08c78ac6f07b44fe5635879e4822b18c2df13f134ce06a8d331d290f0603292a307823ef2b13c6591dbd44ae0b38352a1cf05e489590e6ac373f8cae691b4ac2f096c73a4c8b9216322c1634c79862631e4032560d8ad24a7ab04c9f506d22972b03d0691e452ace2b68ab2ab8303c495d49d3828e48c4ae049c193a6270280cd2d720322f5c3628474a6e34dc455043d18d8e0f4295bd0ab256d030e28e80c2a79b1b749e6525b8db6496a967c0e1259d471628b91c4a24b03c4892560581e2581242ac0e910a90f561ea9515a5465452ab8d2a32ae139a69518e689aab077c6aa54078cea1932678c58119e1307632b8c1ca71715d49c5515b820a456a31cc07b0c71190e3658642a05b0cb4a03416780f6059a735ce6b0cd5308e031902c8d571aac611400f83be003aa2cc4a52c8920be0e6882ea21f00f488751cf8ca2473a5e6c085179904be024812ea0bf056c82f532981de5a9203ac1c700e90afe15f9328a01f5164807498b8d0a58c24b5c96b131544962409124ac0b071cb04476782b61d9a9d5c68527554346b1990d0a033325480c500da8b240327decfbd0625557eaaf8144ac0327dc1b48a5eabd324741b6892cabbf266c1b689eaabb72e9c4da55d993f20db44d855d794620dac4cd55d5923a0dac4a155d3936a0dac5324d7b9af629821ead2a307a9572e4fb836d135d57264d6836d13e9571e52e836b135950ce1dc8be8958350cc56055c59e4206da679d2a319e655ac1885423829a35a2563c2272846182a4e5c9cb0ac62b1a4efc55d0ad2277a1e8c3d11f35570e1b98fbaab4315b44d849bd937a2a0aacec3cb2b2f3c34b274067979e0dbc0338a849d2f0eac74b54c794ce0dac4db54c5a98a531aacac3c3113d545667988cb046e5452a81c17d2415440e296910285db0a74176524f8996164c9274c3d846e30f29dac26907ce3e6a55ed5030ade2af2559c56b123d) (q (ReplayFast.packedGroup 6 0x18847284c8594824e844f54aaf8db21bcc4358f4d134a2abcb1e4ab793de582c557c5f70f652916a4389b32ab2266a519d4412c5e4292510c27527b9285e13e900c93b317dc3418575134e275c21a938b28f2009431b8273006e469491c8f5329f9165682588730e7242948ef86a3287e0ddc0e9859501e63db24ebc0a1078e4b6a4e1c68d195926feb0195792029269e13a91b71c3637ba4cec99d0aba158c4cb499d944215a44ca495daa8a4a340c791f89247246c8ea88d78d1a54023d9d04b10da1f141c195fb0d1a0994920434f8f661a143008c852de2089c49186d311ae412c436886b0f8a3d3433a8f5b0d6e42dc64682652b8e0d3c4d38ab8923f0eac50b47b38c025bc41138923190a28343698f5b0de61ad44358875101e20fc3d989c3123e0db4aa6892e923f247c4ae899c8f675bc41138601141a321436986f310d6203c7ad85ed0d6a248c55c8a450f6615a448f895d9f5e26fa3d9ca0b12ba2adc706831b0f65270eb7c89c2928b09d4656869927b9248e642894513ae276434296f10dde089c33d86d320964d9c436886b108a3d343058c8d07561ca444d89232baa4ef4ae98f9d14c5276634286ef2de2089c33d8ab90ab643924ebcc852de2089c33d941b1572576c4eb85172bb1275e8258875107e4e942c695d8928b321433d96f1044e2abc55c8a330da619ec9b386f310da21ac4228f4d0c160ebc64693889247412c43a883f10d6203c3698923169e275c4ee89452269275e25693a51f4226862c689d6928b248c4d089d9128a0c6c4934c8d8d0a0be48dc8275258d32166428c8d2e2a19d48ff9708ae2b5bc4646822b0462321434286ef11ae4294346926b05fa52cab84d6f1044e1b4c9538f5b2b8e179cb8948d784620dbc46b9692991b5bc41138a0d190a572455c904b10da21149fb91ff044e5c243054c85991a5bc4118964d0456565cb7882310cf6089c369904b26ce21b42f388450c160ebc9fb8ab927120be413a88d7185a3212646d6f1146619ec113904b10da211430583ab17c928ce33d96f1044e1b4c825886d108a182c1d795cb14661124646571385f209d48ed96c1185a00cc0c34c8d991a5742b88c677254d5c3e52a929d14b15c3636b9640ae170bdc18857098756485ab3cc56f1571590e34786e2946719ec95349a193420dac519512b84ca44aaaccc2df2cf12ace559959912414c2e9e984ff26155746b21856b0ada263a46bc23311ad27064ee89c0a34b007c8d254238d02574282dc55d20b531962fe9422983b307463252b98cee4ae293ac6dd24e957c62be95c4a613145498454a1881652828d2c0cb23494b7694b92dca6db4db48484debae0a37aa315c1c90c55574606d95f0a1a7161cae843018602434ab83c2df0f715b0639995ef08793eb670385a894e700cc844494594e627645198fad12892ae6b609052938b257c4e2943715715536a1b8a06a7230b7caa647b3a09621cc3d4886d0f6a0b7cab49391231e098c349869504da221440087b293e30ebc30549ed93da56ac4f857058106021c2aa5703a52e1344809475381ce1d4ab80c6790cee27d2b1cd6390bc955e6346957895d714b4575555b97ae101caad54f38b02007c6ac4337a9e641dc19b4247848e38d2b7fc56724090f361e683bd1fad5bf620184070bb951be329946eadf719dc33c8a0aadf30db45054ea1886a246c2ba873322ca129406c8ea09cd709d4735498b9316015470556f79c3238e412b8e74ade710d448d91652d2e12649b553ab88425bca5edc87717ae2f6c7a3827327555bd62e991d8ade71a348ec56f18dde53fab77c6532725434617b90d09f3b162c7ce54378a3250da4d4ca0d254d269e4d489a6aa87550c70c5497818a525a1e0c31107824652b76ce372d1b5b9c6ac80532d19494636b9250a03b40745b9564d81820334175964cada33d4c20e402f805600bc26d53c98d0e4f2249cd6d112715bae81790c305510e6e1cd96e0a4bb532c8b14b83a4ba543a5bbce0317062ddab74d5bd2dd15b2633c96c8add35b5c3364caf85f20d946168caeadcf40f4a3656e58aee05ec39a563fa546227c1e583bb1cd358fc01b460f872a117a176c05305d90f56091872e87830f541e08e692a2a0c243074a5194a24a7a032c34500c929465289052adc71bd44a056e1acc60c42b6fc2df14055b7633b867514f929be329960e93b329bc1b589d8a76b30f432993b4adb72e4418488eaac2308a49f54e7387ce39ca846c251272e5842491c9230a464232575cf0f0bc92b6e5758adaadb31b0c33456d5878a43ca034c3af00d15b4e23a9564a11b146c4ec46178d0209448468616ada35b44291851712655b4649a851b14355b363678f569caf38dc72b56c985be48f2508c6790cee2842577c6790cee24ba4efc9df15dd5ae66ac96b928fd5b1e4dd836b14d55aee33a96ba9f073e0c67554ada95a1d8aa73d4e724dd5b163678a88a5ef4bdc01b5327829637e298fd31f264d2ac61398ab099ff0eac9524ca187962d3a5afc66b0cda17f421e4b2d965a32845af814d19fd5b0e1cd934ca5ef0cbc97b526b997602146af926b006d569681395a524455b0635893eaad7f17a43124a158cf228b24c8c9910ada158c50a4acb8a763cf42638acaad7b19d433c89f094a31b5436c8a50ad7719e451456b980aa5a324c8c9910abe) (ReplayFast.packedGroup 6 0x2f625f0c88529a64dda4dfc86d10d6208c7a689be848f4a1c1238be0910b11fc220888496ef0d6491d4b6f8ede1f6c282848d2cae4d0a5b3c04100e658740748db49693441cb734b3f828a051c00f80c51ee52cf65678ea296770b7c4964acf959e34bc27f8d2891f323e459d8b3d04ae2ddc2818b3e967b2dbc2818b3c9677380c12e825b1a1d2cae84e9697279e1a6a594cb4919022ca45b3815916752ca66408b291655305e16f89f697df305c6948d2b17de471c6934c1782a6305a5a0d5030b5523e670885031a2223e45a04ecf92764cac4aa46318c6234926e2d6b11d9d34fe28a962e8e7734fc39d4dc389425272405d5f92ce253d42f4880a982f371c60b8dc3238e3712a3cd5b912e1202e4059692a8ef09bc155429f853e0b925d1ce251d1a09745d1546584965a4aa1cc675261125e64bc950b02b6053c5a2513da27a54ca9e3ccbd258f4b1c5e053c58e4e3d529ded2e508794c2e1af82c927b94bde1c09510a58f053c0ad8b4ca55713dc27d86bf0e2e1c12946c0c523094a2ea9291649c232ddc708527399522d940a68d06a4b31c5c09e81bb03aa56fa90ac4990d3547e67868635081213d289bce3d091a3912383c6510e0d35e66fa8dff0d42373264dc2d72645301e1f292f69343301c6bc8c071816326a30dc58b134117d634485f5045a186a828d0512876145c34e8f9e9f8347e47e0929a95d71b6c89b49958af22baa4c9c9950b26264a8efd5090e412c3e5879204a34b19e4347928b2921435e24d90d6a2e7084c5f0515daa5e176a89dc6cd2871439613980369d2b242c16383ab0842520a06ace9501aa0eac1629163121542de6c78a74a0b748947e09436a02b17dc91c80dd28ee193a7f5d4df0e45232e2c0947d11953f5e217966a9f5f0f2c46544b58d06032421784b526d501a6366856b00d11b8636686750dc13e868ae93a69cdb1a3c94846e18dc21a3c2c6909693bb132c73649c193ba27027cec6cd1fd53816210915285cf10d47d292db1c0a00841734f6d8756387a55dd2390c8d27064e0905b15752abea328aae9d974b6c7e486369c3f1a0c21a8fa50966459436195b723aa07848b94e1ba47249026dec27314d109c61389272990b0274a7948d78d0a25948cb484f81420f1c31f46edac2a19bc34b95248c7b15ac543462d909e223c98545d58af6554c90a80dc84f31a0c21983b92cd5019603586ef190a09e464284b90dde0d14341806b0626019416ac583013e4f1a032c6ef00d60d1464292a90626019486381fb03f218041728683219a395c91c86592a0d019630086ef00d60d14642831300ca143c34185830bbe53e446b8e56857f160c04f93c480cb321403586ef00ca09e6b2683452d16368a032c06b0dde0194377834505ca32140358601255209e425c82bf03f207ecb13923905a90afe64286ef068a09e425c806b0c02177c18985870d06160ca7c95751cad09e6642868300d60afc13c85d91ec50afe64286830baa01aa13ccc8525521bbc1a282e50d0601ac2c186012d163d8c18985c71c6e53e411c8e572abe357cb3d937b219a18dc26d8dbd0dda18b431e861f04f24f741c08e7f1bae3b6469d8ee31c8e3b2c75a80ef0906141415f45d58baa3d8a706c68319d619a48a9809921f534ce3618d5f02f656da642c68300d61bbc4644ab79a6648ba557ca850aba2a1a466c9230d862332534c57714a353b46f54a458b064a8caca44bb89763f52519c64f07f6191a518c683085e1264b3543e587ce0f9250bcf0d1b79269632c83e9082d248e21a94e2919b160c21a891b275e060470f47b3942e3f5a1aac2f106a91d7675186a11e511656369925887a3100c20684f2877f19f4b08406b8dde3b1c035434f8dde3b1a035c3bf0bee1bbc1a78683209621b443588231e9a01ac1e8872914621c6c89d855b248a4e24ae98a4506d6298c26389be87a31eccaeb87110e1e28c403583bf069e0f4439f875d1af60dac2c989b287a316b4825886b1e9a0dcc53188cd11a21654a7a83d10d1a28ca1e8c683224e0cd46ba83d108ea565a2cad04b10da208c21f84c70b2a1a3438e94bb00491ece03586d3077e17dc1a789230f66298c52889a4946301ac1df85f7069e180483d89230f665af495394fb0eba1cfa491ca3100d7412c4358f4d077e17dc377834f1236248c34684d1214a01acb1783ab274e3e9425c966c94a319d495543bf8dde0d3c3418a51077e1ca47b88a6905f246dc13a8a21244243fc33682c908ce578a534c3bf069e2944377872926de3dc42ad8ab70da61bcc4358f4d10e621345348aae956f575c92243bf8dde3b1c36986f310d63d34439884d156e0efc534cc852c7a4f0c1b58a68877f2adc1a78a51077e2abe36986f310e621341a78c85155e429433a868f29b6414a642d6432bf12ade1a78a51077e28c636986f310da1b3451d8a31133619d43ad43bf9eaa1bbc3418ea10d8647542c385c10b8e1cfc7d291f7077d294637786d30de621cc426834f156e1ca484a855b190a386c1a786ef156e1ca484a855b2d4a19d45284c85abbe491255bce0d0dde1b4c379886d108a180432c834f2d6a32147638ab69c37590ca244ab785ca1bcc4358f4d20f60e0482994fb156e0b7c7464e0d869e15ec37786832de61b0c2fe85ff23aa161c39f836f097222647d283ab078e403c0354def9dea))) (q (ReplayFast.packedGroup 6 0x1a8472480f516ea214c6aac61f2d2d02e672294a11aaa38fc05c8c2501f2444a05cce452942355471f80b916ea03fc889d4ad1c6102e66aa8e3f0172037ca568e31020636c465a8157032e444c9aa54ad856e0ac49eed3dd1c9135568308e41090652b43fd87e90e9a355471880f9020630946d88443296f4cd465a4d55a0c2390415a82b11c7238bca5b8c251aaa38ec1f8950507e62dd26aad377221a14dc29c818d1aaa35faa5bc2d901ea541c8308e4107e2109c71d54ada0c2390406f84b1088252aea498e3aa94343c461280f91c62418472086a11c92391c3179696a1e341847208e450906037c03c90f11a2a017c0e887570ec21fe43e684b1087e112c2218e3b1c7e174c29b859b0a0252461f78e42a1e341847208e450906037c06480c7018243c46d880fd2d962dd4718805d292240d681a92ef1afd524e1f88e46a923418472080df0ff212c4a82844b29070fc471d547d96ea00ec02e8e3100f24184720848301be031c221875309620a0414287f916da38bc81a82b924c235fc1ad8e38a1e301e48308e411c8a120c878807500ba2dd4a31c3ff1c8d43c68308e4101be1d043fc84b1089638ec1f78e4307e62dd401d90f0a80b017c68a53cf8e3a38e29d7c6a11c6141ce0859072a0c3037c07d8101184a2dd401d93af00e604146d890610e8e1e649d781051b6203ec61280df279e32d29f4c28527bb199471753cf832e07c29d7c10116ea041485a8db0a75b390c9c9c40d1c8d4c5e5ba8db1243b4d5485ac157196941860e081c31f8f35fc557d2ef1a2918f6366867510cd180e3c980eb0b6a07da274c63d28c613a44668aae89d32abc301863d2d6e10d4341871106e642d434684e90cda161c1328fc720c257ea301c60328c618f4341921ca6170d0c73f521da9122322826c4351c050b1e05192db02f610d4345891b1aea19b436186c50d7a09bcadb82c7209a05b21b1c17d04ea0d8a0bdc17b09b256da301ca370aca28f206ac6050c06089c06a463daa6a18f453d50d58cae4e4a6dec685055a435404e8dbca16b1b7c38883730e42223c3e295fb216a41026adc7291ab548463738704a19f313c8348bf9219e048278dd3cf12a90b1e2c182c71e3615428a0c23313150d8e1b193ac913f160444f4f5397ce0be40bc95372cea29ca645c68b1ea60afc6454ccf83da333a897c55d2439428e3669598a0cb16242ae887f248e20a40f494aaa0a328848dc82d7256d277628c89dc9f8303a47fc4fa79dca596469e4f89aa1a0194b384f7b9d663aac27f8eb09deb0be49ee4ef185f24c2a47cce5b1d3a096c5dc48dd91f223aa39dc73b11b92ce601d804316713bb62c690509dd71534ad64e93871e111c82c94b701213a2624b93169cd714cc9a084b929cd394603e914090f7555c43d4e4d9ef6428a712c5370b4128be51790969b2715142d04cd18cf25242383c6e70e0d262e34485f107a609d48798e6b0c6e262a667c51f1f81330611996f0996f0964b5f4cb186de55b2643c67d2921316ea6e912e84071954101472b85be27fa101c20309a6135426886c70d861afc7d3909d040214c438292ab0e2a31342fd843d0cde09f49084203a9a24a8c101460dabce16942ee43d5acc201ca195cacf1d250c9e0a8961c841703b40748ddc8097018c03f8487203500e60258e4d27d200e41058413190e32c41938257196d082e02593e91c9a013c2098f73190e0314195820b0d862e92105c04b08264fa47268c8706560c7c36485f71c9a012c2098c8727d20cac18f86c90c1a3bc432c404b80963bb48178c5f008e00e49f48e4d03d24ebcb55840f064e3bec7c48e5100c20acc1fe92ef1dea41946c9404b8812102c9d74039807201442058f7301fe3a3201cc04b0e5603fc8618f730072082c20893ae84173bdc0ac8cd28073330472693e9190e0c9c65b8cb10416018401c902f275e0ffc1ea800519a2471c66a43d582b2316c03c844b07aa1d3c99a4cc19dd60564667472b80963a240ac8cc08097104c02590c31d19012e2098e25081e104c77d83fd08261024726840f27d240bc07881e91dda3bd462f8f8900960e3403c8cd72d56065c99a8327217a1d2c72881230e554fa67268ef10689393672694049de34fa477894059d6205646654ef1a7d239362098eb4996f39340ac8cb69c47394471282571d1932c6711815919610b1638c82ab055a0b149c143d58faa3bac7788d21071a0f529f4c1e9068648643818b3f2d554f3e4dc81ed154548661a18c87167e350c90c8cd49a8705640ae8b30990f321c0a5815319a9321e64381591a854ebe77f815919ad4ce6a5092c0a44b1c54172907f11060aaa883c58123ee532462384d52d7111de040808708ed2e4e02b83c926f52d4e5c9853916a52dae0a9815516d53e8681e937a9d43145c9f44e118cea52b20c0c181119938362ba86831d425bca491d1db0d8a1cca0c0c5770d0610d449193af03021b0c2e08e0c9c074464a11926090d3089ca7f43db878a43cc2f893d70d0e459488c91d9019212cc518847300a64ce2008c4c50db615942c68511274e3e84a6b888f112222544028813107e489428385b9009221a41ed80109a5314442c68565098a4e9ca6b888f112a201441f94932531349e36794049a230f24a8a44518d9a19fc42287b510362da422882929a1f08cc55b4c818a5a) (q (ReplayFast.packedGroup 6 0x1b040628ba52265011600186c50d82032406280fd16ea01145d2927926e501161998e3b018203240638f391c6203147918c2501fa2dd48308e41008a10fc2218e3f07323bac6bf82170a9621c210bc003018e0304140828b050a3804717821700ae3d4413f4045a6aa1d0c3a68003018e41b40228281050a3804717821705f209fa199c0c9018e03147918c2501fa2dd48308e4106ce35fc19991590a97065465a4333818a031c06490611c8203f45ba80c11e7238c400186c50d822e949b986a1066639221b3c0c5018e03247918c2520c2390422580c11e7238c407e8b7502222144836874b1a421f3c2e48f9512260ac629b82b08223000c36286c10d8e031c140828502210ac69bb8e3e8223088c717401b96ea4d54004c2b11849000e2138c2520c2390407c8e3127ba418472088311c7a12042138c250ff638ec02a858f1c8604445ba80f71b6203e4718800906ce445400195050a96006c71c454b82ba01740e293290c050d9e8308e41084e30943fd8e3b00aa163c721811116ea03dc6d8815d0b6a002406f87470f32391c00d83671c71006e06480c50182432c87f92932116152c00d48318ff638ec0888427184a03e41f895068ff7163c721811116ea109c61280f71b6205748308e410b6a03e47188009075611345b3874910021a844428e491c7e0e7c8b0862f083d109e0888b750b1e390c44390171c7620c406080c90012031c3fd8db11e7238c40888b7520c239049aa906d0e820a143e78e2f0d42392433284271c7d405e41880c10192002406387fb1b623ce4718811116ea405c836828105160a147008e2f00ae4dec3089504a0b311fc71f501782222dd42c78d219c86221e0ad8cb4906310fc00490611c82110c71f844b1c760e64af385490182032406387fb1b623ce4718811116ea54148c08b6c8ff704445ba803b0b1e390c00490611c8216d488a815d0e861d1c3a6879925fa35fc3fd8e3b296e10fc22188868ff704445ba858f1c8600ec88a87430e9a4184720844b296d044608887e9a8c638f2088c0f5184a03f46d8858f1c8600248308e4101be1fa471d87fb087e110c71f83992bce3bac29b8d7f03220704418816f0212044483b8d14906316d43bf90fc8ff7418472080fd1b6203d4612858f1c861fec89247e981fa36c407a8c2520c2390422591250ffa1f54ac58cb48b1f00241448e3d0fd230942c78d211c764184720844b10613486204858e906303f46d890611c82120406f92690b5a12c43fdc7fb0e9a52da2c7c7e9051238f400480c9033e49e46d8419f984a2dd48308e410902143c06f81e9243a163c3a787970ffa067c71d883109624bf421f84431afe221eaf58e3e9063418472080df0b5a3e54a5b84431c7e15346bf8191038207c20cfd3550e861f4c3a087db0076112c8ac917d26fa4cd4690819d033e19e468e47e980120a2407a80f70b1e113471d8753880e391a226c0f71b6203e471880f516ea41847208e3d0902018c06f80411c6601cc30f87410e8a1f3c3508e49223638e40e296a3084e1134717458f9b6242d45ba42b181f2541a144c3fb1c8d02e62d69268801341847208e45001216cc2d78db11c8603f40818b751c6202e471e83fb2a0902e606280c7019241847208e450b6636c47918c2501fa2dd40818e310b5e390c05c844b1c76101ca8240b9817238fc06280c70192418472085b31b623c8c61281031c620a2414291128513031406380c920c239042d98db11e46309407e8b75007601740818e310b5e390c24180df10a21d3c3ef950505ba22342c7937d080e38ea05cd0611c8216cc6d881031c62031406380c91e46309407e8b7509060e4c22182df18121d3c3a587df0f9e56442c48424801341847208e45017238f40048c25051236c407e810316ea38c401d82b11c7e51f416d8752856303f45ba81031c62221c8308e410906037c15884b10ff61d349f488508563040c71880fd16ea01e403190611c82120c06f80c9018a10fc22586651c7638bc97982b10fd2408c3d8875925ce073468a8d7f022e050a3f4c28505620e6413592330412380480b84d923025412144c07900c64184720848301be071c144807520361fe490e84b116ea112c71d844f8816391a144c88720c23904241828916ea03fc71882b5056238e4717844f0ffa1fec3ef87e90cca38fc1c984432b22416421285051afe14dc68a835b0315113e8308e4101be12c4221844d8cca38fa144c1c7110e1a348308e410906037c0648b0b007648743a787fd106212c421f8443089a113c2258e3f1c764bcc33285371c5e0aec2cd86dd11160a240ce808ea43b1d1490e48879c92221c71880ff0206018c34a9316a94314dc97953179b6201e48308e4100ea1d0498b4887a0c21a847204009817238f472290611c8203e47188009110e4f763508e48910f38fc07a8b7520c2390472293dd110e38ea9eec8850ff635563f48426910f38fc07b8db1038e03e471880f516ea418472093dd1c5e0ac46aa8886a7bb015407c80f516da0a649bd86112a0d002607b8db1038e03e4718806320c2390424180df00121d1461a91138d424f72429c6651c91002607b8db1038e03e4718806320c2390424180df0d42391c72486651c5e30d400487df10a5002607b8db101ea2dd4004838d222a38ec2038e4290a7418472080f91c62) (ReplayFast.packedGroup 6 0x152e2028b748a4f10fc2329059096111be2008e4286ff38bc9678e3086e30724007876f0efe1d5c801924b055e0dc418a834706fe38e2226c1c3214e140c00a8792884f101471d4367880a39021abd35501c2455a19bd08711050cce15780dc865b2dd400793552a0e38748128c248273129406e40158fb61dbc1ee801502710b6ea498e3c856314044b8427f838e003c3ff82238f325972110c2891c79085eb0e8441071e346c3a14111ac4a149a07cce3d01ef0fdc72340b98a0642bc9aa400f8172003c05f40f5a79e392205fce41008b1044723400f800602fc0078db103fa0114817800f1b62075c68a832d16e902fe0078db1000632d407a8b75029a34540eb8205008a003c6d88cb501ea2dd40ad8e430366000c2ec871b017e38ec02a906f08de0a845b640bf808a003c6d881ad1afe32d407a8b7502b6390c2e48e450bb216b405f8e3f0a722f8205fc00f1b6201140d9871b01ea2dd40768cb5035a35fc086818d017e38f4240806308d219845a48e2f16da3ffc8a18e3881eb40bc02240bf808a40bc65a8b7502b60a2472140458006011471d888116ea391c2038d20808b011405ccb75196a003c6d8814d1a2a024e0eb8fd1028d011661280451c8d02469d98d14808b104c1ff8e43238e38f2007c00f1a2a052c65a400fa5de42d45ba8003196a05640078e428037000c007d14f081238ec6bf8cb5031e41dc722840f07fa390489b80f10b660a2c004d02f1849000e0628003001e109c61280f50122109c61280f516ea03e471880091c8a003c6d890611c82037c0228e2f00360a645b64045838e16cc241937f0f3207da00dc427184a03d45ba805d01f238c40048e45001e36c40e390611c8216cc24180030d8a1b0436380df018e088413f822306ae35fc71c807b0f41003e0048e450006032406280c71e46040c6128e31196a006c3c1800f05020a140888e2f1afe0734110827f032a043487b400f80361d3c06280c701923c8c61280fd16ea00ec00790611c82037c8be8c09012638ec71f843f25e5006e65a80c5018e03247918c2501fa2dd4001874526aa053405c400f8a6e003c00d8d7f008a152c61240458a6e006c6bf800f01ee085c6d8401b8006003c0c6928c801f418472080091c8a120c00180df001e309400d8db101fa040c5ba8e310562011468a80bf2bda0ccc6bf40bf8076017403c87850ea202fc16d808e8667040c71880fd16ea0444438832d829a32d2158c0091c8a000c0e681d103a635fc68a8e39065a48c205ccd15008b04649d9401b801e30948308e4100123914241800301be03140f485b3038e011471c801b1a2a0a2c71d82b10b361f343cd81f32266054c05c42b1801239142828501292238f2145c44b29724432022c0091c8a4184720800f184a0114b024091866644ca022c0091c8a071c8308e410b6601e424180df0f261e6c40084b10e3a110c7248e3f0cca0aec878875700c638f2007d0611c82002472284830006037c06280f501f203dc5ba8e311b620174007801b1c720ad4b0290350f25006e08c8de8801f418472080091c8a03dc6d885b301ea2dd406f8d152266429c3cb87930e8a2dbc5b3801b290638f2004c003008a36c41b380091c7602445ba828b008255cc0228db1001e35fc10bc18f1969003e0048e3b20c20114048828b16ea2d9c3a087cf001e000c72080c5023a061c9a882b08123003c0228db10006031407a8c250122002471d90611c8203d4612800f000601146d88367221a1d2c3bf8217205a33e48658d15119e35fa10bd0611c8203d461280091c7644343a88799001e000c0228db106ce1b1436080df018a26c40f88ba5066e345404cc1331335003e0048e3b000601146d8836720c2390406f818d001e35fc04c80ff01ea38c46129295008e112c8868fd50ea21e643508e491c9a38e415a88d503ea22242da84811c86067e1fe8e3c813306340048e3b000601146d8836716ea0a2c0209572801f06340048e3b000601146d883670d8a1b0436390611c82037c063800f16ea0a2c02e8b6722b21d1461280f9089a025c04c8e3104464b8c7178e3f08fe30d2007c18d001238ec00180451b620d9c36286c120c2390406f80c501fe03d47188c25008e112c88681110ea21e643508e491c9a38e415a81f509562e94a02888c801300245ba800f017310247214091832246146bf400f80122dd407a8c25008a36c40cf800916ea02e48308e41001e01146d8800306ce442c3ca874d0b6a00245ba80f5184a03fc71880df230e024410b8443073238fa1b3c1c5038638e48168d14817303d461280431969003e0228db100061b1436080c502a62e9468a4009808a36c48308e4100da0a2c1b38d150386003c72185b5017238f41f8801b0e8e1e648758009033f065c65a40b98a06215202cd08f1afd003e0228db106ce34540e1806d0516017400190611c82037c1f78e3d0902067c07c8e310b1e1d1461a8e2f0442003c03f807b1c7e35fc08e8058801f000c03680451b620fbc71e819f01f238c402e83671a2a070c8308e410902037c145858f0e8a30d471782210d8e02e471c82411c92516408e800e8b1f037c039803d196902e603680451b620fbc71e819f01f238c48308e4109020d9c68a81c3051601749948793017259721b3c003018a0cce08c82f702910a2e02280030d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108465a9011041246349c6846b27f62dd402c8e3b2de203ac27189d51c621a148fd92768413068c001811d184a068472284611c86021c21081ad29da36c40e380b503962dd4074805883970abc0269551006e0a0413782091aea38bc13594eb091902d62d88cb5001e0e2c1cc839f1c7638f427184ff0169068e001811d184a068472284610926390c65a800f2b0e4bd42e9843d035a38ec71e838b139236c20d0c4610a9a07847758033004617f47ee80a90d0a46ec2e0903a823b390c65a8089008604746d880e3032e0d344388e45034235fc2a685a51c76138c0d18d15257616b448941a3ab1a464c48941a1823a36c41a68e45196a065c4388e43021a070414281e5030e1da484d84271c761e542d287811159061e3cb8240823b390c0438cb5001e09545ba80e126aa04746bf819520be072c43882871c75047612a842104ce39142a68f6b084209541338e450a9a2dd4721811d1c7a12740708cb51c8221c40c681a1034656347bc83e11a290476210825504ce39140ed800316ea021c2258d7f0a9a166c438818d1e92061c08e90ce8b371734489444b873e32d40ca883284ab09541fc825507e638ec24d80891c8632d47208871089606340ca8d7f03aa3df468a859b1c8a4b8c2a696850b4d166e07384830a0220ba12ac04504a90e569a38f912689095671e8e43196a003c720887101ce06340ca81a1034635fc7be8d1507c2095472285af07290f8600785ad072a39142a685cf26a2170c01990952b590e56281848116de1fe440b84b12e2214a21a6c42104ce32d4721800f01c6071c0cb85b110e207cc20287971c761f7c9a281f084cf2dd4070805881eb12842e9843f196a16ac3d081e103b6079c3ca87930f3635fc6d88e390e9a20040c7834d2272390471786650962121472440599c8638fc0438cb516ea00f402e800f000603d472085af090601cc3a087470e921f6c3b7881d10024d1c2588d15087e09841338e3b09c64d142928e3d0ba614dc8fb805901ba0abc2cc8629121e1d5a130c7db1c7e126c24f8e3d1c9213fc347826084cf390c07a8e410b5e2dd4241800f196a00f40398749100212c421f92f30a6e2dd47218e41196a003c01e80730e8220b43ed85af0906524c71e84ff11860f842cd839503a62baa02cccb503ae077402c8db081eb2dd4001849301ea130465a803d001e000c21f8461184a0d5c0c68197032a36c47848d7e81eb12e45ba88850806541c70e83ed05da38f461280f504ce35fa442ce43196a00f40078e3b00e61d043ed934501f121c665a8871196a010c007888516ea41c49aa4885889e2212443c3f31c7922167208e3b221a1d3c3b4800f196a010c0948cb510e3042c0868fc69067021c65a8043001e4d541ab843f0ba63bac29b81cb1afd20c60018465010e0e646d19280905f01e465a800f0006042c0e890092a4e0abc3b88bf90e9a4cd46d841cb996a065408687410e861dfc3a681cb02dd123e65a8d7f032a2dd4070800f000638ec8ac905f1c82390c249837f8bae13020e5ccb5032a000c0e681cb1c8a38e424e8f431e4a0dfa22dc45b081e2dd222dc45b1c7a32d4007800301d2123c3a087470f3220bc0c68197184a561c9c6854d1c8a2dbc68a81dd231648c48088275283d20be24980030982003c2d685c503e6071c722448f81d232d401e800f00e5116e65a800f081e2dd401e80e9206238f42078b7501d232d401e8d7f0382063c28784a70842003c0f9840100e6423c71d87410e8a511c3ed876f04824bac8918d1503ca44da213ccb5031e04340078e4308b644042138b74869b32d421f8461266a3092120c0032022124c65a878321d20904718888305920d32120ccb5021a07043c1816f0a6e000c808848d1c92003c07781f3105e390c12083f51c7909060e0807b00c6123c120482f8b5a124c2d885a31c89123600782cb028238c222dccb50382427c72080e920be38ec2d28537211d0a160e08cb5021a34541428b7501d2443c82f87831c7605bc143c5370b490a1668a8cb5021a003c2028e3b22021d943b7930103e30fe471e414181de07c207ac4930b5a021c65a8003008620bc6d885d703aa2fe415780f50162074c0e88e391a2a0b3c1438f25022e38bc718828508b6023c0c68185067a050222dce2f1c861d3c3a587df0f564d1471d83990b4a116c8fb93232466598c70040f59c8601e42498087091a039471880711e4a03d2246c4ff091a018c80d88330fbe14dc9a285a51c7520be03c848d00c632d40078003038e038c0cb8ff903e60abc3cb90112016077468a85052a4d099e65a804300f2123403185ad001e04340e681950ffe390c2eb8db101c64bf48c38ff90f2a0a04157878102de43a429b834704ce407c9e08e2e8fff32d4086848d001e13fc41785370b4a38ec3fdd345291644023e6c505155d18a6a4986288f4332d400781e503b6078468a8db11afe063c8534629851218a23c2d61d210622123a8c4a10f1118a665a86291a2a042c71d8e411c86003ca31863396ea58743a18fed025918a63a881d72176075c71d8e410b5a003c5ba961d0e92107c40088851c7e56f4319862917491d4671d8e411c8632d427180490bbe12840f287510afa06dc2d585370a9a383c71f47519b6238ec7218cb509c632d400792ef1242063c6bf4603808244522c7d03103e5) (ReplayFast.packedGroup 6 0x3c421f8cb5001e12742168e450122071c2d981f3096206340c787f91afe2dbc9ea8d1480df00246d880591c76003c0378e4101e202ac23e849b093a127c71e8e45012239240e385b303e606348c68b750d1e38ca055c0ab001236c400b8cb501c238f42e992e30a6e0ff46bf908f16e90386055801701c22dd4aa880f90b8e16fc90340f981c22dd48c6818d009a01bc720848100c602ac0048db101e232d44898d7f036e04342bb85a303ce38e47ff8e2f0cca49c49d78e4881c302ac0048db1196a03842d6891310f235fa070c00f00de390402c8e3b2c3a1d1c3cc848100c602ac0048db101e2021c65a80030f42037415780e10f1235fa070c07b0382063c7e040ab801236c40378e4101e2016471d8cb5001e000c5858e450906071c2d9809103e606340c7819b033246340558d7f16ea587413f84b10e82563c3ed8f4d01c238f45b787871a2a4f0c8c58cb12461038614480168123016471d8017001e1e5c3a2961d16ea067c3c9800f00b238ec3cb87452c3a2dd43ef8e45001236c400b937d0f9a2dbc00dc01b1a2901be0048db1002e0fd422d4009802e000c0708c250012124c230837e8013005c7208221001e016471d800916ea58743a087db0e8a03b402e80170f0e024468a806f03ae35fc03d80f9039a391424e927881f31204043800320360abc06e849f0d223922048c481002e024400780591c7600245ba961d0e821dbc3a280ed00ba000c9a18e450b92244c1418d7f055e01ec0e4901a812332d4084810b0121002600480e1802e016465a80e11afe0654438840f16ea38ec024800f06ae10fc24740e180f2005c65a800f00de345408581371c8a074407c8ff5055e03dc71e91370a0a4024070811196ea104c72340f9802e01bc68a81371c8a074465a810b00be01e402c8e3b001e000c720887101ce063407c84831c7a126c5fc83fd07f60abc7f2832c81f3120403ad3430a0a1de43f2912280b3005c65a800f106230941f78e3d00b2390443880e7032e06546d88d7f08122dd41ea874100de34545b781371c8901be08b93b280b3100400bc05900ea005c1f98e3a802f03e40c68075073e126c02c80171afe01bc72281cd196a043408e8c251c86003c88087650ede1dfc9a3816f1a2a14dc21e84611c823fbc0c340f980ea04746128059009a01bc72280171afe390c65a800f0006029c2308465222e390471d85af09c603e4292852b0a021bbc3148d150c263ddc0c78db081f332d4086800f1032205c7f6876f22024d1c0c781a080eb04746128059009a01bc7228e43196a000c71e84ff00ea029c21f846108ca390471d937d2c3e562a03ac06f1c8a390c71e8cb5002e35fc086811d184a003c0c687fb106238ea02cc06f1c8a005c6bf811d184a390c210800316ea01640bb80eb1c8238c4249846101ee0bb471e8075031a58843ff407589fe32d4007846b2de238ec2718111268901be65a80171afe043408e8c251c86000c037846108ca390471d80750146068c5ba80ed01f21d9a0d1c06f023a30942328e3b08c2390421f8e43196a518c71e958b0fa21f543ed87fd2b2644940d0cd15030f3f7c6d840f9831e3da46d84075996a390c08e8c2500de119471d84e300921184720843f002e35fc086800f000601d4052818d22021db43ec83b70c0245fc1894075996a390c007804d0c6501be24e8cb5002e35fc086811d184a390c007800300de38ec03a80ab015255440c6802316ea440482f843d0eca02c429b911080eb32d40378e3b0092127400b8d7f021a01ec08e8c25001e000c140807500460134029843d16ea380429b805d211e36c414182af04de38bc106826b0f5e1d14397961d071a03e4720407580de38ec65a80171afe043408e8c251c86003c00180a7031a44043b281871b6206cc03a4187996a390c00b8d7f021a003c880876903823fbc720818703ca0a1203ac685031a152424e8d7f010e000c0db92070506076c2e7826f1c5e44e471c8f1d24a62d7a037c11d1062309200bc0751c8a15340f08017031a54ac0c4401780de3904721811d184a01d4722849d0a9a4bd471d8cb509c601240f08003010e037400781a11a2a042c88087650eda1eac3ed87d92b2638f42e9843f0766005c0d19567035a36c42da95c083470abc1a3827b04da38ba0d0c0751c8a07842a6849d010e000c08b818b22aa0cf4a2f40b58faa1ff4892407580de390408e8c251c86108465a800f0b5e05dc0d081a3035a36c40e380b501e207cc3cb879320164d1c68a81dd022e01d471d846504c2021c00181cb01b901d607885af001e071c0f987970ed21e4c0438421196a000c84d800b001a098419980748347068408e8c25084201bc72081771c8616bc2c38cb5231a119471d911709c6273c2ef8f7d1a2a0e543f441a1823a3094210806f1c8205dc0268e430b5e120c0438cb5001e000c0c6918d087e119471d804909c6068425887fd0fbe402c3ea87e7268a4d1c1d983b70a5638f468a838b00d6126c8c58d511ece0ce20d0c06f1c820474612818d01e632ac718417796ea03b402c406f823a3094210800308c20684722806f031a46349c68b7500b203a46d886850b963c22037c1a30a9e000c08e8c25034239142308e43041205dc0ea918d08d636c45ba806f1c7508260d1854723ee000c08e8c250342391423084931c86)) (q (ReplayFast.packedGroup 6 0x140c000820d0031006e0e48cb5021638f40058db1001238fc00d877120161e04025816f055e14e472281db1e46129472482b7057a38c414b8e2e8037072465a810b001238fc71e848700c6002c6d8807f001e549c9a185031c8a390c0ed840916ea00f403983710e81002e00580451c8216cc07880091c7e122465a800f003638f40268e3b00920e3c220878509622dd43fe83fd0faa5624721404d85b6006e0228059184a002c72085b301e2071c0048e3f001e000c1c9801b1c761d4c72184ff11861f843ef87990ffa0444885401b801238fc1c9800b008a39042d980f10912003c220878509622dd43fe801b0fbe230a022c00b038e002471f8cb5001e011471d8049009a01bc20783f516ea38f407480730e8a012a037ce43001238fc03f80451c76002c24481c7009a02445ba8cb509c60e3c00783f920c638f200dc00b09fe1f34282801b1c850136026800b01ee38f427f93ac809b02cc0268b75196a011471d8049001238fc0058489001e01cc3a087470fb620748918e3d07ea390c2d8923e809b002471f80451c760e3c0058cb5001e0fe42078e3d1392390a022c045009a35fc041806f03ba152c0048e3f001612240e38cb5001e000c02e803d01d201cc3a087470fb61f3c05b8799055e07cc06e84951c7a0e4cac88589085501be0058cb5001e34542028b75007a03a4039874116de02d2026c00b001238fc65a8539211e152a022ccb5031a065c2358c248017002471f800b090e11fc71e8e41008a0fb471d40459c8a01bc0048e3f001611fc720848b1c92390c65a804516ea00f488a87470f321d0c3e987410f5602ec23e800309c60e3c1d9843f088e108c612908f010235fc0f090fb01ba01c4717848d1c62063491993fb1c0101160048e3f0016121c71e847f01f1002e0558e49008a38e40e2806f1c8639140048e3f00fe32d4001800b16ea00f40749115023a1d0c3a382b505761d343cc8e3121f6041c3d081e1184a16d46bf82971c82063c82f839d1c75002e0558e49008a38e4722800301c2002c02682b5057638c487d916f196a39140558e490006011471c80e10016013415d90fb03c235fc0c7810d03ca34540e2806f1c86003c72085b51fde11344438e3a801701bc72180091c7e32d402f800b00c6345471e80bf1c820fcc71d84e3088203d205fc06303e101360558e49008a38e40e2806f1c86002471f807f196a003c001901b0eb21d5c3ea874d0f26041c612804d017e0634053843f03ee16d472083f9080a38f4ac58e3a817f07140048e3f00fe1d5c3c9800f221602fa083c1c5196a003c0cb80592336050414081071c6102ae0228e39038a01bc72180091c7e01fc65a82c3015638ec08b8c250086038c02c854b023b017408e4117808a38e416181c500de390c0048e3f00fe32d408b8b7500ba00f4074811d9fca445208bc0ab1c76011471c82c300de390c1f98e3d00c60d9c0e280091c7e01fc007800301e216d4afb8ff9100204460c68527234502ae0228e39058607140378e43001238fc03f8cb509c602445ba80ab00be002c0318d151c7a03d422080f987f2390207ac0091c7e0e3c65a8049001e0ecc3e887d70f9e1dac212812b0a6e06340c793d51afd02ae0048e3f00fe01bc72180451c720714161809116ea02ac070c0f1017d02ae0048e3f00fe0714161809116ea0e3c65a84e30092003c80d875923521da43ea90230f260ecc21f8447184a01348c69551031a0a040a091011c62004c9388ff31c5d024602e80e91fca180a022c06f1c8639140048e3f196a000c0f38091092e3cdc71780ab1c760124271838f008a2dd402e80e90c061d043a187450f9e1f4c1d98447184a020478e8e491ca24edc0e081c30a6e35fc68a818b022e0cf48aa4045808a0242055c0910156152a05ac3ed1c7902ae0748cb5007a39140f380030122125c79b8e2f00de390c88a87430e9a02ac6128197011e4b3c14091751c6102ae3a18fed0e821eac65a803d03ce000c24b8f371c5e003c040839d08d63c74140818d1c923fcc0098128812301bc7218e45001238fc65a800f0006390402c80f10b6a30940408f1d1c9202445ba803d0f0a445471d87410e921a8402a87ab100238c429380a924e20bb41408e2f1c0208347f9409180b230940378e431c8239140048e3f196a024471e844f1c76110405a84412b15024600180811e3a39240f384a101ba0b249d7406f802e391202cccb5032e21c200bc753002e1d4c71d80091c7e003c2d685c51c821e140884017a72638ec0048e3f001e3904723841316ea58743a087cf1c4a4dda004ccb5002e00246d8806f184a065c43883f500de30940048db1196a065c43880591c76012400b800f08b610fc207835716e901be03784611c8200246d880ab1c8a16cc24180911c7a03c421f801709620ff413f8b748157024471e80091b6201bc2308e4101e2005c65a80ab07fa35fc5ba908f0a6e420407a40ab83c21d42048c0091b6201bc2308e41196a016471d800f01c235fc03d810d0382063c07c80910156021c00182af01ba079c71c82c310a60aea07cc48100c603c4024877281c30244037846908ce005c38d85c71225024603784611c82016471d8481001236c4078843f196a003c7228091038e16cc0f984b1031e1ff46bf87df0f9a4df2055c06f08c2390424080091b62) (q (ReplayFast.packedGroup 6 0x15a453e8337107650dc4a440f186fe29fc1c6836b0ad20ecc28880f1072a20eca1b88a28767307453a438d86d60e2c483838d06fe2aac0788bd5156903c61b585690b1a1b7428883951076223ca1b85b70e3e1a749e580f0872b201465388ab0ce6467a1c6c36b071615a45628337107650dc4b1438b8ad23bb21bfd48111222254437883f216250dc4b1868f0ad20dac3709481111e1f144028895107e0044a1b8959031a30744e2401186d615a42c68511098a0044273924d0b710dc628c930e83631c640d84367a546227a1a6c17918ca357c341900d291e19aa0ccc199035a313a171c083010a02047fe82e318f50ce63738fd8866f1b3485643338cae3372198c57d240d0cb605d8fb6863f15e4ace84fa863b19ec42283af23e50c1e9d092cb19a10b6e119912085930dcca3442c78cea1a142d684e90dde4a9c394904b10ea20fc16393891ec64c6453a8a85095a162c09f85b6858f412c4358f4d10e61ce43698675191a46dc13a8f5b06de089c9e1894715150b0e2ca8a8c857b307429787270af233c4951957123ee311c184938505125324479860d28da441c9bd8e370d865bf40ba85e3223619c215dccf3056f55c4623830916390aa64228ded0c150a1632b92b50c3a431c1424297a90a17ca145c5610996164c57693d3111e21144118d05280d0a262968bb281c358cc070419983aa0662015c02b1ea50a1e36c96c8850b53447354283824a333a13fd339232109de342947684db15ec25a4267805629ca130c5812c7d046618a8064820f0464083425583be2dda013c697004d09062fc841a846b1a1c9df422d8cee4e42110c5fd07c9085e2fb865a841b42ac6b942098cee07de25696fe83e705346b241f1867a55b2055c805104602aa0eec22726cd02de3818681016d075e1de92c0839b0f3c2bf86348397036c21e40e181c2262a0e4cc8f06465a9a0e3cd311716053466441b3a1564f847de40f986da03e205cd08d0171068e328960e83432dfc3818b8a833f573499b419da0fe051a0cdc68f287d039e073828a833306b4b034195894210620c3d49528f502ee05d853112ad05de298816f868a55c2095c3c30afe14b467990cd1c6e22649b0919d269254a48de40bb817614b44a840bb82560f2428786d30de221ac7a6816f2296194c0bb85f1287652043468961123602ec4be41778a5a256c4ba889912de4f62095c94d02de04ac44c89488257143c36986f110d63d34a1d86950d1a52042c681770cea21b4411816f0a5a16844a48065062a04ac4be92ff0bee143c2bf8025066a1a0c2108f3f00ca1bac5198249270e061c206942d08f6249405095e92c19061e3758ee30c8a0c741ec86c9098647320bbc50f0da61bc44358f4d10da208c0b7895f12e650eca40868d130e009444c842127cd05be296850f095a159c33b86d30de24a7c7cf886d10e621d42c3896f0b1a1fc439c883f237e229c45285bd084211540ce84908283211431641378ca24842095c517238a41ac2c484cb095612bc3159250822f54bc83a41118d464a4442d86ad217d0436367881a820f0c7c0a240f98ade19fc3b140f7ac2e2e3207ac277283d016e12c805a81e748e465640f18dba163426285110d9e4fcc68e953d10fe425c7af81c501e2205424282c32cca1422075c54f1e9103862f88733045a08d4183843b006d03463469440817f12f47ea40bb8dae471475084a708423ea205cc243000102de2f7861507de473a05ad099066d02ce0468afe81275ad433b867514fa19d45448093016a1c3437b886d100a208c05580b710da2014051870d25b64d742c1916d058e4de48ea40ab898e3a5a049c093016602ac3698675153619d437a89b6816f19d454d40b58cea144a059c6751511024e33a80ab01262a22055c67512a5024e386852101561bdc436880509ce1acc04940ab824a460a049c5210de221b440286750e1a131404983ab015613b2049c4c50986148433a8093015704944ed40938de219d443a883f10da1e2c38686730e1e4754adb8fa525b651c42e08165011206a44f140758daa500c312407186621884ac187e280df1dd47784059813a0aa202acb9704b63a02026cb8f172d012e8468000808b195473f401b99ea2d7200cd2312a9e526c2a94017aac6591200ac143023613da007d0d315925182005c4a309321052004ce5f1e66188478b4003a9ea147c10f4001800252ac0058e43196a000c5ba803d0002002471f800f09c6085c07b8e4080170a240004003a8c600060058db1012638f40058db10006345400a80010a0a140c7228e4321ba06348178c25081e21c2000c0091c7e38f40009591001238fc1c984872cbe1f7200acd151c7a002471f8cb5001e2dd401e80150032564200acd151c7a14142818e45002e390a000ccb51a2a042c0048e3f1c7a121c0058db1001e000472080151c7601d48ad8e4480331f843f28f8f0e920344a9340159a2a00047208e3d002a30942a580091c7e003c20080b91c85005668a80011c82002471f8e3d090e002c6d88cb5001e11ac0d68d7f03920064718840516ea00f4075846f0a0601cc00a8740803311ac02a846d22cd000621f8cb50216002471f8e3d0726018c0058db100fe003c00184430882309471d805526364a04986818d1afe072400d80ed01e62dd47188409052e0a747218e2f1c02) (ReplayFast.packedGroup 6 0xbe4828406780ce19f414086ef07aa0fb41fc904b10da211420785810c020bdc5e594ff0782089c71b8d590c16027c1d5812b188d103e1fc904b10da211403383ed0b020f5433e82810c021bbc17b8bcb29fe0f04b7643f987da019c14086ef068a31e20bbc177220d0fb6825886d108a19f436983d5050241ec829806728522da41d58b4e87ab019c1ea860107da0a0437783cf135a1ca4b5243ed850242ac03385810da613741ea867d0c021bbc1f285a105f247ac1138e3728621ca48b596a52dce05d43798f5b10da17ac422860b0756311c0a180bb07da50aca228a91179e2a621f6c3ab23d61cfc1b791b50f6619847e4804f29f240a4102824b01be42f40028bfb029a2c921f2c4d127c205f43bb88cb1ea1019e1ea828107ca0da41f6806714ca5574b0043ed936a55044d7406785f204fc37b886d100a13a40338a871522217c5e78a7b119a2a62033c13f0dee13a41ea8067150646bc54780c3119a29da033c2f921da019c94e43e589d20f8633e92a687ab08a40c682810c025bc41b6867d00d62ae4a009431209615a4274867d10da211430285e728522a8ca0b9702879f5bc411383cf0cf60f541f0836d2cf10f861e789b52de2089c33d940100d60bdc2b380c31572572c83d94490da6412c3759367232a1ad4a9f89b287ab5bc411383cf00d61bbc33d940107aa265c4cc86d32096159c06186eb20a621d4ae5883f232a017450c89390b710f5633d96f1044e15bc55c8ba7209621d441f892d286e57621e7c9ff0cfe10fc0f0d41903c10f0e65f8d23029a2dfa1dfd31f24e50ede3949206872b00d434285ff07290ece042838a872b09cc1c5438d81d203bc5c5438b8cd6544c337437fa50e2e0c33642ad96e22dac1564083810202140418beb18a622c202bc057009e105a1bac5e9077d04e60ed813886972eec72e825b1d3d0bd6628954f0bc10bce32b920085cf57349cf82a6859b12848b086551efd0ab65a6815d1a1909ae1b9932a8017002c8af420786de4caa0f7d02f21ea0ab20f5cf131e5a07963108e5a83c327cc9534191ad32272a0c2d02f01fa2204103412f825e2ebc5c3412f91fe29b208ec4e3025e14ac08ac81f0ed90266adc81ed0131044e0de902f191d01c6160807081f72fbc6e48d2d02963312078c2df00b9006e00d8cfc812b2d6c46e94788117261c4948add1281017602e892c80bf36b46dd82571b990176b1b898c80271b34b62401186d615a42c686dd0b5a004433b84ad01e21a3c349869500ba4ae49278f5f2b3e219c43f92751f7e14641ba88110f861e3c3fb81ef2366017c00981650696064431581852386130c2668421085615643f688e90ec1004e2c68569002219dc25685ad0dba0dac07886930d2a017495c8f5f24ea3efc28c837510ce1f0c43f87f703de46cc347878f00be03ecacf88110a22143c927818d068e004c8e18459035210841d58091012a0e3cb32850d03c210ac261918b0fda13dc2ac890d0ec1004e2c68569002219dc25685ad0dba0dac07886930d2a017495c8f5f24ea3efc28c837510ce1f0c43f87f703de46cc347878f00be03ecacf88110ec606341a3808b011a447c08e8013022604540c284fd03c2462c5ab83f91b3107866ab83f916950616286860f0e6104562c686950d1e1b7435c82f30a1a025461184528227133c17a811481f70dac0c6834701f602340c88d9f2316358c009d2c5200e1ec4009811304d60d4a07dc43f08b231dc048918d1775017e21f818d068e49ec02f85a9093a128407d819108b20eac04880950c7646345d540fb81f606148c58d9b25e2365a0c2cd5d25e2354a07dc503200e365c084818480bf0dac0f081e501f633dc02f9665200e06a40098113011a1eb207dc18f0c56322202ec011087e19dc25680f10d2a1a4c2d6805d0b4249ec29b80fb03da07bc0f582cd22ee16a458881e103ca0dcc582862b16050b3624e84a1162e2c4c03f806322a103ee2d6805d002210fc93d84ad031a2f8c583405d802210fc33b84ad01e21a54349868f0b5a16342b48b1b00ba2c242dd9651107612542498823162a2c64abb83932142577202ec5ad03da07bc0f5805d092a124c58a8b19072601fc22f405d898249dc08080fb161a2bf4580805d26aa1d1497640f18b1a1b747d1401180220dfc078836b0ad20b341c685ad1132387c1d58aa7151619d48fe42cd8716195437380f10d06449c2fb837f06d615a40c68347059a10d44ec95850c6e3d74173868d04ca192c1f693a7267a223c04487b5066e5ad44ff872b05210b361c5865501e217dc1bf836b0ad216342d685a1072a05acabb92551056208434687c924824cdc13282cd06a61abc433869d0d3e3a9c8b18f2e872b0e5428c894e872b0dac2c68569153622a44a7438d871a20eca1b89870d9a19d4927897c871b00441bf836b0ad2208c19b957715e90e2e078801106d60e2c555837f0ad206342c686dd071a0e5441d943713121b3433a924f12fd0e561b5838b0ad2208c19b957715ed0e3634191272b0a22644ec868d0c8628ba008c37f01e20dac2b4868f29021b8444788950f8a2014411883f2aee50dc008897b113225a21bfc0f12a9603c49eb860106d60e2c555868f2902223c44a87c5100a20fc00893d706d60e2c5559481112a20fca1b888f104655dc4bf896d017658d2078c0f106d6)))) (q (q (ReplayFast.packedGroup 6 0x23ec2f386b50dd6150419d88ec817b5c2c05740b5815e001466088f50cea1b4c17b86b720ae3d6a057c00500f601f446286d90de621b43e280af116e330447a806b013e234483e8354815f001446286d90de621b43e287b50dde01ec03c807d0cf20b7ca8f828f1f162342002c0b511be24040028c1d11e9001613880bd0f7621843db8841000a22dc33c836d04520e143028c872146158c2f3868d015e236205ec271000a22dc1b6807900fa19e416f8290816b22841388005116e0db403d80790ada04940d4878d100e4b0c4724005817a23c413880e11202001403d807f034e17c44768563016a46ac414889505b64f140d19713118a23ec94788d0816b038447689010e4e01ec46f88e50a5e495409b80b4834f069c07088ec834f09c405e825511ca158c480872700f601fc03c8543104e1fd4903857911ea115c46f40bd800a22bc0708901034e0dac46888ed236e0dbca4480bd1189069e2b480e100f601fc03c88ed0a7e20ac3c881a703da2282070c005059622bc07089a711a2004447240e18596001445788d9236619dc3f987ef0fea21047a687c307f223440708c8d23d623d4113860487f315a403d807d06d60d4c3578862874f0be41cec2750d0a476c8dc854706de4ab433643858d9a4eea165c685120223c4393964884e300144574255920223649e288f0830f14b47db400d938623ea002c901000a003205ec07b00fe14fc8249558801b003405e818711da062e17c8c12830f02f446288f100fe22840c388e4817b00341a1952a801b5224006807b116e234447888c506d241043e48897208a239205ac68f11f502be48d88ec801b02d420780af0c7201e403f807d186e003405e8c571fc2431205ec07f015e01e420780bd04aa31ca05ec40f00f201fc057800d0c7202d41fc818b17ea02f463788e50a0a318c138807900fe01f48af8c3684e301e403f862f18e1095605e841a816b0fe4006840f015e02f403c807f01b618e40c58bf518de40e462b80b50946109c63140b580fe01e421140af817a00341fc840f00f20b2c06d80d9093e126c1c283a7015e062c91d8fe90cce1b2437486e704aa23ec7a0827101690b2e05e800d07f2103c1ce83a726760b2c21592d520fe1092215c07d00f24cec0c58bed1876174c57484278a0a2392212cfdd00663dbc917843c85970b2c41a43a7881e4cec00683a71ff620d21d3c40f017a109a1cec0bd001a0fe420780790cca0e7437486e7070223ecade8f41015e02d40c583a6873b00341fc8665073a4724057923b1fd25022057c0bd081e01ec03c8c0f015e30421cec40f073a160c0dd840f03aa4d8a1d3c27104a90e761fc839c84e3239403c871d18d614145ff425580f2317462a8bf10a0a24542c58910817b0fe42d0400d87f2103c05e825504e2528c006427180f601e403e80c501b205d460192671e864e3a006c40f00f601e403e800d241902be38e8c04801b02f487c840f031a02bc006807900fa09c41ad92d5187630bca9983a70e0230545f6905d187109c61388425018e036c1064425817a01dc0bc8c8a84ab1a0c03b8d4b255d02f621283f9081e46dc05e82752676095421593bd2bc61ba4924442ba9124882213c07900fa30fc61d871d18611096207807900fe01f413a8c36884731cc20dc71d18dd0fe61b183f9081e1a2c03f807900fa10d496d9489156e4abc61b95cd24c610146138c4304b62c821fcc3f911e1103e051839d11e2028c1b183f980f601f446c88d123661fbc3e19489235a23121cec07f00f223c41ce87ef238623621cec8ed104201ec03f853e823b085c39940f3812e0274051836302ea05e413a933301e60e5410b915c800b573c00240b5985631fc3108c66800b484c2be872729a214cc1fc82bd000a51fc08e80b5073a06b42f240b58afa01fc03c807d037a07ec4408c3716424a1c05a8c2704b6310a08ec7272bd60e64b7e959b0d021b04b704005a9a20fe415e85332912484c2be85ad031a01e403e840f03760014918811d0836198461c441b80f201f420d86611865106e27188de823b01fc03c8c6118da2fd40a7811c881f14cc0c680af001a01ec03e9551083606b42078661192636146c1876716a1106e299857d28ae5544a6888fb0a665224901801f1cb20514594889d04d6250a207c0af001a01ec03f8d9d16aa32643b38d9487f31a0c90941138226431c5e041dd8da632340ee91ea87db323418882270cea3d6a1eac3ed07aa5c2c1198aa7044e2a5436e904b10d63d3433a8c8d1eb50f561ea83eda9122aaa1eaca0107aa2a9c114904b10e61ea4377865905ca0b7c73f82631c2601b40e3895487ab412c43687b507aa2a8c50082f72de208bc11b822705be19e4ab4868d0d024c8c1328a95231e0a3c388944901122f3c2be8a9d2a6e49aa1eaca0129122aac54a85ad00ce2a9cb788237045e4a74a1d836f0d1a4e3c0b291b1153a547480743c18b1a2a5209fc6c309aa134426983952d82321401b40c387aa04fc061806500ce5144436886b1e9a0fb41e089f52e1a27da1e0c82300ca01ac1fc8a350782411452e43c186c60f0453c43f9904601acb868a37208a297c1b183c115090fb61ea80c300ca29ecb868a86878346c41e08f3e8187019403586ef14ee05bc54880c315050f5603586ef02dd0f060b28421124504ae17c912c813f) (q (ReplayFast.packedGroup 6 0x2a940088a96826f01f44dd89030a5a117c18f8021006200d417d8173140608acb698345026e2a7c2688d71149a1a14123822482e703845548a81214626ea03ec347120601f429682891902441a03eca970dba55c467983090b02240c552858d08c22a042b3837504560984118807d04aa47e40b98519233a512c96f8165153e1684a1a89dd02a22cda1bacaa508c22a042b38cf30b02038455483472d3a280c0bb8e3706ea5a3496e8aaa88c32a9454b858101c22aa43668347148a2f6444c969d1406143c54f867d20c9117e29689bb241e04dc54f445ba13a53c203fc58b00fd025e04b809d2ada0bfc19e91db2bde05e46af445999a22f448c7407b848601ea22bcfab1eba4d22043c085010e454a22ac3051939114e0ee855f13f511460ee8c95137a1392224ccbd029a33840e341f383e62ef2212c5631035108e39d8a951bde3c12181c61b17f90b8eb82968e85b7032c06785a8858f36946be85b31b41099e32b959a83bb01040228a8d1982034654481dd01a22a1c0228a8d058e01020eec13514ea19dc0888045151a412c43688450082077454586eb11c226bcb7893f7044e55f43028a5f0bce0bfc118822b06765c4a068ca8904ce2a0c0228a8d0222412c4358f4d0082077454586eb11c20bdc2fb86c904920b6c11892c9006e2a1406888d685b75c2c08842678afa01145468111060600cc00f8031008204d453a8677209621b442281dd15161bac4708267044e18142f3868525a60cec1c5811f053206ea09ac111008a2a34825886b1e9a21b4365804103ba2a2c37588e119820bdc54486750bee0b1c01386c9150e0924427833b15062a14a20868d195a235cb0a8a5f006e09bc3ad811f2be226ba022d4890221010602089f703ba2a2c08882e505be0d0c022404185b62a244fb867903ba044418a88db151a412c436887310d621143d48739101e0b7c668822916d21aa436986950d263d6c83382630d6a17ac2f680ed008201c4122879d0f3e2a0c21e84250b3204d428642db85b62a3408881dd005e2a2a16dc1dd151627dc088865105ca0b7c98541dd8d1e1124544811105c62a3416d89f702220b8c54686e908922a2430f86810be2091c66888571e9a4f0c1b781dc86f3108c1bc42e3a09621cc39c82e319a227da171c2e30893112436d868f1cfa49b2224c36f022201d454684491ce2488a224c1110dd208ec0eec3432b5101d634785e90cea01d40cd8257280104460ee8449151a0444346868f151617c40cf93228223112454681dd150604443938a87274e224c39c8d8f2a9629d2088c449151a077432b8a3715061b94470845108a65344299959b15161b0435e932b18d20dbca7a8a750cee1154449871f0b0e164c542857129822bec2ee93f70f8e129cae5811088ab1ce466891b913ed114e2288449151a077454184e9150e16349d38893112a1ce441f84530a1e4e942dc894b14ea07b49a589ae88a7195c38286bd18d242da228c449151a1a3c2288339151511462248a8d03ba1a3c54580b70e0d11260ee96f108922a2c3479569046627da224c1dd14de077432986ef05ca305c161c3451cfd077651b8a890cea0c0454680650db201ac53a86f310da21140ee89f7182e2da41148451058611249b396010d6a0be40c58a83297e2a120eeca89151a28dc36c86f310d63d340328a7503ba297c541831b12950c061808a8b29a22a1c32a8a3712962a0c2c687370266297c17c81e3225a35b47d683e9094a1922190cf030b62378a180ca89146e4cac70b836f29ea46dc4fb42e399822a22120c17d22d215dc81e402fa1a200bc2f786eb0dde5bc417b8cc1045e30f432983010a6a259c67682e3067609042d080371e6a2d0c4b7813ba58e35a48639326805f00bc1b785ef0dd6194c18083212a46191a017ccc12de2114c32993d7187a08bc17b85ef0dd651ac09d802f2c660cea017c2f70dde00bc12792a720f646d41b083410eaa047c3d144538ca64f5c61e822f05ee17bc375867311724b040eb9229067600dc80992f3023e4e3c701413b85ee51ac9eb8c3d045e17bc375857d2dce45b408f833b2d8604ea227c2f704920952211c7cb0845024645d80671231001600280908573001415c444d800a4d3a225c005201110f6002872c885b00143b0442b800a1d62213c0050ead1096002901a884700143af441b800a1cba180c6530d0258cc180830c881f41a459443f98afa1772173d39705cd0e16b098aaa86ab48848bb432d8702537403742cb88660f6a14dc58b0b26294a148c94f03da2a62138c2df13f5095623a8f0c849308ac1248273260d06860d08b8683532df45d886211791069e14d937a83471964308841682d32be41218a58826f14dc32080e102d60dac2b18aa9152e05a4410863c81c30f2480c8d1117ca2d3c57985a12d020804b6f82e51b9502f6256867721e60eac22993ab252102d62fb8636815f1b3c88e407f81563a5441d91c080fb33ccab8830908ea0c44115832c80f70d1400040798d0610bc5188668801b4f847884005800a01e403e800d116e19e416f904b10da1ed41478077844e5bc2006c0af000a01ec4358f4d00ee55b41b790a52786003203bc07711a101ee825800480ef0014057807700f601fc03e82f7198223d4369904b0cea21b43e28823016a0d4c38880bd044e08ac11894011eb6) (ReplayFast.packedGroup 6 0xe041c29341040259b4158895108364864211cd03029e377a20dc60100d60c0c022857500320e149a0966d04020e041a882b112a2486465242b19a6a373c758815305610e161c08957068a3e2469a8eb1029e332a1a8c381070a4d04100966d1bc23bf46a2815312a10c0e1b9830307020e149a08a8704022994b368de11d6648644938351127d0c0e29b8373070219049a08a87040225bc181966d024a335465280391a850fb610093710e56372a1dec381084658bcb3695f90b123c7a1c2c381068a3e247594383863628fa1b9c5fb0afe3204394909483e31a1464b956d04ea07c478e92bc86d708541c54301a6b60112171d6f11f1a479a149d41522090a46363825484cf0dbc91642079e8a29c20bfc181008904de2cf817f05c5029601c8dce808b04dc1038c1d151e01140528a9904ce34a44a74267826e1a343478a9d27ae5bd473c40a5826e081c60e8045151e195c052857d0e4e099c29986e91476253c17a8515051b04cc6b44207826e0a34a688533153a1c9c54d8fcd147609ac70b8a63040e27ea146c94f151e2a642d08a9b026e522428c858d014a04dc51d81330e6e298c17c81e31ace34e429887010dfa011487c8a7907360ebc6a742878cae21f2138c68d0bee4cda130c53104c21354a6441ed83da0892122c0971c1504de54f828d2c6609140528a3b180221b443987b50f521ce466096f104e227ec113822f04be0a1c22c82430d1a0da454e9323026e298a146ca9b051a09c454f82450cea1b4c379886d10e621144268a3b2c860a44346838308d6298a146ca9f048a2a6c3698675247a1bcc346886d108a0a340cd82918d0a02941228a9f0da6019453c8a9d0bee58548cb95cd0ba6193c5478bcb2c820442146ca9f01861b4c032949f14f23d641d583af17ca0342122ca9f048a11a412289fb153e2a6cab4868f005e2a72122c245293e09140528227156e0a320c3cfaf030d0a3611380a519e60a32122ca9f209621b4422925f153e1b4c82588730e7221b442286751eb218142f385ed052209c4b1586a90d1a1a5412240e781ce0a4a122ca9f209621cc3d4886d0f6a0c54052818d04be08ec122879d0e9a443454e89fb0dd6193c14782651ce50a4654f904b10da211433a86d31eb20eac052836703a20a3654f894f03ba398453c41cb8be21a041c592610396380a11ec5f10d024464991838b03ae58a48da422585fe0cf41af8c9106c107b62598fd683a3028c34186050c16179c1d5822510950736969811f03750696346868f0709058e2ad8f71138102960b180a51366069432a94d10522080417282711b9906960e68a9b153a058c70b89fa82c702940d285fb03a2029411e94d103da069421f828106d626cc2748675022223a454c8163129d08f60f68a3b153a09ac1038a6283db522405241d1839a2a6a0d2c1cd15360294a4481a503a227041b5863d106e28ecb218a9c83a3029439381d10af2481a0e8c0a50a661c9c7e681a5039a0dac53c830100d22a720d2c0a529a2270453c80a50d9a0dac33d881b10b2534454c8d8f033f1a340b8d6150bee52240cf41638d9a1c4c3c88763100e1efc3bd81ed0a3e01f409281a52b6256bc56b816302be1aac0d581d107620eb435c84c910a21d3c3a5900b08361dfc974823d02e20dcc18c40a5814a2a7a127d109061907361279019049e08ccb6a80a5049e08cc1de81cd05190ef633b90d5157d0a36052804515a507361278a6f039a02941b586cf1036223c66e865713c22aac57193d3261225da127c0a506d6093c48b8a2713c2038416f890515a61b3c8d28aab27ae30f455f87b9044e51bc1de9088849f552c60e836b2e0226cc0228a8f2612253a0e6cc1f155a15bc4e640a587da1a0c0e6824f051a1b4c1b590530cea19e451196f1046e08bc2f893d7078a52d451280c727b202945f490d8839b119c1f6846d0d0e5bc41178237049e0a34b1985f1039a4f5c1e284e908df52d4b3e8be888db0fb44ef8c8113a1119e1f6824f08de019c64088be87db47fc1f6836b254d0fb6127836b0e1a1b4c89a86791411093e127867508d1093e234824f00ea2a72127c36b254e0fb437784672de208c411586852252565c127446788ce0dac953855b07da22fc25c868b08ee14b422787c088d3330454d4467998201ac18d8a5687db330454d836b0cea50a4953428d8da60be4233904b10d63d341f68467209621b43da860106d632bc132846908da1c34146846f933a5684640899088db119c825886d06d60cda234d49f08cf11a418d96f11982089c138831b0dde0dac2338bd527ae093cb8092a688d32a6c660827113f628ec33c819b005e0f52233d52d20cd0dae2348a9b06d6119c54f436ba09626cc1b6836b0e1e27ec235c86b1e9a1b4c64694c323d5119e23394a906d60be42358343128911aea95836a88cf2a744d9836b05f211a42338a9b040e0d0c89086e9044e5692103ca3b040e46da234c46906d7298c1b589b288d326cc8a0846786da27ea230c3cf2b91117e8db827529ba0cb4982431b862a0d3c18a806b1526299c18d8952886317fc018827d060a115431b93ec885b0854b7843cd900210b21bacad515b50896137952f106901fe28f807e82e715dc34580a308620ee423c41378d02194c9608bcd079a05e4a6e92211e8621ea03ec12520b5004603e89bb026e))) (q (ReplayFast.packedGroup 6 0x21b442282bb2de24dec657907a81ef180418a86d90232030c03583330b5a0634379886d108a1ed407b8177141a182c1778111075e582482984e113ea429499782df06331a4c07342ef862a53d41d7969081ef1b6418a806b01861bcc436884506660464b26830306861b64379886d108a0ccc33a860b07561bbc36c8119062a030c035857d0de621b4422886b0f7a0ccc342964d06060d44115823107020d146d1830d006617f41778c070632356414e902f01ed0d4618a838106a20d1470c4351862a0d0ea7a9691067f19ec4f843338db20c54377806b0de621ac3de8119044e08a46798333067e53d4b488e61043d0cfeb2686850dde0c5411394d50d8a0bbc36c86f310d61ef41c083190476095ca138e752a8642cc83f952f2d510cce18a822729aa0bbc1c082e52cde0c6411d83452ded0c0e2968170859316041b993851f6e00d42ff836a85070fdc2ef427180d60e0a116c36f237259c20fbcd811b12096c5ac41d1824a4b0c28a93fc836711d4734419f8c6e01120bfd321008904760bc8275023a1ccc33680590bee424a0b8cc4719e25324883956b23c904363468d2881f3131c2b2844481ab507c8d340d1845651ca05ecebf1d7614e46c640b396522cea03fc0b300fe01a405580bd1af61a148f5948908bd02f605e8a61016602aca44809e817b02cc05595cf152202f4549807f14ee01a438780d11b1e216442b88451e9a07441648227224228e2068c68d0d1e05c454a40bd81660ccc05540b393f202ac05e8a93183a02cc0ee40bd80fe29dc055841b1c2e216454a822d29a22a42059c0ab00d257644fc836914c2253434092131522147c059818b068606ca059c07f14ee01a4aec80ab0d02484c54884ad0be20b94b1885a1288a3a8c74f8401050d01fe055807f2a962a4a03fc06900fe29846bd836913f2160c05595cf156e2a44118822b0166161c528944481670da44fc80d5111e02ac9e59489147101fe181806900fe02ac9e28a91134e1684a22925b152a0804adc86551bf901fe05593c515221c4419f81dd129a01fc0bf40af86e613a2034c06914ee02b454980ab015e4d04a68858724b62a52057c06914ee0dcc0568a930cea1b3405584e90ec60cdc42087a710b202bc4fc96310452097c11d8270815f2a4406880af152a496ca038f6d288902be4d88a9106e6077447389d9008a0a0c4a64069815a2a4c0578a9101561c9c36694d10a662a547e68e170d1e01a451c89f90dc607744238261183626c2057c4ad0ace02b454986750d9a02ac73681f725222a540cf9630815b02acaa580f910b229dc05580af1362435411980ad017a27e41729631016502f611382332e0e27e2057c0ab0cee1a049098c1d1522077427484ad0d9e02bc05e87bb044e08cc4fc9631231e2f4435340f9815629dc33b868101f226c49098c1d03ba13a408640f9815619dc6538c1d03b902ae54b80ab129903564228675156e035411385e901f10c0e4fc96310452106c3d2886d04be08ec181904b152d0c0e20d885904e3385c64382711529034633a8ab7044e0742055c8e70dde03441b3904b10da0d44549830303ba284c8e88a77070a298417b80ab008a106c4fc8475014605cc699953121ca18da20dc84504524e8407cc0f9152902ae2af9285015627e21c2d04b10da474453b880511ce43e438a8181008a4d6c1d584bb03d90c0e1a8830315250d9e1b3835115250d9ea2786ef00ca29dc18181dd14263a621a8c6ef11ce0d4451c83450d023ef40eb80b915290d4666089f9005e519c54a430381a233cc1b98227209629dc436867b01f2500454a40f981f2534437388450cea182c1d58a91060607444fc82e52c620d442988c4686a32a440ee84e9075e4a1453b8a610caa009c46682f91f5a511475341d18c160eac0e8836714ee0ebc0ee43038cea17dc36689b10ad258b4acf89f914c20be48db91db0e66251436482b186fa03aa07cc8450cea181435a85f7152e412c4358f4d01f22a44033872913f21a14646871b137e29842ad80452afa4c644d840f9908a19d430583ab01f2019453b83af17ca077207cc8450cea182c1d58be5108a17dc37582f70d92180433a860b0756077418e8a770af61a0c25c84711f4a259426d8e6f003e0c444a6823903a203464d888e70d961bbc06881dd14261b4c37b86f510d621bc0228f4d056233044fc80f905c629da158c9b10dde034450986f710da077456888052b5e1b4c37a804515264a841d789f914ee4dbc39486ef01a2284c0ee89b10dee21b440295af15260ebc53b83ab0da61bd48f0804481a326c415889b1060647a4548852301a10c0e4d88a93063628e4158904b10da211447386752afa2984b78822728022ae43028a952bb2179c22793f50462404a158c56f06e629da068c6f710de1b2c660919913f102d61b980b512a20c0c55240b580323f3c10094892a9e59b44a88dc50072108c6524019803218041b980b52d8e255c15880d0816b412c43680b52baa18041b980d11a26247205ad04b10da00641b98303097202d46bd860101a2344c4d840b58bbe41a47b7857b0bba1c54825886b1e9a21b440286010a3603449618075137202d402285930eba510205ac435016a33ac7e494fe8607412c4368805150e2a4496189b485632a5ca1c89ba80335224300806b060601142ba801906a2) (q (ReplayFast.packedGroup 6 0xbfca0f93ef23b602d41b18097027e09140bc83952bc6505481585da816b01d4b788c7d044e33fc7ac407780ce1a1403a86ef01860bfcab6872923b60dbc44d916b02c60594a57804480eb01d40358067013e01dc005807501ee28d203bc6ef00ee1b4c379886d108a02d203bc11100eb412c436884503ba01d403b833e80eb01d40ee8173001629720b9c6d300ce1a14825886b1e9a21b441182ff2ada09d48ed836f02ca429439f868d0b0e35d43368421235601141ce81832de208c46f5416f879a12c203ac6ef03ba412c4368845016a019c342912903ba002c0b7855f008a01d453f86eb0bee5c2c17b822b04620cea0b7c00b209621ac7a6886d1046019c03a833714fe1bac2fb82f708ea1b242618249065e29dc02285932c463f4a05ac869067d01962bf95550c6900660b9827302f600da005c37300ce412c43688450d161bbc894801900ca002c1378275016a0eac0b7842f086a118c2328f710e5206440c581ef9e4206f20c8d40712d5062e1b9904b10da2014228416f80ce1a2c825886d108a19a42f39394816b180432c816f231202d42bd84b921c102d61b9820112ce14d470f8df9016a1684add8f3482df0dccade818a80171a2c300865900160dccb748ca30cda179c0b7818b83161ca429a845d0829062e25c8419205e18fa0b7c68b07561194898860680cb1a2c300865900160dcc42290932dae5a5c0f7806521c64b5441a82272c3214d425c84190756119430385e722a5019634590932d2e07bc1b986010cb2002c068950f2dae09bc3318665242a4fc429a816f16e5002e1b9833518ca0ee409b853500150066033868b22520dcc03282f70dd617dc36482490232006400f802309b50066033806505ee1a2c89486eb0bee1b2412480190af604dc01b811f23b63a0c03385f70d1644a4377837305ee1bac3648249023253fc1138045209621ac7a6886d108a4d5c1d596850532328c3468675288235ec0c892a682df1a2c8a9829919d504de25c857b08664c5200cc06505ee1bac2fb86c900ce1a2c37788c9003246dc39982b123b50066033868b0dde232403282f722521bac2fb86c9049204642d08373008a130c8258535137e006208cc9d70675039e1398da681771af470640af803e1a2c21a832f026e3e0c04d85d4812315440224067815e019c048904b10e61ce443687b5108a04640c680bb0dde0dcc5098b6900ce16b433e82df190e08a418c932e812302bc03385ad012102be0b785ad01761804b5a80e7015e4a9a0b7c0bb0c025ad445989fd254e412c048887310d610fc1b987391e9a01d42298a0100d205bc17082bb1e2a4d642cb84b10ff20b7415c90a482df0aeca1f40e78176019c4fe904b13ea44ec436409182de08640c58091209621cc39c886d0f6a21140b7818d01760bdc0ee831d129227d416f8c870a421a4c1148b6901ce4cba048c09104974a8c181418b8dde440c8fa821901761b2c40d80910702062cb72824b05ca1bbc1a28e751d6a1cfc85285870d1a0514b188d350a021414a8d829387f63aaa125cde529e9086630096b482df05bc08cc0bb02320dcc29696f1044e0864b59904b10da2114365860b07564824212804484331b2c05d904b10de21b4422811906e62634b5989ad05de2da208cd04b10da211408c824b131a08645b491e327ed092e825886d012207742b682192afa27ba10cc0bb07c1046602280bb0c0204620b7c06713f902460b78067055213a41258091132e15bc1b98a0a812318040b780670552092c04884e90e1a412c43780bb0d960f9402283730431092e27485670aba15a4022929707ca0dcc4c741ed8d06325c05f81ec8317019452386d9052505be05d904b10da0cdc125816f2156062c15b80450abe077208cd6b50232077215bc17d257e4c0c1bd95f08317092c0b786d303160a4e3008065141a02ec515905282df092c377816f06e61804506824b0a5a412c17f886d108a0adc188424b84960ccc268857900d61804b78822705261bac825886d108a0f5448f92a48667092c3008177085a32ba177c3ab2ac2485c022424b84960bbc33e904b10da02ec36593f710350bbe825886d0176180449895d105de4744497898f1e96281a177ca05253d092e12582a903ba15b44c642bb8d1a5612154c0bb2489092e25c81dd017619f408c804500d601d41ea86eb08623e942fb83c72ccd08668a49561141504662af92a68177086405d807528a502ee05d82192c020464825886d05ee0c74b0488450dd60c443878601044e38dca1886050c16179c1d5824a8433086415d82a928910aee387811905ee415ca0042a98e1e0464825886d0176572c15483ab05ee0c74ae488450dd60c443878601044e38dca1886050bce092e765934c84330464825886d108a0bdc05d870f0c021bbca7f82271c6e50c4a00860507aa179c37586c909b6060412041198dde0d14a9580f7149102ee388870f0c020dcc08c80c300ce412c4368845104611846798bcb0b020aec11380bb158e46748ca860909de011410c8e3704725b9cb4694f91cb2013c0b28175213a40a429e95250496162c5054219808a412c43688230e2200849bd90cd043251b49a4816506de150421095230ce10466369870f0c0214b40bb81190de6482443683ab19f65bc20bbc52d063e007411c96f082331c3c30080210de6) (ReplayFast.packedGroup 6 0x44a41b9807b209621ac7a6886d0032002c365806907aa26ac05d84e9103601ac1718a1480d70064034807b07aa26ac365904b10da0dcc05d84e9103601140bb800b15b25aec03589e882ef01141b984e9209621b4411801907b6108454a8ae11e7902ee00c807b00d20f541b98683017605dc2f896f100ce08bc1e2846e80d31b4c1b9904b10d63d3403480bb008a519c34793d903ba264ca2086f5126505de00589f313a2024c95340bb8d060b9425c912900f6412c4358f4d05ee00643778e0d05c610d405d8fa50d8617fc32c837f19d652f480e4069803205dc70684350aea1b0c034855082ef1b4c1b9904b10d63d3402294670d1e580c543899700d61bd4a33893480f709c4660801900f628040bb82711982006403d94492de2089c36589b90f72412c33c8a7f10da0dcc653813482ef01ec1388cc1003205ce16f8a0080f709c400c86170dde01ec1388cc128ce27aa08cc00b04ea0be48db8365142e0dbc0c18adf0e7d01a62c393d8805f002ca3389368033002c0178069023259c4017800b00d2046400c86ef07020b94395816f868a39d208cc069069d045e34182bf04f21eca043c5f7010e031c06b827b1c35006600c8cad0d3209d40348ef4803300bc00580690d9659c400c8045022e046455e831b298e292c52a867727c5046608b8019005e002c0348395027e59c4a9181190016551c1ca80452c8e1a142fb86690842174c32786bf0de621b44118187281e2b2c2c9807e8233002cb3886850dde1ca48b58118827f17dcae6824d0d32328a08cc00b15820114377811915be0dd410386f7099605ea08bc01900d200bc3778373022e3d943948163004e591c08dcf21245d045e022800b0636268c52786d32dc50066b2385f7022e18dc4eb801913b1045e0178069001659c4a9181168233002cb87411780d200bc08b86bf04e217dc34286690872328c13796470dde15dc98c87291e4236bcb3980dc822f17dc3428669087210ec0348ca32b9a09bc1c0802f001659c4b2386470c9e28cc1ff83f107ee482408b857104e23c842ef8eeb036d045e0058ad529b20a54b78406985ee1bac01785f70016046c034811709d24ec45604117823200bc08d8a0d00d2002c375816f0bee1b2426189a9022e516c09f8045048247aa0b7c00b03c101a6017800b0232046c50685f70dd61b2482588730f5221b4365872b00d25bc40c582271c6e50c438a825f047605cc85586eb056e136c1a0817706f60df413e899503f64052034c00b141a412c43686cb28b6206c0b7824b00d20864020416f801605bc9d88ae68317449c0058119005e046c50685f70dd61b24825886d0d965bc471b9431026e05ce4f9816f27622b9c40d416f801627cc55e89a8826f0adc26d852d0591046e1b98683023217dc37586c9209621ac7a6802f02e604dc08d868d02de3c5208dc5f72482561473784db1c6e046c8f5845682df05cc2d6802f06e6046485281d3087e412c4398739001655a404988bd143a1a94351859705c20ad40b74173805e002c08c904b10d63d342fb817312361a3478a9569264a28a20b9c683023200bc00586ef0b422b7c17288c907d904660c5837303de05cc0c5802f001615ecb2386850bee1bac3648137109e046426d811f039a476c4e88236839b591c05181cc8233039c08c41ef805e17dc37586c92c8e002c124418bac8e17dc37586c9005e002c0c581ef0493113c968418b805e062a10cd2b114f9062eb2385f70dd61b24005844f0316503a0f7c3110d0a08648cb86970bee1bac364818b0dda09bc0b99647005e3f24124857d03dd09262fb86eb0d9200bcb23844f0322002c11bd4c701264a7a10cc5f70dd61b24342818b0dda00bc00580452c8e113c1cd80f7032205cc825886d0dde1b2c4b295250ba6407c06492f906223dcc4d28fc90ba2464c4db94c72dba10920c8c6c92bde1ccc0c8952482e71a142fb86eb0d92130c825802f02e613a40c5817a83231ccc13a93fe831717dc37586c909b2591c12480f7259105ee4358f4d10da208c005804515be14ec2108f3b232d05ceb2385f70dd6113c36441638bee021c06380d704de386a09fd04b0016162ca08945a822f00bc088c00b154103de11896f0805f019c01786ef2c661a040eb83452ac901de377872880eb57444e3956880d7147437b8875107e21b4411880512b90036b7296330019019e11b96f08017019c005807500d61b0c36384d309a25bc4342822b00ee0e2a061c4d109a61b0c34283b3027d01ae03a86ef00d6440c06140718d0a0a9c08b82aa80d701ac33d80750c021bbc825886d108a0bdc07b96f1044e1814913860b0bce0eac9528071246a080478d86591bad01c603a806b0cf6412c436884501ee5bc4113860b07564a9410086050bd617b42f3922705ee21ac4078f4d062a2d3c27b84f9008a143c36486eb06523c6c54a8ae11b72510403893cc81ef16045638cf280d719d400596f1044e412c43688450c0a179c03a80670d0a01ac36384d309a20e2c1ca8077810a0952035c0670d0a19d400580772de2089c825886d108a182c1d5806b2b8e2ae42ad807509e61c6c377852d0e5102d691b92d280ef002c0358075049601d42c080670dde0eda035c00b14ee019c342807500161b5c03b9129016a01ac296813f299102d6033868500ea44a42bc82750016))))) (q (q (q (ReplayFast.packedGroup 6 0x4dac1e380c72cf630647e48310826b0dcc0e583c50851046609a8d5b023108f61c080a12cda58bc2c48b3c81433a146c385391d15019621880a108ca0192005c00b1551069600581a48023002c00840e18016038211dc00b12ad08de0059680845f002c555422180165b1a10cc00b1519081e005968283df002c50841e1801659fa0e5c00b1209071e005969c8337002cb44418b80165b7a0c3c00b27f10606005950c82f7002ca664177801650ba09ac00b13cd0466005941c8223002c48440f7801623f206ec00b120502fe00585288177002c29540a9801629aa049c00b154901ee0058a8080f3002c56140778016290a035c00b140501a600589ba80cf002c1d583af155208cc2fa88772c7501061ad93de805f53b4022401989a20112006c2ff0d91002e0178cc1001616b403b80408017412c0058aa110da20140178685001a01a400c800b14ce2a9cad593d9147e161c17b847512a6019c0518373026a2fa40688521075629a41804067805e01a40058019154e003453395ab147e254c17b847527b2161c91688f70da621cc39c886d060629f4b6e81dd0ad644d4a1e819b0a420d2416c8067008a36f41158a6880cf208c402935b088246aa020c00b005e01a400c904b008221ac7a6868526320114b0180498d1e2a9a020c069005e0cc4088402f80820124017800d0032002c4f68a2c80830064005804100930124b19802f001a1bbc6d483451f7900be0178019001627fc020d467154d00be00c96f1001a012482680451b52380c21086810be2091cb19802f209621b441182f700ce08bcab28f11296a2d0c05d9349024205940204049801a0064b7886810be201a40338049039600d401994b501ae3f7406380a928da06d42be954880930034b788e032c6601a421d96e51e2100be0178069003e16040068cf306e63284b46402f80d2160482588730f52003400c800b0dde012432c82e50e5633cc1b982271c6e4334b46802f28da47dc5a7826325de102422440499a2201a2006c06900d658cc34085f12de200342be8067045e012416583c500f202fc11290e6809301acb78806907a658cc006822f0afa01245e98f46809301a403583d31a2217c43408019209621b4411804901924594210807b02ca05f4020804480f701ac03483d3001a5bc42be96e6809301ac03483d32c665bc400680670afa1a0405495371e224f8411e827b00923c3c2e593da809301ac03483d32de200342be96e70dde01a403583d32c665bc4006857d00ce02a4a9b8f1127c208f413d80450d02088400c904b10d63d3411785f122e605d47a780dd086e47641d496530d1a2e949a48345176a510453b400d80d201ac1e9800d008a012417c807b0a3a148449a801928ce260a03dc06900d658cc006804500921a04b78850f059201ec825400d80d65bc403483d303020032024c06900d61bdc436880500924a6c17c8d1100f72a1c4358f4d10de01eca09404980d201ac37b886b1e9a344402480f7150e01ee210951723b101260358d6f003201a41e986f710da201403d86812de217c48b9800b01264d6c21083ab00920f6c8ec942322ca452cb4b921508fa02a43f58447088231146148c7504b6104c58f40f780d201ac17c8d11150e523482540938a6e1bbc034806b07a65bc42f886810032412c43688232356059439490f9012606d402980a9018a032417c952b271e459490583252779024e87c86810be20be4a95938f2a760c9484e928b0d9101ee035806907a60b92035c07b05ca01aa017c019001600bc4c3406b80160064377865900f601ac39582c280f701ac04f806880d701a400c82ff192e024c03580190dde196482588730f52002c03d409380321bbc32c904b10e61ea4005868500f71cac17283d5005e5bc473f822704c601b470981c680eb3e841884041a3560102035c36304ea091404b91db283e578c0bc8e35212642cc8b1821705aa2d7a034c01900f60c5482588730e7201a4b78806b2c663304033822f0126565c03a834707aa03dc08c95d1254e066c916943d27b2572417082dd0952074c45983788233006403d807528ce0f5207bc06b198201a4b80407580d63304034970100d6330483d806b2c66019c03496f1045e024cacb8cc1003201d495340bb81ae472464d4093812601a4825886d0d9602eca0d881a817701a40358cc1209621cc39c80192892572434794671b1e27f2049c06b00d25bc43698cc1044e412c4358f4d10e61ce443687b50e1a1c3c00c8a0f08b244d4b7d9481140d01ae0bb80692096002ca0c886b1e9a01ac07b86851fee1bbc394871b02324a9c05d8573012502ee005941901750466b78822b0016531c36983a72e26161435e811882ef002c825886d0d9605dc0bd818713e6206a0c3c01900f6061c85586ef0cb201a4b7882f70d0a0a24ab6827506f60df471a8f0f0d7a17f41cd96eb2dd210620bdc187215601a40bd8a0c830f05dc0058069209621b436594c7103619cc506912902f70a24049417780d2002ca8c40bb8016412c43a883f26e2531456f85b9154101ae00583cf14f901a61b9806900d613a405d406b86e601a400c80d10dde330432c800b0d0644a44278f5500d6274405dccc100f6412c437801900161b2c0498763298e0f54133956c80d715ec25c8683086a0cbc6758551205e171ca7340698d06) (ReplayFast.packedGroup 6 0x1b7c0ee87110abe15ac03d868304f617dc012866f0d1a09948ef40eb84ca490a070c11f054d035606a867900d5035633a800b0cee01ec04dc2332da900ae2c98a94801b026caf182751d8e507c9c1956d06de0bfc8ed93ef0d0a450401580d5064a3dbc8598c1901d600342fb8659039208ea06acfd11d8d026e7638fd11d8e0bfc8ed8275283e1a14894802b01aa007c01981830136029c064811c81371a148948ec701aa00cc17f91db023e007c96981832ada05941b78275283e4fbc8a0802b015e026c19e81f1085e19b424c84a301c215fc2bd817b02ee14f441488951fd50386342912925a6481c8708729064603842ec90370cb25b42070c5df0812101c647823a81ab09d401580d508623194ab740d585fe09d4ab683250d0a06446af805301a9019613a8685144246e461680c724920b5c98295e300ca19b2055cdcf171a055c665409780620c147cc8215185a578203ccef703d657e2022c0450cee160c088804503c2021c0f7404584aa160c2be858100f2025c0ee807b01261b3c02280f8812f15f40bb825480f315f412a80930b161c6402081c701ba01e4005808784662f6a03cc58300f616040ee857d012609542ad83af0476147c2568fc280eb0104340803e808b147c11d40419d8e0bfc03a836504ca0d841b78041043200ac022803f012e06341a380790e1e062c11d84c70abe180403f8a130b261b74a5790470e46492c44787830f6a201441187d52532320c1f193e5024e0e3c1da8227088e0a3a03cc2ff00ea0d841b78045008208642af86cf012e19e49f180aa80eb011402082190abe00fc0b2807900ea075c117898500fd01e60bc82ff21560a5c01f407582f242ac01f80751e224f2203ac17905fe0114855803f290a02d2020c0e1007f00fc03c800b00560be41888227010e010401f872922d50106020801f007e00ac38c82f9062239640de807503160b940278e2502ee2e2466393b304760534697408783160864049807b075e12b409a404180f200ac17c90ab00820114043903e80830be4188802b007e1c6403a82f900f201049bd91b506ca0dbc0b294af00fd021e01880350bfe02d203cc03f25650106274802b00f203ca01fc07f04de164c04b800b045209bc17c82710056062c1728ec7008205e401f8e152bfa50c42fb86eb054e1b2201fc087007e0be4138857d02ea09bc0059171200212942e480f5062253e40d340f5a36a19c41b785f7204e08ba043c57d007e1a0c02082f904e205d41378715005603d404394b281eb06e42f04087a1560be42be81fb044a47ac25b9431218e1774b7081f8808300fc17c827102f205d48558715001600ac188952b04764bbc113943105aa593c1a28be50a5a091c35f934917260b0c07a836f03f6409c80a822e807f010413c83111d8e010401590ab051205e409b817504f215f438d8045007e50c40fd85cb0bb2431cb708225134a107a020c02b0016025c17c8e17045e021c25c82bf008253549bd8ef4808300ac00580971c2e08bc85580270972045c114818b044a07b47d883ab008206949c042798d8a09e4144835d0cdd09e613c828985f209c213cc42104de025c005816504f208648d58825108201ec13ec3af16d109e68558179026f00ac17c83112862440c09b964e842f157c7b040b5806e09f465d866f093e22d201fce0929f24dec10b8cbb06be19bc16b803f2042127c05a83a5116909c61b2857d00563e848f5426f8afa00ac03ac17d05f201d41b241b9ac7245c20dbc2f91c0e45c208ec8b5183103ce0be8019119616040be946c812f00ac03540598dba44bc8eb91d2808b05f485582550e36016404b80450d8e0d841b282cf2b89011612a80450b9e06da04bc26f04f20b8a02cc25500b209e41718289094a5b6202cc25500b2115404b8f51006e3eb40174097a07a47aa02cc26704e20a22015c11d0afa42ac0dc817502f246dc02083590d0a03cc02c837b012e578c7b794f91abe38d4375802b0321016634290ab2492408402c40f38d0a42ac0798e0a837306e49c741f98942105a0dcc1b905fe476a0dcc8e3023a07e41be811d0afa06e417c83650532535208ec11d04aa0eda08ed1dd0126027c2c582ff023a20a444a91b9256e0dbc3468724823b059429f84210d0a047202cc0591de50b8e0be8255052900ae05185830d1600ac5f38627286600da16ac52d0af24e1410980368597036406480cf21ad0b265e28bb716b10b0e2bc84fb0bca178420295e516510246125809085770f2c81f42b984020c544aa8f1b0a3204cc684954f1bed0ade00c824b09e90ac60ed93528557124c45a42a9892e4d4a03cc55d0ac201e2153c53709b5062629b8188808b154c02242958aaa0112144c55700890a1e2ac804484f710d4022427988720112139c54f008909c621d804484df1674022426d8a8a01120c1c183008905f60be804484cf135c02242558aee0112125c573008909262b88044812f020404b42478a5a0c7a122c5f1050d090660e80e0839715748f741878d9a384209ac675294d00ee01d8356808f011c7494119824a08ea073d309047502be05780690ade01ea057c373030e02bc09a800a815f072c0c381190ab64aa412089a72716213c0738435006e0cbc057855102c6161c92d822e848318040c381cb086a1a0c08c92a90ab609b425c8fa5267a)) (q (ReplayFast.packedGroup 6 0x57d416f90c721ea49a40808dbe8107002c37387070e2a09fa03dc00b2a5601d41b7830b0cae0b940419507211a4ed418640778016195c9eb93970c3901d6a95962f2a5601a4b36821f0a32002ca95821f00ee01d432a95f900d20c4c9cb830d0d8e1b0417e814500f608c40448b2f165644f4000808704b62e441fd804c8113002c32a841307fe3dccb4b8d0a810f39ec20983c280f70c4ca9588c105ca50c4b378fcb05be0f0a03bc00b2a5601d432a80b92bf101d6a958ccd043e0c4c18682fd028a34ec0a6814b172a431c6eb4071801642ac7a3824480d754ac1c0406980161c9c299824e80cf0c347f38ce3218e5082032c14505fa0c3a02fc7170e2a04f4a2e94f91f920d3405a401780be43d497d40158022526c27a401180161c5c2bf85790b02092c00a870b0e0a1afc36086d10dce1ba471282010022019412094cb271a485400b80670b2637f2033ca950d1e37fa00bc01700fd01960058717002a1c1435f870b0b0200442bc82010dd21b9c36886c1049615fc032841d24de307456680db0192036425182e9028e2ca4033801728f1019e1008d7880cb002c38b80150e0a1afc3858581002215e4100824b0dd21b9c36886c10afe46341728c1d27523dccb4b807f1af2005e78d868f002d00962c58970802f156c9b88f1b00ba1b342f4867d0b26005c2c984cb1c4a009428c809929ad00962658a7b136a28f4046813310ca2fec0f18a64802f57a484b401580161c5c127800b0e2e005400b8fcd167d005e00a8025002e031487a965a802f009403284f70016160403395e9167615fc60e940b002a463403680250af2080438b83390ab631f47e6965b272e022c113801680cf00548a6802509ee1b1c26a84d30365019600a914d00ca1b1c26a84d30366002c2c0801507fe10442bf918d004a15e41008c1d0e2e0ce412582e5005203ea032c02509ed00a650696310e561b3401495c905165122014c0f10051011628c85891bed00a616f89fd13ea12b40e54015801600940148717067200541f584f70d861c641654015804a13dc26a86c700521c6400a8ff70365005600585810af20804012857f082e525c00a824b055213dc63e802905564974363871701663f34905823c804b002c37d85810af2307438b833909e20fc42058011297a0c44100810727322ca417282010129004680c800b0af2080438c93a909ee3fdc125857f0e2e0eac712801106720eec01292ef2066041c1b0803f05ce051c84480c5292e089c053804526ae210c7a6806528aa521cb17851918190196b36873d2c7901161009371045a51540b48db2807f5224005402580161c5c19c857904963894100857f0e322ca48c68f7307e6102c7cb82c5018e5a5c93e8309291201941de4011801652249d484f70af215fca0587191fee092c06883bb2ad6422401b8011292e532c0a3812114420622008c227049615e471284f70ab60eac03282010702575410f8f8528aa2602006c15b043d002e0128241001600fc008400b80160034008c025002202a2005c045001601ac03490a300f501161b98024808300640484031812e00647c0402781ae3f12012c1dd004a01a43678025015e0354018822101521d8c3898807108e1f24013804500ce089c12b8041045e1a3c36d86252d7e179c35a800b023254e42754067804a088405480d5015e009c02282d90d9e206c44787130f22019c117868f27a6061c94885870016129c08c85f129ca08cc5eb809b2ab6022498d81ab0bbe08da033c04505ba0b843428025015e1b3c06a881b111e1c4c3e48763108217dc020823300164fac7c3833f0d621adc1c885ed07560ec403d80670cde108413d816b042d019e07b826505320d4c31f81672b6a024a022c685004a02bc36780d51036216438987c90ec61e9c07b922b045e0104113823300164fac7c3920504be1a9413186b704220e441d8848505820694076912a808317dc03882652bf65c2c03b40278d9e02a4035818b234a08bc2fb8027044e08a4b77800a804f1b3c43388210e261eec66d8f57004e01ec13284c702d638142a040278e261eec66d8f57004e01ea018c00d040e039c03f402784ca067a012c03100d60094013807b03ba037403f8a13010e002c42f880910920cfc113970a806301d40ee802700f603540cd8d27109215ac3678281004a01148d2822f006209f400540318bee0bdc37586c90d02464496081d71c0651fc0708272804f009402280d50d0644a446484b92d160afc03393d70082009c11c970a804f009c34180d5004a019c022912911925a2c25c82bf00824b4c0188683054e09ecb4a94fe80cf1a0c46484b9057e44a4022909500ce196407580a325b206f42e8818524dd03ae117800b0bd2062cb858227259a395a033c68311925a2c25c8045212a08ec68785f1078a5b549418fbd1e22062c1728c69046a2d0cade81a30bb22cb2020c1cd1cd1009e3418040804b009403a80a8804b03541a38181070203740ee80770d9e0bc4012802700f6019c0c582e502dd019e0c0932b045e03ac346806681d74cac11786df24fe1c844498739111e211453786a50016095c19f40678d0a465c1c08181068a368c019839900ce3aa2013d32b045e0d1c06a80eb038e1a2c013816302362322075c6df10ce222c3e1868d01d657ea012c347030201dc995822f05e2) (q (ReplayFast.packedGroup 6 0x2c1b7803f00de3cac29991eb2cd901be005803f00021c0c32a8e2b1cb6096412b806b1d3a0ffc07f908523d601e2028c00b1c42097412c8e871c963bec32a939e801b003401f8051070201bc039807b1a7e53d2039c381043e334c085808f1dd2025405f8817103a1dbc3a3952725d602c46c8819918b2010c03996871739025600585030a023bbc77c84a1072e5344a78408f89c604b408a80ba80df0e0404881cf043e3774669810b00de2e748178c5901c6023a037c3810122087c6698ddd039e082c04a40518a1e00fc17c812b23d60144048806f012e026e1078ef0812f002c048800126be025c12d8e5f197236d437d8655007a01cc3a0876f26024d1c72a8dc31cb9025e9af80911b8e330c0e18095807a01cc111874680df002c8f5803f025601bc87a8b79177a19540458954811300fc0444091829e054c654408f808602360cb8ff080df032403a895080a347ac01f812b218e01445998b79029e042c03794dd173a022618b893a80df431c01f82f92a760664591804303aa01bc0fe8b85031a0394034c1290ed21d3c16f808e80a3002c01f82f92a7606640ea91eb0256143c0aa9661011201bc0fe8205234215f40be872700e617743a087470ede207405f8503036e01a425080511ca9022600581550192037c08194dd00e61d043a187470ede3fb440e80bf0a06014465c8e5512a2042c09694d1072e394a028c25b1d0e4cfc661400d807e023400682f9025647ac0f18d17218e2d1c12d8089020634aa006c08d010e00fc00690b91eea3504644805129ea138c6a6400d811a021c01f8c51007e3504644800d168d0236287803f011a40bc04882f903c6341c6448bf702b2065c4a8919312390246005902f010e00fc04880932cda4c74a2b85df242659544d09486812700e46ee4091a05e087c6a08ddd19a648c460581b512390236043803f011a2e745a38b3316ca48c40ac938f043d0236043850f007e024c04682f9025646d48f581e31a2e096c1078d2a811b00fc04692310121024e0ae815b1951024610f8ddd19a6082c6c8803d0382063c2c7408d807e3504594821e811300fc17c812b23d6078c68b806f26c9021e01f838129ba0be409581e31a2e47ac03790f51a56096c5a34083a18e0c4203dc07b1a8200fc85c8b9d02b6334a03dc14f19a501d600594570bbe06dc124406b801600045de8703177101a61c092211681019e0198183143d0106005824b003213cc1dd8339059a56f402040658a62002a030c2e51d1d016e62781db22e1015600586890e4e08cc29982f2809b0594a58817c8097327c3248009011a020c54a81331ac900160be836080033f4403580010096001412980752dee4e0caa14001800a000403a806712a9001600580750121000630f804b00ea015402680010d36488425284a31ef5000602680550096187c129800100ea01a402d95bd00c20d5425085a929e23adc7588ead072e06fc6e782c109163aa40028eb507fe2e32030c00b0c3e0154026805b2b7a012c03a806124624dd46c58ead1d6614e414382950d7e1c22030c055009a016c30f807500c201947588d350a023aca032c04b04a6000416095bd00d248841c383eb072e06fc0ef81d907420a1c05e807b1dba3b8c7688dd507fe122c0028b5280c334f477285011dc1016e025861f04a6000403a80692af64dd41aa8092809b0154025861f04a601a40328061010e02247738413009a016ca95838880b7012c30f825300023e9c310825b00b60cb473b4089810e01a45ee8096810f000403a957b0152025a032c0550096187c03a80650d36036425284a3028e560475940658096187c04440558096187c02a8065010e0226910869a810f187c03a869b242a11f424f84a31d5e3ab47558eb50726101c1ee8ea91aaa1f72032c04b00ea01a434d8089242a488425280a680ab012c30f807500d2015403080a526ea022404a8eb31d6216bc75a83f71d5d01860258253000201d4848954f00ca3adc7598067010d0156025861f04a6000403a8069013649a416d80a500c23adc69e8e8917ba3b6c7738ecd0826013442a805480c30004030807500d20b0431080a91dce55ec69b8413080e10348bb804d1d723b1424e805501d20c9c76181c31aed02a603a806917ba0fec75a40a58096187c129800100ea01a41aa80892af6128475a94f107ee451204dc04b0c3e094c03a8069012a025c044809b014a3b7477185b507ee3b5a052c5b10b663b7c1fb8ed48137012c30f8253000201d404d83ff07ee0294053ceb3265a3ac2052c04b29ba0e1c17581d91b7e096c5b0409b809601d475a8dd703b20e1a04bc61f2b7a01d41f783fb07ea0ff404b8eb51bae450ca83409783d201a47718ec11da62e548f68ed9004a4b8204ac04b0c3e094c000807500d23b9c76480892af60254209840d009a01542d98ec50c423b6a02ac0752af601546e89143262101563108dd92286015204ac0011a1616c41c381d91ba218846ec40938002342c76485011255012e035800b00ea012c048c6551d69021e03a8069011a3ad43108292809701d403480271d665524043808d0116012a046c3c11305022e121893a81132a549958a52804b164c012408780ea02940554083952a163452d407b8056090c14d4075807e002c03a952b00d259b403d830b0cae0b94b378083211a) (ReplayFast.packedGroup 6 0x9a497240bd916a095490340b988e6519410f40b78146000401f80b6815b01ac2fb8aba814701ac043807b227a00fcaa48201015a034412685f70c9602e41f380a2817308c4b5740a3815a01ac043807b040217dc068960f0146513438b8ebd1eea3c2c01b811f1d060f5a051c06b010e01ec100909d2a9202b438b9499020a028c5fc81ba815b01ac043807b015a080438b8373017102b60ee806b010e01ec05695491f6a00fc05e82df1d4a144403f40bdaa923ed4078909d040224b428f80bd2cde3bfa05ec12b041a03f473140ad80d6021c03d84e9007e2a1caa48fb504025134078909d12a227f416f80ad2afe04ac10682f901fa078c09740ad80d6021c03d867905be1b3c38a87631082201c0568aa104520cfc5878e8d14f6129c08b966c815b4b0466f80ac817302e427a947f035a02f2088c01109f5041e910838720860b5c877410380ae31a207dc001082e014420c40f985be27aa006d0b305ca220c0d8800c81ef58c42c69474806b09441298035299d03d62c38593049201ec2f040f380225a6a078d4dd22f103b608f8fb880cf01ac033931281d700d401680210f6501f603e800081230ffc1fe809081cf1284072c01107d60e5c26984f281c3000471680511c55002e130800a81bf068400540dda66e002a06dc339001502de05b800a81ab0a1400540bf857a002a05ec203001502ee9e2800a81734aac00540b591e6002a058cf93001502be680800a8153573c00540a7a8ae002a052d59b0015027695a800a812f53440054095a886002a049cfdb001502467bf800a811714cc00540878e0a002a03ec6ff001501ee393800a80f31bf400540738df6002a037c6f9001501ae373800a80cf194400540598caa002a02bc65700150146381800a80971c0400540278a5e002a006cf65037a1c6c04e82a080131634b174003801a01cc02580510012000c6698057004e3ba202bc40b1df5009e27181dc80130144039803f0012029c037400980160144025803f0b5a13a400094f5043e009c38183fd2c5e34a434680572772192400495f880af00fc013962f167e0ff410f85ad00ae3a446958cc30a0a052c74f845b1b8d009e005803f043e40bc2d68ce5024a521c92c8339004e162c38e82551e5a2cac0de4027801600fc81785ad043e3394092948724b20ce4afc86db0b6e20f441c88131e9a1c7c794803f2bf258bc01384c50a0e094c0f24057801600fc10f80010e061024b17858d00fa16dca43883b100a0b7cb378cdd121659c4854969280a3012c039803f00a2015c02c821f00d600fc0338cc3029a055c6958c511b8d019e005803f0002097412d80670e06195447c93971c55019e01f8e2d1cbe33a442e814703e5016600580950001015e0058073007e000428780031d0e2e7412e825b1df6388472586ff06724e5a028c04b00e601640018cd303ba002c5ce815b007e16b400084e300a23ba4184904f00ae392c37d86ff0cae195489e829f01160e6c6ee8f631e35000e01f800280b3016401f819c80b301cc033806f009600fc2d68059043d019e0058001009601cc01f8309209e019c38186fb0caa42cc849949d00f1019e02580730b5a015c02cd13d077d015e01f821f1df5012e03991b523d6012c02b820f001647ac055800111f21bf438191b5042a4e3c03f80ab05f242ac2d680010b1a01641a581831f5a08740ca405780e646d48f5804b0a1e083c10a938f01560be485585ad000201ec7d680670942015a03dc07b0b620d2a033c00b1f5a38942508067083a105c37d821c80f716b403d8201213a53c40be858b0695012e00591eb015601cc8da803f05f2078c2d690c721ea03240258d071bba36d418b8dd31bea025c043840b127a3eb46f3404b801647ac87a80c9018e02ac8da803f05f2078c2d680010122024c05380970dfa1c0c1fe8fad00963cba049d0f50192431c055803f05f2078c2d6850f0b623eb4a2a8e5d0112358a048d0c70126029404b851f03b9021e68380911be101ce2d6803f29ba45e41c080ab010e01cc19690f500f602a465e80af03ce077c1a5858b0b1a41e416340af810e00fc1c080ab29ba43d41968cbd021616b48bc807b03860be40f183bf070e0abc057834b0b1a1644226844b01d22e12057c03f06a902a6005803f29ba0e0405590f5065a000438188f90b5a16c41aa834a80f736d49988b6480e700fc054400d807e0034039807b00de02a68f5838080df02a40378efa8153002c01f8001015202ae01f812a80f7002c039803f00f64e5c7f186551df501ee0058073007e0004053807b01530e0404a40a78016000487a94dd012b3bdc3818efa80f700fc04d800b000200fc18481e300e623e429980951dea552403d40958016000447c87032a2200fc91094dd0a660c240f18f4300f70efc4a84073801600fc000836f00e60c2403d809503c646d49c780970e0614cc4a880a5077e0754a9981f319790296005853300021c0c37e90c707fa43d406380c924d2012c6b18df30296339a04bce5b19ca358418b8f2b0016195c7e48c75041e3a7447c82df218e2fca04ac00b00e601ec0008309007e59b4a7a821f0a663394092948724264c74041829f11f101ee005803f2c364e5ca68966c80e7002c1b7803f00e657348da966d0a6653447158253273e09440638e9d004209747b9806a80e7)))) (q (q (ReplayFast.packedGroup 6 0x7603f8011007e002c00e81331a8d007600484e9003a28f200cc03f0702537400c4031805a00fc1c094dd01e2430417c91eb03c600aa016c003007e02c49cb8310801b0b9483f922f001a00b401482ed1896323a016c03f191e4b5c0a4400da0fe42cc81780ff2186489400681b48057022c9e3902f218e464a014c03f01350076aff814b243d0046008801d007e02ac342827523d63bc4b758cbc803b0074010c00b0a2a01fa00ec01d002202ec02a808b012e00fc1c08eff0012202a00ec00903ba007401f801100423374b3880272bf201fc694868d0171009eb25807e804300240ee921b00fd007601f83812cda335a00cd0f523d500461728cc9001200440458c172c621454676401180120b9401f801109d20774664947500fe03dc2628d29017a1a841b8401585be59ba008c00900fe077428a84c505ca00fc36e801113d604cc00c9299100620343de880f0efa570c284816113de163403680ab13fa022c7314011801201fc0ee803f0cf2007416f801500224a64524880901561ce49158a4100d6025c2f78647021a28f200ec0090cf201fc36e81dd0a2a1314099801900224a641b68803101a3d34407877d0a12142c0af81610b1a165c2cc806301d207d43c9842706ee1a5439040198012156c274807b01160bd46b44015801213a406a800909d2267c03d857d23e1004626285152395002e0ee800980ca004427a800b00121afc0328086801300fc028801109ea1b0c27d83bb07960adc0398009215647ac78680311f3203ac0ba8106801300fc00e85ad001201940158c4704010026032801d0b5a00a40328011003a0e0400a800928aa00841e8858b0031002600a80090039005603282b700ca00741c08041002a009ca2a802d1b89009e0328041002a00741b9962f0a3201146b38099004e05c2020c01d0702087c032801128aa0104010402d80ca00440058411080a53840434027918e234a010c3211dfd0076010966d016a0084b368579005a00740138041880613ea016c0212cda009c2bc802b09f5008603f800b0042019400884fb09ea100c04a4021804200b401380030af2002c2ee80e706e602fc01595f301fa03ea016c02107020194079802b0022000c2798019213a3894072873a8043007403280210053389415b40218016024c032801506e629941c0873b008200d407280cf02e2164c1ef89e51c9d00760058579004e1792005c717009613ec1dd83cb003a012c015803f002a002c1b982410e2e01f403d82b709ea389436186c709aa0c4411c8f07005a008402f817080430b94014809f00fd007638b871500963fdc00e83cb01a23af200ec717009613ea005c07d0e2e012c00580e5092a4e1401f80d924ae0324073807b213a3dcc061400b848200fc03e807b0e2a000c1f4800b005a021400e80810182032c06692a31fee4a2411c900500ba005a005c0030e2e01bc025800b26d2008417d86c9016613ea02ec2e503260172059c07b0032389401f804b002a0b9403e83f3165202cc0128ea68043090438b804b09f655ac15d400b86e61c5c38a804b0016008414884f4804300841158ab081870ab4007c00f12a102f605e80ab0d1e1a3452085f701b902f605e8a4905ca0e04347868d01f2030cafc967100d6016404b86cd2cda0824b568a3481873a3402c8a40817b1a3c3468a4101731a146ba806b00b2585409f96a1232d02de2718111182d016e34282f903c6016c13a8a21256e5bac207405ba66650948dd827524921b14616404d810a000cb4b82d122be2cac09c9215189e01ec1fc403b843e53d428f966c80570adc1b983cb07760f241d58003016e016c84e94a116560804a778373005607643d981708057004427a82b7213a0ac410094ef1f6e0634aa4837309aa000c0a195bf2a663c8c05c802b009a00ec53d80d30d8602f406186710a3205cc10d8f1881a735d459d403b9712331c6978c49029a00ea026c2b72a9242747919533002213d426a81430562080400180bd167a034c0268d7502e5034e061872a809b0adc2b080110cf619344218821189a01340dd40bd8d1e2a52015c68f005502e615b909d056208040c69499002213d400180b917be00ac2c9858b15ca0c1c0618a1a817300945e38f3118fe02e4793405b802213d435f82b706e6000c03d80a52dfa02fc02d40b9888600ea05bc3bb00060fac1f880b52139000610e800081634e64000407980f20002039c073000101be037800081470c24000405180a20002025c04b0001000e02c8002813f0cac59e8acf01a5000e00080030146175c86f804b21f25262001c0b70146143c0f480970402027c058855b0b02160c12a81af007e03c49c780b92afe582425680028173004c0ee80b9098e29eca068aa0817328342c59246816300fc04b9549016209349d1947281630004051806b0bee192c8a3804b012e080438d86470cba4254aa4809f017a01947da83ef07ce0ff405c8735052a0a9c0588b728173314407895491f6a066405c40bd8002012c0358ef50e3617dc32f8a32813f025c10080bd007e027a05ec0a300ca0004051809700960804035909d007e03c47b28105022a44f423a8f75016e0e6c05e85f70d0a19bc36495cd293602e208ac2a329ed02e605c9510820b0004100830929de04147cd913d2d5d041601f83e704d102f603580bd073e) (q (ReplayFast.packedGroup 6 0x4c0078955002e001c002800f007e254c347893b24b616bc0084015802e00fcafc96712cde0054114802e800b00fc0038035000200141c0800f043e008403f954f168a2cc40858503011e2e6c1f88b98801f00fc0028381000e143c007813112f234fc014400f807e00141c080070a1e002c28a962f168a31440074021807e00141c080070a1e000410f8ba100fe140427f8b45173631441414005800e47ac11380170a1e004c03f802112aa00144a9403580422542003c025000d00ceb368a6505e21aec7dd402fa736489a012c0510001001e00b803516f600bc5d6803f0016004c01b9093170e009412b82b3048608fc59a8a3f127603e40918125024e496c170925f204e001c019948703a6210c2be8255184620849e8966c806f00d45bd802f175a00fc0098bc30c42255401282e518b6016c01d4025802e004c553800100e600d400596db004a29fc01b83af175100d601f801301560b4cad9803c805f00fc0098035002e004c1ec8041154e00fc005800107e22ea41d78a7f004a0b9462d90b320fe424c01780bb24ca2efa012c01312aa002c06f8173004a2cd409289b88083005c5bd803f0026090c51f8675017a1b6c3118bc3044e424c475403d973e2f0c34795f8807757e45cf401d803a0bd2009c01d01b50026004801280730024274403780120e6a019c01d240d00c600e95f2805f00747b8402b803a43e2014c00929e9009600e8f64803f177400ec07d0001005e02b8000802319d486d400d80060b6486390c902d9000e000801100063dd40b980571676007c395868f0002432486382d900a200fc00c91eb27660054006804d184227ac93695a30dc5004600c80090022005c60b8b3b0a2a58c200bc009000201640b9868f0db6015c39583ff0816104460b806d00a200fc59d801d002e38dc87a80c52d2e05246fd8cef029635aa00ec03f044e08a48f5966e802f0ad400080511b5632cc71380e11c5203bc0e296b507620eb426f806309024e747ce842b047e043c21e40119676000402880390816377c65280b71bb5003e0078d43194a056c5b1400f973e5a7c6ef400d9e0235240a78cd8800f0be402d91b705ae2882002d25f0bd20502000c005007e0004918936d271e087c0204001800a00fc00080ab2b9a087c1c0800d002240bc00382a5001d0046000800d007e02ac1c08005043e2e8c00b801100a600fc9d180c729d201dc8664017807e000400280ab043e0e04006802d19ae004459d8d2517023704620810b038600f4071808c802300fc00280ab043e0e040068ba3272e084c09f400d807e0b9406890548003001401f8001001a087c01491ea801b0004172800d205e4e0c8618276801b003400082e5050200fc62d80050006004414e8c5f19ae351c6f18b392336065c8394011807e316cb3b400f96763a32000c02b23d600041b791b5002e003c00f94a4801f00ac0008011000a003c35e80a5004a05fc712801c804b47ac1b791b5002e3f240088005123a00bc477400f805647ac000836f236a005c7e4938f00220014007817f232606f46c9801d804a399c0448d6c801f00ac8f5800106de46d400b8fc9042a4e3c85582f90022001448e88ef21ea013c06280c90202069c01b95e104ce1b2403780790e3601d4136800e802f47ac1b791b504ca4e3c113800519ba2cec00b86bd02062bbc5e6800902f2002c55995e92d9a24b200bd38f236a2f342f880ec800300ac8f590ab05f20044002803f003a537400c8017197a003403580012c1e4f5c03394e907462c9c4778f11015a010c0718109037e3fc2000c097007e488417c8fad00d6004400294dd002e00648f590ab071a00c416b8945015a3bd459d8e3703be08547e486651d4e3a6c00081f7164e23bc0238060806301acad3401d80560034a8891eb009e46d400e94a480570044002803f043e0e04a888de3205e335c6a38c5f1d1a042c021819701c601a200ec06b229a00fc9da806704fe0fa41d1871501210046002803f0022006486391eb043e388a008c005007e004410f92f680232dcc0518003007e54ec0ea8011040207f4627808b097e49ba008c009007e00145b980a32a7605f40b2800303ba255403f855f13090036002803f1d9d001601f800518b64db400c8031191d0016008800b024a00fc00682f923d6078c0148005133600744da8201191e43d406280c9020216a403f858d15e234a200ec08b00fe00841464005801a47ac17c8005005202ac01f81e3005646d49c78179042a01c400e802f809e529200ec02100fe00349c7816523d600a401f82f903c602ac64784491cc607a4001909d165601e44ee8aa3293a06a2006c01d002200fc0058125290e012c01d923118a2051caa78b3f028a45ec00680d7018a0364019802f0b065b3c00b88b502ae0b2201dc011007e002c09294870096011401d8c8f000600b4595913d2bf211240d483f51b6d00ee004803f2c5e012cb36803b205e10241fe8055218e4d8c0da81bd2d260594a90825480ab00fc188861904d259c4b2595f8808b002401f803b00aa021c02292c680ab1b0409d8310809700fc052857d004201e436089d302260c4200ec011007e0074052802100f21b040258979173e31440ab8dde8097008401c80831bbd0076010801c808b40bc92c401d807e0074020c147167e035c83f96cf2a21) (ReplayFast.packedGroup 4 0x6c016802b00322cfc04e80a72dba0b141728003002a18c2016c0050026009400490f5218e031406485df2cd2029a015c005004a002400991eb21ea431c0648074803700041ff80048027000420880048013009400b80050016002400d803f147a254403f8133098a2cfc01a86df1542004c55185e9048600cc0558d18804f40bc0024009802e0022010c005006203f4053401d800a014401f8b3f048604cc68c802d015d006e00d800100b2002c2d6802100161a3c694807e8037000402c801b004e255200dc01b002e002c03f8007009234a2008c06d000b0014003c05900010016003800b12aa001c54a80110116001c01f8a41000a26e40e88fb303d203d2002c005002200fc28a808b0afa0074594802d14da00a605482e48023002c0038aa30022001c010ca95007e290400080510072163426282b906e200ac2568a7e80232554003c005000e004400dc01712a5001e0028007001e004636d868f0cea0044915885910b621144238cb724bd004612d825d2445003e00b803f147d001e00b868f000a00040288243001e001c135932b026205440aa8a6706de02ac8da801b009a3992007c2430d1e1b8c423885b0cea488c12e922a800f005c121800100a200fc347826b2656299c1b780ab05f2078c8da8d1f009a2ca2002c0070a1e))) (q (ReplayFast.packedGroup 2 0x2c000800303d200ac00295f9043e145400e4005807e004c00280250036002400880210006003400c8b3f005218c2008c005004e002400b8011000e000c7ba8023001a03f4016831105fa00ac00c857d0af6092416281ff0b8644fc62796dd116a00540504003807e00240098017004e00140088007004a) (q (ReplayFast.packedGroup 1 0x5c000803f2ce1000e002932b00050016000800e800700040038017154d000603f8013004a0024003803f0022007c2c3800124b62902000c007007e) (ReplayFast.packedGroup 0 0x2b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36419 : (runProg 6 (evenMask 217) (s36419,get4 s36419 0) p36419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h52 h56 h63 h64 h74 h76 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z5242 u32 32) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1855 100),Z6919,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2560,(R Z7491 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z5606 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z7038 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7696 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4463 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z6089,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z7192 u28 28),Z2196,Z2196⟩,⟨Z3116,Z7793,Z3116,Z3116⟩⟩,⟨⟨Z641,(R Z4883 u76 76),Z641,Z641⟩,⟨(R (R Z1601 u96 96) u127 127),Z6830,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2393 126),(R Z7330 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z5285,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6950,Z1871,Z1871⟩,⟨Z2632,Z7534,Z2632,Z2632⟩⟩,⟨⟨Z292,(R (R (R Z3999 u32 32) u76 76) u96 96),Z292,Z292⟩,⟨Z1118,(R (R Z5632 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z7071 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u56 Z2888 56),(R Z7725 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4741 u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1372,Z6725,Z1372,Z1372⟩,⟨Z2258,(R Z7236 u52 52),Z2258,Z2258⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7832 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z669,Z4959,Z669,Z669⟩,⟨(R u65 Z1700 65),Z6853,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7390 u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z924 20),(R (R Z5438 u32 32) u96 96),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1925,Z6983,Z1925,Z1925⟩,⟨Z2658,(R Z7592 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),Z4316,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5732,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),(R Z7119 u74 74),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2957 121),(R (R Z7746 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4807 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1393,Z6753,Z1393,Z1393⟩,⟨(R Z2320 u61 61),Z7260,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3351⟩,⟨⟨(R u7 Z707 7),Z5004,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R Z6879 u52 52),Z1746,Z1746⟩,⟨Z2482,Z7435,Z2482,Z2482⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3832,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R Z5512 u32 32) u96 96) u107 107),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1954,Z7010,Z1954,Z1954⟩,⟨(R u117 Z2755 117),Z7627,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4432 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5791 u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2147,(R (R Z7156 u52 52) u74 74),Z2147,Z2147⟩,⟨(R u57 Z3032 57),(R Z7765 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4854 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6783 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2356 62),Z7283,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3390⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u36 36),(R Z6895 u74 74),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2503,Z7458,Z2503,Z2503⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5260,Z811,Z811⟩,⟨(R u100 Z1859 100),Z6926,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2585,Z7503,Z2585,Z2585⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1084,(R (R Z5611 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u7 Z1992 7),(R Z7048 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z7701,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z387,Z4548,Z387,Z387⟩,⟨(R u90 Z1316 90),Z6337,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2212,Z7198,Z2212,Z2212⟩,⟨(R Z3120 u122 122),Z7809,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z649,(R Z4892 u76 76),Z649,Z649⟩,⟨(R Z1605 u127 127),Z6836,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2402,(R Z7351 u52 52),Z2402,Z2402⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z877 20),Z5292,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1895 u53 53),Z6966,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2642,Z7548,Z2642,Z2642⟩⟩,⟨⟨Z296,(R Z4022 u76 76),Z296,Z296⟩,⟨(R Z1126 u94 94),(R (R Z5641 u32 32) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u56 Z2033 56),(R Z7077 u74 74),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7733 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4745 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1376,(R Z6731 u74 74),Z1376,Z1376⟩,⟨(R Z2267 u36 36),Z7241,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7843,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z677,Z4972,Z677,Z677⟩,⟨Z1706,Z6859,Z1706,Z1706⟩,⟨(R (R Z2452 u107 107) u127 127),Z7400,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,Z5457,Z958,Z958⟩,⟨Z1935,Z6989,Z1935,Z1935⟩,⟨Z2662,(R Z7596 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z322 71),Z4330,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5754 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R (R Z7126 u52 52) u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7751 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4827 u32 32) u76 76) u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1450,Z6760,Z1450,Z1450⟩,⟨Z2332,Z7264,Z2332,Z2332⟩,Z3359⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1752 100),(R Z6883 u52 52),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2487,Z7440,Z2487,Z2487⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5516 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1960,(R Z7020 u52 52),Z1960,Z1960⟩,⟨(R (R u117 Z2766 117) u125 125),Z7634,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4437 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5800 u107 107),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2160,(R (R Z7165 u52 52) u74 74),Z2160,Z2160⟩,⟨(R u121 Z3048 121),Z7771,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z605,(R Z4862 u76 76),Z605,Z605⟩,⟨(R u62 Z1509 62),Z6790,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2364 62),(R Z7288 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3415⟩,⟨⟨Z758,Z5042,Z758,Z758⟩,⟨(R u100 Z1797 100),(R (R Z6899 u52 52) u74 74),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2509 57),Z7465,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),Z5266,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1863 100),Z6931,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2602,Z7515,Z2602,Z2602⟩⟩,⟨⟨Z269,Z3883,Z269,Z269⟩,⟨Z1100,(R (R (R Z5618 u32 32) u96 96) u107 107),Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R Z7055 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2832 56),Z7713,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4591 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z6581,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2243,Z7204,Z2243,Z2243⟩,⟨(R u62 Z3193 62),Z7822,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z654,Z4927,Z654,Z654⟩,⟨(R u1 Z1669 1),(R Z6844 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u63 Z2409 63),Z7365,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z907 90),(R (R Z5418 u32 32) u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1902,Z6973,Z1902,Z1902⟩,⟨Z2646,(R Z7578 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),Z4200,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5711,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u36 36),(R Z7086 u74 74),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2939 57),(R Z7737 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4774 u76 76),Z493,Z493⟩,⟨Z1384,(R Z6739 u74 74),Z1384,Z1384⟩,⟨(R u100 Z2282 100),(R Z7246 u52 52),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3323,Z7847,Z3323,Z3323⟩⟩,⟨⟨Z687,(R (R (R Z4982 u32 32) u96 96) u107 107),Z687,Z687⟩,⟨Z1732,(R Z6867 u52 52),Z1732,Z1732⟩,⟨Z2461,(R Z7413 u28 28),Z2461,Z2461⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z5468,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1942,(R Z6996 u28 28),Z1942,Z1942⟩,⟨Z2694,(R Z7603 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4371 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5762,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z7138 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z7756 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z551,(R (R (R Z4831 u32 32) u76 76) u96 96),Z551,Z551⟩,⟨(R Z1470 u61 61),Z6767,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2342 u125 125),(R Z7270 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3376⟩,⟨⟨(R u7 Z723 7),Z5015,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R Z6887 u74 74),Z1756,Z1756⟩,⟨Z2493,(R Z7446 u28 28),Z2493,Z2493⟩,Z3632⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3861,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1054,(R Z5553 u107 107),Z1054,Z1054⟩,⟨Z1971,(R Z7025 u52 52),Z1971,Z1971⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7680 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4443 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5818,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,(R Z7171 u74 74),Z2167,Z2167⟩,⟨(R (R Z3092 u52 52) u64 64),Z7778,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4869 u76 76) u107 107),Z625,Z625⟩,⟨Z1564,Z6802,Z1564,Z1564⟩,⟨(R u126 Z2377 126),(R Z7292 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨(R Z779 u32 32),Z5229,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1847 100),Z6908,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7479,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z5277 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1867 100),Z6937,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2610 u122 122),(R Z7522 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z288,(R (R Z3923 u32 32) u96 96),Z288,Z288⟩,⟨Z1108,(R (R Z5625 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R Z7062 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2864 117),Z7717,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4652,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z6661,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2249,Z7223,Z2249,Z2249⟩,⟨(R u126 Z3207 126),Z7827,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z664,Z4932,Z664,Z664⟩,⟨(R u65 Z1692 65),Z6848,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2420 63),Z7380,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R Z913 u84 84),(R (R (R Z5434 u32 32) u96 96) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1911 117),Z6978,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2652,(R Z7588 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),Z4212,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5719 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2067 100),(R Z7102 u74 74),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2947 57),(R Z7741 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,(R Z4782 u76 76),Z515,Z515⟩,⟨Z1389,(R (R Z6746 u52 52) u74 74),Z1389,Z1389⟩,⟨Z2310,(R Z7254 u28 28),Z2310,Z2310⟩,⟨Z3335,(R Z7851 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4986 u32 32) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1739 100),Z6874,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2477 u64 64),Z7420,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3827,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u20 Z973 20),Z5488,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1950,Z7004,Z1950,Z1950⟩,⟨(R (R Z2714 u84 84) u120 120),Z7617,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4427 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5774,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z7144 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R (R Z7761 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z559,(R Z4849 u76 76),Z559,Z559⟩,⟨Z1485,(R Z6777 u52 52),Z1485,Z1485⟩,⟨(R Z2347 u125 125),(R Z7276 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3384⟩,⟨⟨(R u71 Z739 71),(R Z5022 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R (R Z6891 u28 28) u74 74),Z1765,Z1765⟩,⟨Z2499,(R Z7452 u28 28),Z2499,Z2499⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z5600 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,(R Z7029 u52 52),Z1975,Z1975⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7692 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4450 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5838,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2187 u74 74) u122 122),Z7185,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3104,Z7788,Z3104,Z3104⟩⟩,⟨⟨Z631,(R Z4876 u76 76),Z631,Z631⟩,⟨(R Z1574 u32 32),Z6813,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2386 126),Z7302,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3430⟩,⟨⟨Z788,(R (R (R Z5238 u32 32) u96 96) u107 107),Z788,Z788⟩,⟨(R u100 Z1851 100),Z6913,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2547 121),(R Z7484 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u96 96),(R (R Z5245 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1856 100),Z6920,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2581 u52 52),Z7494,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R (R Z5608 u32 32) u96 96) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z7042 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7698,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4464 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z6213,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z7193,Z2198,Z2198⟩,⟨Z3117,(R Z7794 u52 52),Z3117,Z3117⟩⟩,⟨⟨Z644,(R Z4884 u76 76),Z644,Z644⟩,⟨(R (R Z1602 u96 96) u127 127),Z6832,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2394 126),Z7335,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5286,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,(R Z6957 u52 52),Z1873,Z1873⟩,⟨(R Z2634 u52 52),Z7535,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z293,(R Z4007 u76 76),Z293,Z293⟩,⟨Z1121,(R (R Z5633 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R (R Z7072 u28 28) u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7727,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z444,(R (R Z4742 u76 76) u107 107),Z444,Z444⟩,⟨Z1373,Z6726,Z1373,Z1373⟩,⟨Z2261,(R Z7238 u28 28),Z2261,Z2261⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7835 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z670,Z4960,Z670,Z670⟩,⟨(R u65 Z1701 65),(R Z6854 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2449 u107 107),(R Z7393 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R (R Z5441 u32 32) u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1928,Z6986,Z1928,Z1928⟩,⟨Z2659,(R Z7593 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4318 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5736,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z7123 u74 74),Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z7748 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4813 u32 32) u76 76) u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u90 Z1424 90),(R Z6754 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2321 u61 61),Z7261,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3352⟩,⟨⟨(R u7 Z710 7),Z5005,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1749 100),Z6880,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2484,Z7436,Z2484,Z2484⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5513 u32 32) u96 96),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1955,Z7016,Z1955,Z1955⟩,⟨(R u117 Z2758 117),(R Z7628 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5794 u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2151,(R Z7158 u74 74),Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R (R Z7766 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4857 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6784,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2358 62),Z7284,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3405⟩,⟨⟨(R u71 Z748 71),Z5036,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,(R Z6896 u74 74),Z1791,Z1791⟩,⟨Z2505,(R Z7459 u52 52),Z2505,Z2505⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z5261,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1860 100),Z6927,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2586 u52 52),(R Z7510 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z265,Z3880,Z265,Z265⟩,⟨Z1088,(R (R Z5612 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z7049 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2818 126),Z7702,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4554 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6409 u28 28),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2213,Z7199,Z2213,Z2213⟩,⟨(R Z3123 u122 122),Z7812,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z651,(R Z4896 u76 76),Z651,Z651⟩,⟨Z1659,(R Z6837 u52 52),Z1659,Z1659⟩,⟨(R u63 Z2404 63),(R Z7353 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z895 90),Z5296,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1897 u53 53),Z6968,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2643,Z7557,Z2643,Z2643⟩⟩,⟨⟨Z297,(R Z4030 u76 76),Z297,Z297⟩,⟨(R Z1127 u94 94),(R (R Z5645 u32 32) u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u56 Z2038 56),(R Z7078 u74 74),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2933 57),(R Z7734 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z462,(R Z4749 u76 76),Z462,Z462⟩,⟨Z1377,(R Z6733 u74 74),Z1377,Z1377⟩,⟨(R Z2268 u36 36),Z7243,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3317,(R Z7844 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z678,Z4974,Z678,Z678⟩,⟨Z1712,Z6864,Z1712,Z1712⟩,⟨(R (R Z2453 u107 107) u127 127),Z7407,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,Z5458,Z961,Z961⟩,⟨Z1937,(R Z6990 u52 52),Z1937,Z1937⟩,⟨Z2663,Z7600,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z324 71),Z4342,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5755 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R (R Z7128 u28 28) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7752 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z547,(R (R (R Z4828 u32 32) u76 76) u96 96),Z547,Z547⟩,⟨Z1459,Z6761,Z1459,Z1459⟩,⟨Z2334,Z7266,Z2334,Z2334⟩,Z3372⟩,⟨⟨(R u7 Z719 7),(R Z5012 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1753 100),(R Z6884 u74 74),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2488,Z7441,Z2488,Z2488⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5519 u32 32) u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1963,Z7021,Z1963,Z1963⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7641 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4438 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5805 u107 107),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2161,(R Z7167 u74 74),Z2161,Z2161⟩,⟨(R u121 Z3059 121),Z7772,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,(R Z4863 u76 76),Z609,Z609⟩,⟨(R u62 Z1510 62),(R Z6791 u52 52),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2365 62),Z7289,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3417⟩,⟨⟨Z762,(R (R Z5209 u32 32) u96 96),Z762,Z762⟩,⟨(R Z1817 u107 107),(R Z6900 u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2515 57),Z7469,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5268 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1864 100),Z6933,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2605,Z7518,Z2605,Z2605⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨Z1102,(R (R (R Z5619 u32 32) u96 96) u107 107),Z1102,Z1102⟩,⟨(R u71 Z2007 71),(R Z7056 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7714,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4594 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z6633,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2245,Z7216,Z2245,Z2245⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7823,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z655,(R Z4928 u107 107),Z655,Z655⟩,⟨(R u1 Z1672 1),(R Z6845 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2413 63),(R Z7368 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z908 90),Z5424,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1903 117),Z6974,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2647,Z7581,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4201 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5712,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2057 100),(R Z7091 u74 74),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2940 57),(R Z7738 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z503,(R (R Z4775 u76 76) u107 107),Z503,Z503⟩,⟨Z1385,(R Z6743 u74 74),Z1385,Z1385⟩,⟨(R u100 Z2285 100),Z7247,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3326,(R Z7848 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z693,(R (R Z4983 u32 32) u96 96),Z693,Z693⟩,⟨(R Z1734 u36 36),Z6868,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2463,Z7414,Z2463,Z2463⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z5474 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1945,(R (R Z6999 u28 28) u52 52),Z1945,Z1945⟩,⟨(R u100 Z2695 100),Z7607,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4372 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5766,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z7140 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7757 u28 28) u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z553,(R (R (R Z4832 u32 32) u76 76) u96 96),Z553,Z553⟩,⟨(R Z1472 u61 61),(R Z6769 u28 28),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2344 u125 125),Z7273,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3378⟩,⟨⟨(R u7 Z725 7),Z5016,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z6888 u74 74),Z1757,Z1757⟩,⟨Z2495,(R Z7448 u28 28),Z2495,Z2495⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3862,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u117 Z1056 117),Z5559,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1972,Z7026,Z1972,Z1972⟩,⟨Z2772,(R Z7683 u52 52),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4446 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),Z5821,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2183 u122 122),Z7173,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7779,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4870 u76 76) u107 107),Z626,Z626⟩,⟨(R u63 Z1566 63),(R Z6804 u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2380 126),Z7294,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨Z780,Z5230,Z780,Z780⟩,⟨(R u100 Z1848 100),Z6909,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2541 121),Z7480,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5278 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1868 100),Z6939,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2611 u122 122),(R Z7524 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z289,(R Z3990 u76 76),Z289,Z289⟩,⟨Z1109,(R (R Z5626 u32 32) u96 96),Z1109,Z1109⟩,⟨(R u71 Z2016 71),(R Z7063 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7721 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4654,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z6677,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2252,Z7224,Z2252,Z2252⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7828 u52 52),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z665,(R (R Z4953 u32 32) u96 96),Z665,Z665⟩,⟨(R u65 Z1694 65),Z6849,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,Z7383,Z2423,Z2423⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5435 u32 32) u96 96),Z917,Z917⟩,⟨(R u117 Z1914 117),Z6979,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2655,(R Z7589 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z4228,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5725,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2069 100),(R Z7103 u74 74),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7742 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z517,(R (R (R Z4800 u32 32) u76 76) u96 96),Z517,Z517⟩,⟨Z1390,Z6749,Z1390,Z1390⟩,⟨(R Z2316 u61 61),(R (R Z7255 u28 28) u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3337,(R Z7852 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4989 u32 32) u96 96),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u100 Z1740 100),Z6875,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2478 u64 64),(R Z7421 u52 52),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3534⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨(R u20 Z976 20),Z5489,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1951,Z7005,Z1951,Z1951⟩,⟨(R u117 Z2746 117),Z7623,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4429 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1183 20),Z5777,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2131 u107 107),(R Z7146 u74 74),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7762 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z561,(R (R Z4850 u76 76) u107 107),Z561,Z561⟩,⟨Z1487,Z6779,Z1487,Z1487⟩,⟨Z2348,Z7277,Z2348,Z2348⟩,Z3385⟩,⟨⟨(R u71 Z740 71),(R Z5023 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,(R Z6892 u74 74),Z1779,Z1779⟩,⟨Z2500,Z7453,Z2500,Z2500⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z5601 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,(R Z7032 u52 52),Z1976,Z1976⟩,⟨(R u62 Z2789 62),(R Z7693 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4451 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5841,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7186 u52 52),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3106,(R Z7789 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z632,(R Z4877 u76 76),Z632,Z632⟩,⟨Z1590,Z6814,Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z7303,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3434⟩,⟨⟨Z799,(R (R Z5239 u32 32) u96 96),Z799,Z799⟩,⟨(R u100 Z1852 100),Z6914,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2548 121),Z7485,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z5258,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1857 100),Z6923,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2582 u52 52),Z7497,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5609 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R (R Z7043 u28 28) u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7699,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4532,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),Z6273,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z7195,Z2207,Z2207⟩,⟨(R Z3118 u122 122),(R Z7796 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z646,(R Z4887 u76 76),Z646,Z646⟩,⟨(R (R Z1603 u96 96) u127 127),Z6834,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2396,Z7339,Z2396,Z2396⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z5287,Z859,Z859⟩,⟨Z1893,(R Z6961 u28 28),Z1893,Z1893⟩,⟨(R Z2635 u52 52),(R Z7537 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z294,(R (R Z4013 u76 76) u107 107),Z294,Z294⟩,⟨(R Z1123 u94 94),(R (R Z5636 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),(R Z7073 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7728 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z453,(R Z4743 u76 76),Z453,Z453⟩,⟨Z1374,Z6728,Z1374,Z1374⟩,⟨(R Z2264 u36 36),Z7239,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7838 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z675,(R (R Z4966 u32 32) u96 96),Z675,Z675⟩,⟨(R u65 Z1703 65),Z6857,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7395 u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,Z5454,Z943,Z943⟩,⟨Z1930,Z6987,Z1930,Z1930⟩,⟨Z2660,(R Z7594 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4319 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5741,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z7124 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z7749 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4819 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6755,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2325,Z7262,Z2325,Z2325⟩,Z3353⟩,⟨⟨(R u7 Z713 7),Z5006,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1750 100),(R Z6881 u52 52),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2485,Z7437,Z2485,Z2485⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z5514 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1957,Z7017,Z1957,Z1957⟩,⟨(R u117 Z2761 117),Z7629,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4435 u32 32) u96 96) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5796 u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2157,(R Z7163 u74 74),Z2157,Z2157⟩,⟨(R u57 Z3034 57),(R Z7767 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R (R Z4859 u76 76) u107 107),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),Z6788,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2360 62),(R Z7285 u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3412⟩,⟨⟨(R u71 Z749 71),Z5037,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1792 100),(R Z6897 u74 74),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2506,Z7463,Z2506,Z2506⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5262,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1861 100),Z6928,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2590,(R Z7512 u28 28),Z2590,Z2590⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1098,(R (R Z5615 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u7 Z1995 7),(R Z7050 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,(R Z7703 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),Z4557,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z6521,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2215,(R Z7200 u52 52),Z2215,Z2215⟩,⟨(R u62 Z3191 62),Z7818,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z652,(R (R Z4924 u32 32) u96 96),Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z6839 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2407 63),(R Z7354 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5298,Z897,Z897⟩,⟨Z1899,(R Z6969 u52 52),Z1899,Z1899⟩,⟨Z2644,(R Z7559 u52 52),Z2644,Z2644⟩⟩,⟨⟨Z298,(R (R Z4070 u32 32) u96 96),Z298,Z298⟩,⟨(R Z1128 u94 94),Z5709,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u56 Z2044 56),(R Z7079 u74 74),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2935 57),(R Z7735 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4771 u32 32) u76 76) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1379,(R Z6737 u74 74),Z1379,Z1379⟩,⟨(R u100 Z2279 100),Z7244,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3319,Z7845,Z3319,Z3319⟩⟩,⟨⟨Z680,(R (R Z4980 u32 32) u96 96),Z680,Z680⟩,⟨Z1720,Z6865,Z1720,Z1720⟩,⟨Z2454,(R Z7409 u52 52),Z2454,Z2454⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z5465,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1939,(R Z6993 u28 28),Z1939,Z1939⟩,⟨Z2664,Z7601,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4369 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5756 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),(R (R (R Z7135 u28 28) u52 52) u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z548,(R (R (R (R Z4829 u32 32) u76 76) u96 96) u107 107),Z548,Z548⟩,⟨Z1461,(R Z6762 u52 52),Z1461,Z1461⟩,⟨Z2336,Z7267,Z2336,Z2336⟩,Z3373⟩,⟨⟨(R u7 Z720 7),Z5013,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1754 100),(R Z6885 u74 74),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2489,(R Z7442 u52 52),Z2489,Z2489⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R Z1049 u53 53),Z5535,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1966,Z7023,Z1966,Z1966⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7650 u28 28) u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4439 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5809 u107 107),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2162,(R (R Z7168 u52 52) u74 74),Z2162,Z2162⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7774 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z620,(R Z4866 u76 76),Z620,Z620⟩,⟨(R u62 Z1520 62),(R Z6796 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),(R Z7290 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3420⟩,⟨⟨Z771,Z5216,Z771,Z771⟩,⟨(R u100 Z1845 100),Z6905,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2516 57),(R Z7472 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z5269,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1865 100),Z6934,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2607 u122 122),Z7519,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z271,Z3885,Z271,Z271⟩,⟨Z1103,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z7059 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7715,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z410,(R Z4595 u107 107),Z410,Z410⟩,⟨Z1341,Z6641,Z1341,Z1341⟩,⟨Z2246,(R Z7217 u28 28),Z2246,Z2246⟩,⟨(R u126 Z3201 126),Z7824,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,Z4929,Z657,Z657⟩,⟨(R u1 Z1675 1),(R (R Z6846 u28 28) u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2415 63),Z7371,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R (R Z5432 u32 32) u96 96),Z909,Z909⟩,⟨(R u117 Z1905 117),Z6975,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2648,Z7584,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4202 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5715,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,(R (R Z7097 u28 28) u74 74),Z2058,Z2058⟩,⟨(R u57 Z2945 57),(R (R Z7739 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z506,(R Z4777 u76 76),Z506,Z506⟩,⟨Z1387,(R Z6744 u74 74),Z1387,Z1387⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7248 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3328,(R Z7849 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4984 u32 32) u96 96),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1735 u36 36),Z6869,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2472,Z7418,Z2472,Z2472⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z5475 u107 107),Z969,Z969⟩,⟨Z1948,Z7002,Z1948,Z1948⟩,⟨(R u100 Z2700 100),Z7613,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4425 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5768,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z7141 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z7759 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,(R (R (R Z4833 u32 32) u76 76) u96 96),Z555,Z555⟩,⟨(R Z1473 u61 61),Z6773,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2345 u125 125),Z7274,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3380⟩,⟨⟨(R u71 Z733 71),Z5019,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,(R Z6889 u74 74),Z1758,Z1758⟩,⟨Z2497,(R Z7450 u28 28),Z2497,Z2497⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3863,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1058 117),(R (R Z5598 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1973,Z7027,Z1973,Z1973⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7688 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4447 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),Z5823,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2185 u74 74) u122 122),Z7179,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7780 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z628,(R (R Z4871 u76 76) u107 107),Z628,Z628⟩,⟨(R u63 Z1569 63),(R Z6808 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2382 126),Z7298,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩,⟨⟨(R Z782 u32 32),(R (R Z5236 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1849 100),Z6911,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2542 121),(R Z7481 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z5279 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1869 100),Z6941,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2612 u122 122),(R (R Z7529 u28 28) u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z290,(R Z3991 u76 76),Z290,Z290⟩,⟨Z1114,(R (R Z5627 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z7064 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2881 56),Z7723,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z6713 u74 74),Z1369,Z1369⟩,⟨Z2254,(R Z7225 u52 52),Z2254,Z2254⟩,⟨(R u63 Z3231 63),Z7829,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z666,Z4955,Z666,Z666⟩,⟨(R u65 Z1695 65),Z6851,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,Z7384,Z2429,Z2429⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z919 20),(R (R Z5436 u32 32) u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1919,(R Z6980 u52 52),Z1919,Z1919⟩,⟨Z2656,(R Z7590 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z4229,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5726,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R (R Z7105 u52 52) u74 74),Z2071,Z2071⟩,⟨(R u121 Z2955 121),(R Z7743 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z518,(R Z4803 u76 76),Z518,Z518⟩,⟨Z1391,Z6750,Z1391,Z1391⟩,⟨(R Z2318 u61 61),(R Z7256 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3339⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5002,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u100 Z1741 100),(R Z6876 u52 52),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2480 u64 64),Z7429,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z982 20),(R (R Z5510 u32 32) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1952,Z7006,Z1952,Z1952⟩,⟨(R u117 Z2748 117),Z7624,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4430 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5781,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2136,(R Z7147 u74 74),Z2136,Z2136⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7763 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z564,(R Z4852 u76 76),Z564,Z564⟩,⟨Z1490,Z6780,Z1490,Z1490⟩,⟨(R u62 Z2351 62),Z7278,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3386⟩,⟨⟨(R u71 Z742 71),Z5029,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u36 36),(R Z6893 u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2501,Z7456,Z2501,Z2501⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z7033,Z1977,Z1977⟩,⟨(R u62 Z2790 62),(R Z7694 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4461 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6017,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2191,Z7189,Z2191,Z2191⟩,⟨Z3107,Z7791,Z3107,Z3107⟩⟩,⟨⟨Z635,(R Z4878 u76 76),Z635,Z635⟩,⟨Z1591,(R Z6816 u52 52),Z1591,Z1591⟩,⟨(R u126 Z2390 126),(R Z7305 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3439⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5240 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1853 100),(R Z6915 u52 52),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7486 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5259 u107 107),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1858 100),Z6925,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2584 u52 52),(R Z7499 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5610 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z7044 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2815 126),Z7700,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4547,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),Z6329,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z7197,Z2210,Z2210⟩,⟨(R Z3119 u122 122),Z7798,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z647,(R Z4889 u76 76),Z647,Z647⟩,⟨(R (R Z1604 u96 96) u127 127),Z6835,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2401,Z7344,Z2401,Z2401⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5290,Z864,Z864⟩,⟨(R Z1894 u53 53),Z6965,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2640,Z7542,Z2640,Z2640⟩⟩,⟨⟨Z295,(R (R Z4015 u76 76) u107 107),Z295,Z295⟩,⟨(R Z1124 u94 94),(R (R Z5638 u32 32) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,(R Z7075 u74 74),Z2030,Z2030⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7730 u52 52),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z455,(R Z4744 u76 76),Z455,Z455⟩,⟨Z1375,(R Z6729 u52 52),Z1375,Z1375⟩,⟨(R Z2266 u36 36),Z7240,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u126 Z3302 126),Z7841,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z676,Z4968,Z676,Z676⟩,⟨(R u65 Z1704 65),Z6858,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2451 u127 127),Z7398,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,Z5456,Z954,Z954⟩,⟨Z1931,Z6988,Z1931,Z1931⟩,⟨Z2661,(R (R Z7595 u28 28) u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4320 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5753 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z7125 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z7750 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4821 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1447,Z6759,Z1447,Z1447⟩,⟨Z2330,(R Z7263 u52 52),Z2330,Z2330⟩,Z3355⟩,⟨⟨(R u7 Z714 7),Z5007,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1751 100),Z6882,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2486,Z7439,Z2486,Z2486⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R (R Z5515 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1959,Z7019,Z1959,Z1959⟩,⟨(R u117 Z2764 117),(R Z7630 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4436 u32 32) u96 96) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5797 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2159,(R Z7164 u74 74),Z2159,Z2159⟩,⟨(R u121 Z3046 121),(R (R Z7768 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z602,(R Z4861 u76 76),Z602,Z602⟩,⟨(R Z1499 u125 125),Z6789,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2362 62),Z7287,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3413⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1794 100),(R Z6898 u74 74),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2507,Z7464,Z2507,Z2507⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5263,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1862 100),Z6929,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2596,Z7513,Z2596,Z2596⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨Z1099,(R (R (R Z5617 u32 32) u96 96) u107 107),Z1099,Z1099⟩,⟨(R u7 Z1996 7),(R (R Z7051 u52 52) u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7710 u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u1 Z395 1),Z4563,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z6525 u52 52),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2242,Z7202,Z2242,Z2242⟩,⟨(R u62 Z3192 62),(R Z7821 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z653,Z4926,Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z6841 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2408,(R (R Z7360 u28 28) u52 52),Z2408,Z2408⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z899 90),Z5301,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1900 117),(R Z6972 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2645,(R Z7568 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4071 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,Z5710,Z1129,Z1129⟩,⟨(R u56 Z2050 56),(R (R Z7080 u52 52) u74 74),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2937 57),(R Z7736 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4773 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1381,(R (R Z6738 u28 28) u74 74),Z1381,Z1381⟩,⟨Z2280,Z7245,Z2280,Z2280⟩,⟨Z3321,(R Z7846 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z682,(R (R Z4981 u32 32) u96 96),Z682,Z682⟩,⟨Z1729,Z6866,Z1729,Z1729⟩,⟨Z2459,Z7412,Z2459,Z2459⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z5467,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1940,(R Z6995 u28 28),Z1940,Z1940⟩,⟨Z2665,Z7602,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4370 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5759 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R Z7137 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z550,(R (R (R Z4830 u32 32) u76 76) u96 96),Z550,Z550⟩,⟨(R Z1469 u61 61),Z6763,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2339,Z7269,Z2339,Z2339⟩,Z3375⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z6886 u74 74),Z1755,Z1755⟩,⟨Z2490,(R Z7444 u28 28),Z2490,Z2490⟩,Z3620⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3860,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u117 Z1053 117),(R Z5552 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1969,Z7024,Z1969,Z1969⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7671 u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4442 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5817,Z1235,Z1235⟩,⟨Z2164,(R Z7169 u74 74),Z2164,Z2164⟩,⟨Z3071,Z7777,Z3071,Z3071⟩⟩,⟨⟨Z621,(R (R Z4868 u76 76) u107 107),Z621,Z621⟩,⟨Z1553,Z6799,Z1553,Z1553⟩,⟨(R u62 Z2368 62),Z7291,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3422⟩,⟨⟨Z773,(R (R Z5222 u32 32) u96 96),Z773,Z773⟩,⟨(R u100 Z1846 100),Z6906,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2535 121),Z7474,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z5271,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1866 100),Z6935,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2608 u122 122),(R Z7520 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,⟨Z1105,(R (R (R Z5623 u32 32) u96 96) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R Z7061 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2863 117),(R Z7716 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z6653,Z1358,Z1358⟩,⟨Z2248,Z7222,Z2248,Z2248⟩,⟨(R u126 Z3202 126),(R Z7825 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z663,Z4930,Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z6847 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2418 63),Z7378,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z910 90),(R (R Z5433 u32 32) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u117 Z1909 117),Z6976,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2649,(R Z7586 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4203 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5718 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),(R Z7098 u74 74),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2946 57),(R Z7740 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z514,(R Z4778 u76 76),Z514,Z514⟩,⟨Z1388,(R Z6745 u74 74),Z1388,Z1388⟩,⟨Z2295,(R Z7250 u28 28),Z2295,Z2295⟩,⟨Z3333,Z7850,Z3333,Z3333⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4985 u32 32) u96 96),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1738 u36 36),(R Z6872 u52 52),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2475 u64 64),Z7419,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z971 20),Z5482,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1949,Z7003,Z1949,Z1949⟩,⟨(R u100 Z2706 100),Z7615,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4426 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5772,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R (R Z7143 u52 52) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z7760 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z557,(R (R (R Z4836 u32 32) u76 76) u96 96),Z557,Z557⟩,⟨Z1484,Z6776,Z1484,Z1484⟩,⟨(R Z2346 u125 125),Z7275,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3382⟩,⟨⟨(R u71 Z736 71),(R Z5021 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,(R Z6890 u74 74),Z1763,Z1763⟩,⟨Z2498,(R (R Z7451 u28 28) u52 52),Z2498,Z2498⟩,Z3637⟩⟩,⟨⟨⟨Z194,Z3864,Z194,Z194⟩,⟨Z1060,(R (R (R Z5599 u32 32) u96 96) u107 107),Z1060,Z1060⟩,⟨Z1974,Z7028,Z1974,Z1974⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7690 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4448 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5826,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2186 u74 74) u122 122),Z7183,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7787,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z629,(R (R Z4874 u76 76) u107 107),Z629,Z629⟩,⟨(R u63 Z1571 63),Z6811,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2384 126),Z7300,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3428⟩,⟨⟨(R Z783 u32 32),(R (R Z5237 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1850 100),Z6912,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7483,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z5283 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1870 100),Z6942,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2613,(R Z7530 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z291,(R (R (R Z3998 u32 32) u76 76) u96 96),Z291,Z291⟩,⟨Z1115,(R (R Z5630 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R Z7069 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2882 56),Z7724,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4740 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z6723,Z1370,Z1370⟩,⟨Z2255,Z7226,Z2255,Z2255⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7830 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z667,Z4956,Z667,Z667⟩,⟨(R u65 Z1698 65),Z6852,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2431,Z7389,Z2431,Z2431⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z921 20),(R (R Z5437 u32 32) u96 96),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1924,Z6981,Z1924,Z1924⟩,⟨Z2657,(R Z7591 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z4232,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5730,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),(R (R Z7118 u28 28) u74 74),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2956 121),(R Z7745 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,(R Z4806 u76 76),Z519,Z519⟩,⟨Z1392,Z6751,Z1392,Z1392⟩,⟨(R Z2319 u61 61),Z7258,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3341⟩,⟨⟨Z705,(R Z5003 u107 107),Z705,Z705⟩,⟨Z1743,Z6878,Z1743,Z1743⟩,⟨Z2481,(R Z7434 u28 28),Z2481,Z2481⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5511 u32 32) u96 96),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1953,(R Z7007 u52 52),Z1953,Z1953⟩,⟨(R u117 Z2749 117),(R Z7625 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,(R (R Z4431 u32 32) u96 96),Z334,Z334⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5790 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2145,(R Z7155 u74 74),Z2145,Z2145⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7764 u28 28) u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4853 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6782,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2354 62),(R Z7281 u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3388⟩,⟨⟨(R u71 Z745 71),Z5030,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1788 u36 36),(R Z6894 u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2502,Z7457,Z2502,Z2502⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R Z5603 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z7035,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),(R (R Z7695 u28 28) u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4462 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),Z6057,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z7191,Z2194,Z2194⟩,⟨Z3115,(R Z7792 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z638,(R Z4881 u76 76),Z638,Z638⟩,⟨(R Z1600 u96 96),(R Z6829 u28 28),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2391 126),(R Z7322 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3441⟩,⟨⟨(R Z806 u76 76),(R (R Z5241 u32 32) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1854 100),Z6916,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7488 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36419 ok36419)
