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
private def s31509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 116561923440716) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921869) (lf 8191147084731138834454) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 8191327260602071187536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 14630469643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 8486511200076538052698) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 1044949473094664218) (lf 15101206673) (lf 15101206673)) (lf 991349)) (node (node (lf 10403111059) (lf 136347495612440) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 6494019600652427411464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765561280206010400794) (lf 7674701308757696561188) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260681)) (node (node (lf 14832345243) (lf 8486340038001930223660) (lf 14832345243) (lf 14832345243)) (node (lf 14295802051) (lf 7453250294686092181516) (lf 14295802051) (lf 14295802051)) (node (lf 123710025212113) (lf 8781541988576371720240) (lf 123710025212113) (lf 123710025212113)) (lf 3227973))) (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 3288653861) (lf 15435874390) (lf 3288653861) (lf 3288653861)) (node (lf 121509793849541) (lf 7453367393773962166294) (lf 121509793849541) (lf 121509793849541)) (lf 130857723248810)) (node (node (lf 647185) (lf 1026943869671735392) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 118759604789336) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076869) (lf 7305703374689027883040) (lf 51133264076869) (lf 51133264076869)) (lf 16577781943)) (node (node (lf 47830836371475) (lf 8412490002516081475612) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015911276699) (lf 7969849198544423469064) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 7305703377987562766374) (lf 6241869909) (lf 6241869909)) (lf 3227927)) (node (node (lf 6375596055) (lf 954857684774584364) (lf 6375596055) (lf 6375596055)) (node (lf 12027664488512300269574) (lf 7674701295563557027852) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397716005126304) (lf 891820490707484740) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178833))) (node (node (node (lf 11074084997) (lf 5771558923) (lf 11074084997) (lf 11074084997)) (node (lf 12550774955) (lf 9150539935839179931724) (lf 12550774955) (lf 12550774955)) (node (lf 6376005711) (lf 6125039693076896153626) (lf 6376005711) (lf 6376005711)) (lf 15906480301)) (node (node (lf 1695903) (lf 1026915279751708696) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 6493929528659879837704) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 1044939577892519968) (lf 48934106488855) (lf 48934106488855)) (lf 1153058410315186392)) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 6493929530858903093260) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832804045) (lf 7674701309857208188966) (lf 14832804045) (lf 14832804045)) (lf 3277089)) (node (node (lf 53328528777233) (lf 102266795671606) (lf 53328528777233) (lf 53328528777233)) (node (lf 15637995657) (lf 6125012669280108625942) (lf 15637995657) (lf 15637995657)) (node (lf 1876069) (lf 972891881070067792) (lf 1876069) (lf 1876069)) (lf 3277145))) (node (node (node (lf 1122313) (lf 1008906381149601846) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 9150566961834990714964) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 7010555466210603302938) (lf 16040714439) (lf 16040714439)) (lf 974965)) (node (node (lf 11879456909) (lf 16643981336) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 7969714090555602108424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 7969759141945038684196) (lf 53332287332377) (lf 53332287332377)) (lf 210014640521278)) (node (node (lf 8043492070650799079562) (lf 9150539909450900865052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 8781343810401557757964) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 127555698245674) (lf 123710025195679) (lf 123710025195679)) (lf 3440941)) (node (node (lf 11208532131) (lf 1026920777310191670) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766004360) (lf 7674584207470803320854) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 131407277777123) (lf 7969930293024530235454) (lf 131407277777123) (lf 131407277777123)) (lf 3514795)))) (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 125358016593996) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 891813891356016662) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 8781650096957661364312) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293082253) (lf 15301927012) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 9150612004428334268512) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 6493992592248802672672) (lf 6107603027) (lf 6107603027)) (lf 991351)) (node (node (lf 14161240211) (lf 1117012562409111576) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 7674638242969750470664) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 7674737337554715590692) (lf 121510733373595) (lf 121510733373595)) (lf 3244301)) (node (node (lf 121506840682637) (lf 119858310889516) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295867589) (lf 7010555458514021908492) (lf 14295867589) (lf 14295867589)) (node (lf 141302345490641) (lf 8191327243009885143088) (lf 141302345490641) (lf 141302345490641)) (lf 3260743))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 162730942447652) (lf 126458467762266) (lf 162730942447652) (lf 162730942447652)) (node (lf 114912724033677) (lf 7969885235038023893014) (lf 114912724033677) (lf 114912724033677)) (lf 1941613)) (node (node (lf 1187979) (lf 918820090991050776) (lf 1187979) (lf 1187979)) (node (lf 401453) (lf 936859781019861066) (lf 401453) (lf 401453)) (node (lf 12544308438262509879364) (lf 1044931881311010848) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 206716307161204)) (node (node (lf 84023517546408279781031942) (lf 7822239228152575868956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454618) (lf 8191246156226359771144) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321741) (lf 8781442903887011250214) (lf 6510321741) (lf 6510321741)) (lf 3522841)) (node (node (lf 12819112095) (lf 981879282807259180) (lf 12819112095) (lf 12819112095)) (node (lf 15503777987) (lf 7674737324360576057356) (lf 15503777987) (lf 15503777987)) (node (lf 6913040483) (lf 127556503666756) (lf 6913040483) (lf 6913040483)) (lf 3342673))) (node (node (node (lf 13221601413) (lf 10469212171) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 8412697194487219961932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 1044923084815204378) (lf 7449731147) (lf 7449731147)) (lf 909359)) (node (node (lf 1140957193) (lf 1008906378532012056) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 7969669054559328321544) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1044949473497317408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153058409375531192)) (node (node (lf 85231410240267290920763402) (lf 7822338307344378200092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192430) (lf 7453160222693544607756) (lf 105015844192430) (lf 105015844192430)) (node (lf 1826911) (lf 8191246172719034187814) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 10625756950164884619280) (lf 12214517814) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15638143173) (lf 6125039690877872898070) (lf 15638143173) (lf 15638143173)) (node (lf 13134604257418382180388) (lf 999917876880851032) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3440987))) (node (node (node (lf 1138699) (lf 12483387450) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 8486529211176512684116) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 909828290133966874) (lf 53331750412365) (lf 53331750412365)) (lf 974931)) (node (node (lf 14026940553) (lf 1026932871938015256) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 6493992579054663139336) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601495457816) (lf 7305703376888051138596) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3195139)) (node (node (lf 1286173) (lf 8412697168098940895260) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 7969714092754625363980) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708908190) (lf 936849889374634032) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424567)) (node (node (lf 11476983971) (lf 112162668904506) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 7010510428015306260502) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407277777063) (lf 1044953873557159998) (lf 131407277777063) (lf 131407277777063)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 119860995244116) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939109294114947140) (lf 127555698081814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040960203)) (node (node (lf 112710479093893) (lf 15435874315) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 936831193717538838) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 6494001599448057430048) (lf 5839151123) (lf 5839151123)) (lf 974951)) (node (node (lf 1286277) (lf 1035953265466703896) (lf 1286277) (lf 1286277)) (node (lf 34638576115739) (lf 891813890416492552) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410684874907) (lf 1044949473765752868) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 2214846491) (lf 136350985551916) (lf 2214846491) (lf 2214846491)) (node (lf 14295801989) (lf 1044931879968833548) (lf 14295801989) (lf 14295801989)) (node (lf 123709890896033) (lf 882809992917844030) (lf 123709890896033) (lf 123709890896033)) (lf 3195211))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 136354475212896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 7969930271034297679894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315693645)) (node (node (lf 1695889) (lf 1008892084880637976) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 6051162634893771505672) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916741) (lf 936849888300892192) (lf 14295916741) (lf 14295916741)) (lf 141303956299993)) (node (node (lf 819742003734659206) (lf 7527109337371195686940) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094124077) (lf 1044949471886704648) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 909828290939273254) (lf 6241755165) (lf 6241755165)) (lf 3277083)) (node (node (lf 14966579355) (lf 8265123224305089069100) (lf 14966579355) (lf 14966579355)) (node (lf 14564253893) (lf 8191264172823892541452) (lf 14564253893) (lf 14564253893)) (node (lf 1876195) (lf 972886383511928902) (lf 1876195) (lf 1876195)) (lf 3473749))) (node (node (node (lf 73735) (lf 11543085067) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 9150611993433217990732) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 828755800259641370) (lf 14027448523) (lf 14027448523)) (lf 7449976913)) (node (node (lf 2214731785) (lf 1008908577555300376) (lf 2214731785) (lf 2214731785)) (node (lf 12416606373) (lf 828747002958528520) (lf 12416606373) (lf 12416606373)) (node (lf 1777753) (lf 1071984265401319456) (lf 1777753) (lf 1777753)) (lf 1711431637323710524)) (node (node (lf 120407194837147) (lf 8412634117704157593628) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 6125012663782550487052) (lf 1597507) (lf 1597507)) (node (lf 53332690001951) (lf 8191327237512327004198) (lf 53332690001951) (lf 53332690001951)) (lf 3457321)) (node (node (lf 1008894837821505680) (lf 126456051843126) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564335753) (lf 7305631311597431685142) (lf 14564335753) (lf 14564335753)) (node (lf 1044961022799544484) (lf 1071978769453793374) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3244383))) (node (node (node (lf 614411) (lf 14227767303) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 1035947767908483158) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 7674701303260138422298) (lf 6510223377) (lf 6510223377)) (lf 13651122103079349665842)) (node (node (lf 1204243) (lf 1008922871206674456) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 7674584199774221926408) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 1044931881579446308) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 51129505521677) (lf 8486511165991677591580) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613893) (lf 7969732107153134878732) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 1071957878195994672) (lf 53332690018385) (lf 53332690018385)) (lf 3473723)) (node (node (lf 15235113123) (lf 123157785346106) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 8781397859094644441110) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941383) (lf 8781560015069509140550) (lf 135805726941383) (lf 135805726941383)) (lf 3408231)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 136353669906516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 7674701301061115166742) (lf 114912724082885) (lf 114912724082885)) (lf 16040878251)) (node (node (lf 7526974222789667537028) (lf 16644137080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 999887086058979360) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 1044926383752790048) (lf 14698569923) (lf 14698569923)) (lf 7986798647)) (node (node (lf 116558702723204) (lf 7527046286976412385308) (lf 116558702723204) (lf 116558702723204)) (node (lf 11584834534455803985946) (lf 127555697967112) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 990912328639266970) (lf 1044957170347261988) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326223)) (node (node (lf 2080595991) (lf 8265060173910305767468) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 936849886958714892) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345375905) (lf 972881985465417790) (lf 141302345375905) (lf 141302345375905)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 100064618266648) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 8043735291414593568844) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 1044953870872805398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941709)) (node (node (lf 1302663) (lf 918828887084204056) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 7969624018563054534664) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217476) (lf 1071957877122252832) (lf 990910679573217476) (lf 990910679573217476)) (lf 141303956185305)) (node (node (lf 48930482233353) (lf 112160655638556) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576148527) (lf 8781623031379431981064) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 127555698212902) (lf 14832853149) (lf 14832853149)) (lf 3522845)) (node (node (lf 8191210140627843104918) (lf 8412724198492798189612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638077639) (lf 1044949472155140108) (lf 15638077639) (lf 15638077639)) (node (lf 15504007363) (lf 936859785516154954) (lf 15504007363) (lf 15504007363)) (lf 3408215))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 1035944469373567060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 8191120065332397817882) (lf 13893198023) (lf 13893198023)) (lf 202317522370640)) (node (node (lf 5436088337) (lf 14630469656) (lf 5436088337) (lf 5436088337)) (node (lf 12349489316) (lf 6493974564656153624584) (lf 12349489316) (lf 12349489316)) (node (lf 66526963769431) (lf 7969741127546529169444) (lf 66526963769431) (lf 66526963769431)) (lf 17181802716)) (node (node (lf 120407194820755) (lf 8043735265026314502172) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 7453178237092054122508) (lf 5033746499) (lf 5033746499)) (node (lf 6376054863) (lf 7010555475006696325162) (lf 6376054863) (lf 6376054863)) (lf 3244331)) (node (node (lf 123156108116112) (lf 8412634131997808754742) (lf 123156108116112) (lf 123156108116112)) (node (lf 972891882010476680) (lf 6125057705276382412822) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61029808136231) (lf 1044942878440718398) (lf 61029808136231) (lf 61029808136231)) (lf 3375457))) (node (node (node (lf 1663115) (lf 1106006) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 1117015860944044118) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206735) (lf 1044943975536443418) (lf 15101206735) (lf 15101206735)) (lf 1859795)) (node (node (lf 1237139) (lf 119852807929880) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 7305658325498614562824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 127555698196516) (lf 52232909840411) (lf 52232909840411)) (lf 3383707)) (node (node (lf 10478164998020239958028) (lf 8412535047308448284716) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11953868503918561476612) (lf 7453232280287582666764) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12986944728738600517712) (lf 8191210149419573297200) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 11611185315) (lf 8265060181606887161914) (lf 11611185315) (lf 11611185315)) (node (lf 14698504387) (lf 7231916392896497319958) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394310) (lf 1044953874094030918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375473))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 13690912844) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551710789) (lf 1044931880639922198) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870067985174806694) (lf 1044953874765119568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 14630871130) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 9150593986731289870426) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 1044953871141240858) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 958565)) (node (node (lf 12013723795) (lf 1008926169741606936) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 828759097586614280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 7969849213937586257956) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326217)) (node (node (lf 121506572230797) (lf 112161729380396) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369543875) (lf 7969759128750899150860) (lf 15369543875) (lf 15369543875)) (node (lf 123710025179345) (lf 7969930285327948841008) (lf 123710025179345) (lf 123710025179345)) (lf 3162439))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 2617548809) (lf 16643981398) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871749) (lf 7674728322658879438870) (lf 130305886871749) (lf 130305886871749)) (lf 130857723052202)) (node (node (lf 253963) (lf 1035951068658057312) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 936853183950094398) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 7674638256163890004000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136356019617974)) (node (node (lf 84022336846697872777953286) (lf 8486276978811053899804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 8191210127429340741640) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869901) (lf 7674638259462424887334) (lf 6241869901) (lf 6241869901)) (lf 3277079)) (node (node (lf 6375858207) (lf 8043735273822407524396) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 7969849200743446724620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397715736690848) (lf 909834889216999492) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 123154362794008) (lf 13221568645) (lf 13221568645)) (node (lf 11745452195) (lf 1008918473160179788) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 6272613645666841002010) (lf 7449747535) (lf 7449747535)) (lf 1957999)) (node (node (lf 1695919) (lf 1035922479140667416) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 828744803935240200) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 1044942876427452448) (lf 52232641470535) (lf 52232641470535)) (lf 1153058410315186360)) (node (node (lf 32437673631771) (lf 125354795368476) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911309487) (lf 828744804203675660) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832803997) (lf 7969849215037097885734) (lf 14832803997) (lf 14832803997)) (lf 3326241)) (node (node (lf 10625473221738958618640) (lf 8264979114614571089974) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564335813) (lf 7010456384819777716246) (lf 14564335813) (lf 14564335813)) (node (lf 13134604257418382426180) (lf 999913478834339920) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342681))) (node (node (node (lf 1677860873) (lf 12482723847) (lf 1677860873) (lf 1677860873)) (node (lf 97318390292621) (lf 8412724220483030745172) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 8191147086930162090010) (lf 16040845519) (lf 16040845519)) (lf 958563)) (node (node (lf 14026940557) (lf 954875276826345496) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 8191075019440519381000) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 1044928583044513828) (lf 66526426865689) (lf 66526426865689)) (lf 210014103650366)) (node (node (lf 8043618172539944263818) (lf 981870486714236956) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235326147) (lf 6493974566855176880140) (lf 15235326147) (lf 15235326147)) (node (lf 123160269373646) (lf 7969849217236121141290) (lf 123160269373646) (lf 123160269373646)) (lf 3457325)) (node (node (lf 11476967587) (lf 8412697182392592056374) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 7969732112650693017622) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 8191291221909447508030) (lf 128108608643239) (lf 128108608643239)) (lf 3375461)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 3691307043) (lf 126457528238156) (lf 3691307043) (lf 3691307043)) (node (lf 51132727140365) (lf 936849887629803542) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712016101) (lf 1071984269159415896) (lf 16712016101) (lf 16712016101))) (node (node (lf 112710479126669) (lf 15301640203) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 999873891919446024) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 7674584212968361459744) (lf 5704933395) (lf 5704933395)) (lf 8121147495)) (node (node (lf 1286291) (lf 1026943867054456856) (lf 1286291) (lf 1286291)) (node (lf 34638710399027) (lf 7969786148149640167432) (lf 34638710399027) (lf 34638710399027)) (node (lf 122610245066955) (lf 8781541981979301953572) (lf 122610245066955) (lf 122610245066955)) (lf 3260685)) (node (node (lf 14832345229) (lf 123156845821996) (lf 14832345229) (lf 14832345229)) (node (lf 15369609413) (lf 7453277316283856453644) (lf 15369609413) (lf 15369609413)) (node (lf 123710025113761) (lf 1044953872617635888) (lf 123710025113761) (lf 123710025113761)) (lf 3293511))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 162730942447624) (lf 136354072559706) (lf 162730942447624) (lf 162730942447624)) (node (lf 121510062301325) (lf 8191246163922941165590) (lf 121510062301325) (lf 121510062301325)) (lf 893029)) (node (node (lf 1187975) (lf 954848888546885656) (lf 1187975) (lf 1187975)) (node (lf 401425) (lf 999910175803162698) (lf 401425) (lf 401425)) (node (lf 12544308438262711230532) (lf 855785095008075808) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1693419988264583256)) (node (node (lf 86871553228934) (lf 8264961085922410414108) (lf 86871553228934) (lf 86871553228934)) (node (lf 104466155389082) (lf 8781541966586139164680) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510321693) (lf 855785095410728998) (lf 6510321693) (lf 6510321693)) (lf 3162395)) (node (node (lf 14966595743) (lf 1008900880974135340) (lf 14966595743) (lf 14966595743)) (node (lf 15503843527) (lf 8191246158425383026700) (lf 15503843527) (lf 15503843527)) (node (lf 6778806339) (lf 1071964475802632260) (lf 6778806339) (lf 6778806339)) (lf 3375445))) (node (node (node (lf 1351813) (lf 837764098019508268) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 9150566957436944203852) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7674584209669826576410) (lf 6375989319) (lf 6375989319)) (lf 16040911055)) (node (node (lf 2214731789) (lf 1026920777309929496) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 8191029983444245594120) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 8191327234213792120864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 893021)) (node (node (lf 85232590831888008332066826) (lf 918820091662532636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192414) (lf 7674521151578461880332) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332690034775) (lf 8781541983078813581350) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 123705863954589) (lf 119858981978166) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564237449) (lf 6493974572352735019030) (lf 14564237449) (lf 14564237449)) (node (lf 128108474179749) (lf 127557845844056) (lf 128108474179749) (lf 128108474179749)) (lf 3473755))) (node (node (node (lf 106507) (lf 918836587893719098) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 9150611997831264501844) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465229) (lf 936849887898239002) (lf 5436465229) (lf 5436465229)) (lf 811091)) (node (node (lf 11879587985) (lf 1035940071326973976) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 828752500516749320) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987498008) (lf 7674638258362913259556) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3227907)) (node (node (lf 18143888236557) (lf 8486484144393913319452) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1044923083875680268) (lf 14161633475) (lf 14161633475)) (node (lf 123160269275294) (lf 972878686393663536) (lf 123160269275294) (lf 123160269275294)) (lf 3522871)) (node (node (lf 12013854883) (lf 116560715481146) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 7674593214670058078230) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526599) (lf 1044957172092092478) (lf 131407143526599) (lf 131407143526599)) (lf 3506533)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 123159530176596) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947084) (lf 1071957876451164182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040960171)) (node (node (lf 112711552835717) (lf 16643981319) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 936833392740794394) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 828753601639006240) (lf 14698586323) (lf 14698586323)) (lf 974935)) (node (node (lf 14295474309) (lf 1117018059967332376) (lf 14295474309) (lf 14295474309)) (node (lf 34638576050203) (lf 936849886690279432) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867210) (lf 8781587017975575740452) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244303)) (node (node (lf 2214846487) (lf 7822338316140471222316) (lf 2214846487) (lf 2214846487)) (node (lf 15369543813) (lf 855785093665898508) (lf 15369543813) (lf 15369543813)) (node (lf 141302345441489) (lf 891817192172601406) (lf 141302345441489) (lf 141302345441489)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 126459138850916) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707800064226900869260) (lf 8191291199919214952470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315693613)) (node (node (lf 1302667) (lf 1026906483658555416) (lf 1302667) (lf 1302667)) (node (lf 11879694480) (lf 6272523563778688778248) (lf 11879694480) (lf 11879694480)) (node (lf 14832836821) (lf 972878685319921696) (lf 14832836821) (lf 14832836821)) (lf 141303956299961)) (node (node (lf 18143619768329) (lf 8264979100320919928860) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094124061) (lf 8781587002582412951560) (lf 4094124061) (lf 4094124061)) (node (lf 15101305051) (lf 936849888703545382) (lf 15101305051) (lf 15101305051)) (lf 3391773)) (node (node (lf 12819095703) (lf 8412697176895033917484) (lf 12819095703) (lf 12819095703)) (node (lf 15637995717) (lf 1044946173620207628) (lf 15637995717) (lf 15637995717)) (node (lf 15369789635) (lf 999907981276201030) (lf 15369789635) (lf 15369789635)) (lf 3490133))) (node (node (node (lf 188423) (lf 1008900883859898412) (lf 188423) (lf 188423)) (node (lf 33538124898317) (lf 981901273039814740) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448519) (lf 7010528444612839030810) (lf 14027448519) (lf 14027448519)) (lf 7449976881)) (node (node (lf 3288473609) (lf 13690830872) (lf 3288473609) (lf 3288473609)) (node (lf 1515699) (lf 8191047997842755108872) (lf 1515699) (lf 1515699)) (node (lf 53332287348821) (lf 828753601907441700) (lf 53332287348821) (lf 53332287348821)) (lf 2105581)) (node (node (lf 102814874558611) (lf 8486421093999130017820) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 6272586616372495335436) (lf 4765294659) (lf 4765294659)) (node (lf 6510338127) (lf 1044953871946547238) (lf 6510338127) (lf 6510338127)) (lf 3522857)) (node (node (lf 123156108132508) (lf 136351656640566) (lf 123156108132508) (lf 123156108132508)) (node (lf 15638077577) (lf 7674566193072293806102) (lf 15638077577) (lf 15638077577)) (node (lf 1062975421309026468) (lf 130857454469230) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277151))) (node (node (node (lf 1155211) (lf 14228185172) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1117012562409111638) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 7969849208440028119066) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2023651)) (node (node (lf 1812127763) (lf 1026937269984591896) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 7969732104954111623176) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 855785095276511268) (lf 16711950553) (lf 16711950553)) (lf 3482023)) (node (node (lf 10478164998020239958042) (lf 9150593952646429409308) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 55531042021443) (lf 1044925282898968588) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018337) (lf 7453340386469849055280) (lf 53332690018337) (lf 53332690018337)) (lf 3506491)) (node (node (lf 8338730055520019054755) (lf 125356808634426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 6494019608349008805910) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941351) (lf 7969930297422576746566) (lf 135805726941351) (lf 135805726941351)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 14630469718) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 7969849206241004863510) (lf 121510062301387) (lf 121510062301387)) (lf 16040681643)) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 101166210785318) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 7010528447911373914144) (lf 14698569875) (lf 14698569875)) (lf 7986667575)) (node (node (lf 1237015) (lf 7822194192156302082076) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 1071957875511640072) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 999919527894007962) (lf 828755801064947750) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424531)) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 972878683977744396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005191888) (lf 999903583229689918) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440973))) (node (node (node (lf 4630814725) (lf 1105944) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 8265096220299510841420) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 8781623039076013375510) (lf 1695823) (lf 1695823)) (lf 1941677)) (node (node (lf 1433735) (lf 954857684640038936) (lf 1433735) (lf 1433735)) (node (lf 3959840803) (lf 5903633718300100444168) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587207) (lf 7674701306558673305632) (lf 48934106587207) (lf 48934106587207)) (lf 141303956185273)) (node (node (lf 1261056276323049494) (lf 116558702215196) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4228341815) (lf 1044957168468213768) (lf 4228341815) (lf 4228341815)) (node (lf 15101305045) (lf 1071957877524906022) (lf 15101305045) (lf 15101305045)) (lf 3178785)) (node (node (lf 1318945) (lf 9150593961442522431532) (lf 1318945) (lf 1318945)) (node (lf 14027382921) (lf 1044957168736649228) (lf 14027382921) (lf 14027382921)) (node (lf 15504007331) (lf 999910180299456586) (lf 15504007331) (lf 15504007331)) (lf 3424599))) (node (node (node (lf 1237127) (lf 12214255627) (lf 1237127) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 1117009263874195540) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966972619) (lf 1044928582373425178) (lf 14966972619) (lf 14966972619)) (lf 202317522370608)) (node (node (lf 5436219409) (lf 15033171992) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 828750301493461000) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 1044926384021225508) (lf 53332287348761) (lf 53332287348761)) (lf 7449862207)) (node (node (lf 120409073901723) (lf 8265096193911231774748) (lf 120409073901723) (lf 120409073901723)) (node (lf 6644359235) (lf 7674539165976971395084) (lf 6644359235) (lf 6644359235)) (node (lf 6376054815) (lf 7969786166841337839658) (lf 6376054815) (lf 6376054815)) (lf 3309867)) (node (node (lf 1335331) (lf 8412670160794827784246) (lf 1335331) (lf 1335331)) (node (lf 1044949476048404616) (lf 6272631657866327261206) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13208400242012121219142) (lf 7969885257028256448574) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408225))) (node (node (node (lf 1155085) (lf 704523) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 1117018059967332438) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206733) (lf 7674755346455666966554) (lf 15101206733) (lf 15101206733)) (lf 1859763)) (node (node (lf 1269907) (lf 123151745466392) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925158) (lf 7674593206973476683784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625001034) (lf 1071957877390688292) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178761)) (node (node (lf 10805813403) (lf 102266124582956) (lf 10805813403) (lf 10805813403)) (node (lf 11953940561512599404548) (lf 8191102043237306908684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944728738600517664) (lf 1044939578966261808) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3547567)) (node (node (lf 125905692565667) (lf 1008908577555529786) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 7305703369191469744150) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394278) (lf 8781623065464292442182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 119860458373196) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 8781442895090918227990) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835916005) (lf 1044957173300052048) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017446539126980612) (lf 15033491552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 8486529214475047567450) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 8781650062872800903194) (lf 1728595) (lf 1728595)) (lf 958549)) (node (node (lf 14161207443) (lf 1026940568519524376) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 7010555456314998652936) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350219) (lf 8191210142822503530532) (lf 122610379350219) (lf 122610379350219)) (lf 3178765)) (node (node (lf 10805813389) (lf 116559775957036) (lf 10805813389) (lf 10805813389)) (node (lf 117111747289283) (lf 8191120057635816423436) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345490649) (lf 8191291214212866113584) (lf 141302345490649) (lf 141302345490649)) (lf 3211591))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 3288653833) (lf 123159932829786) (lf 3288653833) (lf 3288653833)) (node (lf 112713566560397) (lf 8191237156723686408214) (lf 112713566560397) (lf 112713566560397)) (lf 129757540335786)) (node (node (lf 647199) (lf 819740897712504856) (lf 647199) (lf 647199)) (node (lf 3288719405) (lf 936857581996605510) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262711230546) (lf 7969786161343779700768) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2039929)) (node (node (lf 84023517438318590189256710) (lf 100066027552796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816351084699) (lf 1044939576281907208) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869853) (lf 7969786164642314584102) (lf 6241869853) (lf 6241869853)) (lf 3326231)) (node (node (lf 10805829787) (lf 8265096202707324796972) (lf 10805829787) (lf 10805829787)) (node (lf 12027736550504854511622) (lf 1044939576550342668) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9445746396616225063072) (lf 936856486981271620) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3244369))) (node (node (node (lf 1155205) (lf 126452897726488) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 1026932871938097228) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 7010483408616565243930) (lf 5302214727) (lf 5302214727)) (lf 909415)) (node (node (lf 7600842271574581133446) (lf 1116987273641295896) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 7010438362724686807048) (lf 1466515) (lf 1466515)) (node (lf 65427317907527) (lf 1044943975939096608) (lf 65427317907527) (lf 65427317907527)) (lf 1153058410315055288)) (node (node (lf 32437539397651) (lf 126454307012636) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911309471) (lf 7010438364923710062604) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832738461) (lf 8191210143922015158310) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 87046200935750735069642768) (lf 112162400469046) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638077637) (lf 7674539171474529533974) (lf 15638077637) (lf 15638077637)) (node (lf 13134604257418382426148) (lf 127557308973136) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3359067))) (node (node (node (lf 9739988966106397196292) (lf 12483354682) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577771) (lf 8486511196778003169364) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 855785094605422618) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958515)) (node (node (lf 10805715081) (lf 112155958018072) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 1044923083607244808) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769369) (lf 828759099465662500) (lf 66526963769369) (lf 66526963769369)) (lf 17249018081)) (node (node (lf 8043618171440365453450) (lf 1008892084881113116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 828750301761896460) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708908190) (lf 855785096081817648) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522861)) (node (node (lf 12013838499) (lf 8412724203990356328502) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 6494001593950499291158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726957799) (lf 1044949475510583358) (lf 135805726957799) (lf 135805726957799)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 6912663591) (lf 136353133035596) (lf 6912663591) (lf 6912663591)) (node (lf 59928820162573) (lf 972878684648833046) (lf 59928820162573) (lf 59928820162573)) (node (lf 136355080093924) (lf 1071984269562069086) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552868493) (lf 15301959780) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 792710508083281932) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 7969732118148251156512) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 14295474323) (lf 1035951066443415576) (lf 14295474323) (lf 14295474323)) (node (lf 34638710399019) (lf 1044931879700398088) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610245066907) (lf 7969930278730879074340) (lf 122610245066907) (lf 122610245066907)) (lf 3326221)) (node (node (lf 990879889489084556) (lf 125355869110316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931077) (lf 7969786150348663422988) (lf 13758931077) (lf 13758931077)) (node (lf 141302345490593) (lf 1044957171152568368) (lf 141302345490593) (lf 141302345490593)) (lf 3342663))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 162730942431240) (lf 125359358771296) (lf 162730942431240) (lf 162730942431240)) (node (lf 130306155323533) (lf 8781541974282720559126) (lf 130306155323533) (lf 130306155323533)) (lf 893005)) (node (node (lf 1302673) (lf 85767678558232) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 999913474338046032) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564368595) (lf 882806692772347936) (lf 14564368595) (lf 14564368595)) (lf 206716307144792)) (node (node (lf 100065692762246) (lf 8486322014807327686684) (lf 100065692762246) (lf 100065692762246)) (node (lf 102816283967642) (lf 7969930263337716285448) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820749) (lf 882806693175001126) (lf 6241820749) (lf 6241820749)) (lf 3195163)) (node (node (lf 10671579287) (lf 1026915279752052780) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 1044943974596919308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778806307) (lf 909835988728627270) (lf 6778806307) (lf 6778806307)) (lf 3391829))) (node (node (node (lf 1613957) (lf 11543085063) (lf 1613957) (lf 1613957)) (node (lf 26941055131685) (lf 8412724216084984234060) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 828753601236353050) (lf 7449731143) (lf 7449731143)) (lf 16040911023)) (node (node (lf 3288473613) (lf 1035927976698888216) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1044917586049024008) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1044953871543894048) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 892989)) (node (node (lf 85232590957989897410068490) (lf 8043699236229295472668) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844126878) (lf 7969669056758351577100) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510338139) (lf 7969930279830390702118) (lf 6510338139) (lf 6510338139)) (lf 3408169)) (node (node (lf 123705863938193) (lf 123157516910646) (lf 123705863938193) (lf 123705863938193)) (node (lf 15637979273) (lf 828750302432985110) (lf 15637979273) (lf 15637979273)) (node (lf 1062977070778040516) (lf 1071975470918910040) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490139))) (node (node (node (lf 221195) (lf 13690830855) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 9150621005030519259220) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223439) (lf 972878684917268506) (lf 6510223439) (lf 6510223439)) (lf 811059)) (node (node (lf 14027071633) (lf 1117004865827602456) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 7010501413119470108680) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 7969786163542802956324) (lf 15101272277) (lf 15101272277)) (lf 3318163)) (node (node (lf 33537319477275) (lf 9150566931048665137180) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235375299) (lf 7010501415318493364236) (lf 15235375299) (lf 15235375299)) (node (lf 122610177917086) (lf 999900284157935664) (lf 122610177917086) (lf 122610177917086)) (lf 3359035)) (node (node (lf 15235080355) (lf 12482953274) (lf 15235080355) (lf 15235080355)) (node (lf 13893214411) (lf 7969741119849947774998) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526567) (lf 7674737355146901635140) (lf 131407143526567) (lf 131407143526567)) (lf 3539301)))) (node (node (node (node (lf 548899) (lf 3506553) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 125358553464916) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 7231979443291280621590) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906660523)) (node (node (lf 112711552966797) (lf 16644104312) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 855771897982861344) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 7674593220167616217120) (lf 14295916739) (lf 14295916739)) (lf 974903)) (node (node (lf 1745053) (lf 1117019159478976536) (lf 1745053) (lf 1745053)) (node (lf 11584834534455804051498) (lf 972878683709308936) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 999920078253867162) (lf 8191327236412815376420) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260687)) (node (node (lf 4228128799) (lf 918828887755554860) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 882806691430170636) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 909831590682116158) (lf 123709622460577) (lf 123709622460577)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702001000833034) (lf 136354743648356) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8707854109071898132620) (lf 1044949472826228758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315497005)) (node (node (lf 1433739) (lf 1035913683047514136) (lf 1433739) (lf 1433739)) (node (lf 11879678096) (lf 6493884492663606050824) (lf 11879678096) (lf 11879678096)) (node (lf 14564368581) (lf 999900283084193824) (lf 14564368581) (lf 14564368581)) (lf 136905775456441)) (node (node (lf 48930482233367) (lf 8412553052910864777244) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094009373) (lf 8191327221019652587528) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 972878685722574886) (lf 14832853205) (lf 14832853205)) (lf 3440925)) (node (node (lf 14966579351) (lf 8486484153190006341676) (lf 14966579351) (lf 14966579351)) (node (lf 13356277897) (lf 8781559983183671934988) (lf 13356277897) (lf 13356277897)) (node (lf 15369789603) (lf 127556637884486) (lf 15369789603) (lf 15369789603)) (lf 3539285))) (node (node (node (lf 319495) (lf 1026915279751708679) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1008922871206690900) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 7674611231267590848538) (lf 14966989007) (lf 14966989007)) (lf 7449747505)) (node (node (lf 5435957257) (lf 14227767320) (lf 5435957257) (lf 5435957257)) (node (lf 1466533) (lf 6051252706886319079432) (lf 1466533) (lf 1466533)) (node (lf 66526426882133) (lf 7305658340891777351716) (lf 66526426882133) (lf 66526426882133)) (lf 2105565)) (node (node (lf 120407060603027) (lf 9150503880653881835548) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 828747003226963980) (lf 5033730115) (lf 5033730115)) (node (lf 6376087639) (lf 1044957170481479718) (lf 6376087639) (lf 6376087639)) (lf 3162411)) (node (node (lf 1008894837821505680) (lf 7822338321638029361206) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638143113) (lf 7969714098252183502870) (lf 15638143113) (lf 15638143113)) (node (lf 1062977070777794724) (lf 7969876249829001691198) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3318163))) (node (node (node (lf 1269899) (lf 14227767307) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 1026943867054456918) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448525) (lf 7674737332057157451802) (lf 14027448525) (lf 14027448525)) (lf 2023635)) (node (node (lf 3422740499) (lf 1035944469373550616) (lf 3422740499) (lf 3422740499)) (node (lf 100617327796375) (lf 1044925282630533128) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007636) (lf 891813892295540772) (lf 136354476007636) (lf 136354476007636)) (lf 3514795)) (node (node (lf 85837127663781805736280076) (lf 100067101294636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042086981) (lf 828753600296828940) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 7674701315354766327856) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 828759098526138390) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 8191291226307494019142) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 15033172054) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323595) (lf 8191210135125922136086) (lf 130306155323595) (lf 130306155323595)) (lf 15235375275)) (node (node (lf 7527046286980976582794) (lf 116557292945492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 999895882152001584) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 828759099197227040) (lf 981901281160872082) (lf 981901281160872082)) (lf 16712130791)) (node (node (lf 47830836387863) (lf 8043555121041219354652) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834533905444192282) (lf 7305766411889671651336) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810525) (lf 7010528451209908797478) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 6375596059) (lf 8486421102795223040044) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 127555697999884) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 127556101013566) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 196619) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 8412670172889455689804) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1044957169407737878) (lf 5436465227) (lf 5436465227)) (lf 15906676941)) (node (node (lf 1695879) (lf 94563771711512) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 6051207670890045292552) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 7969849211738563002400) (lf 52232775721031) (lf 52232775721031)) (lf 141303956054201)) (node (node (lf 1261056275853262856) (lf 10469687324) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4228341791) (lf 6051207673089068548108) (lf 4228341791) (lf 4228341791)) (node (lf 15101305037) (lf 7231979452087373643814) (lf 15101305037) (lf 15101305037)) (lf 3211553)) (node (node (lf 53328528793629) (lf 8486529189186280128556) (lf 53328528793629) (lf 53328528793629)) (node (lf 15638143175) (lf 8781650055176219508748) (lf 15638143175) (lf 15638143175)) (node (lf 1859779) (lf 127556906319946) (lf 1859779) (lf 1859779)) (lf 3490135))) (node (node (node (lf 1368199) (lf 12214951990) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 8265123246295321624660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714443) (lf 8781415875692177211418) (lf 16040714443) (lf 16040714443)) (lf 1657385143260282928)) (node (node (lf 9731940489) (lf 15301640216) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 7010483398720960593928) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 7010528450110397169700) (lf 66526426882073) (lf 66526426882073)) (lf 210014640652382)) (node (node (lf 120409073868947) (lf 8412670146501176623132) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 8191048000041778364428) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 1044931881982099498) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326251)) (node (node (lf 2885984291) (lf 8486457137089800208438) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874094915720) (lf 6493992586751244533782) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13208400242012121219110) (lf 8191246185913173721150) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440993))) (node (node (node (lf 42333143932933) (lf 1138774) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 1117019159478976598) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 7969930273233320935450) (lf 14027432081) (lf 14027432081)) (lf 1728691)) (node (node (lf 1466515) (lf 125351037157400) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651925142) (lf 7969741112153366380552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625000986) (lf 7231979450987862016036) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211529)) (node (node (lf 121506840682651) (lf 7527109346167288709164) (lf 121506840682651) (lf 121506840682651)) (node (lf 11953940565910645915652) (lf 828755799320117260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 12986944728738600452128) (lf 7969885249331675054128) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178821)) (node (node (lf 15369281699) (lf 1026922976333447226) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 7674638250666331865110) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 1044957172628963398) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 123158993305676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140421) (lf 855785094336987158) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257893) (lf 1044957173836922968) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000834017453136398098442) (lf 15033171979) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 9150612001129799385178) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 6125057710773940551712) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 12013756563) (lf 1035947767908483096) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 7305703361494888349704) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 1044939578160955428) (lf 122610379350171) (lf 122610379350171)) (lf 3195149)) (node (node (lf 14832378013) (lf 11543429164) (lf 14832378013) (lf 14832378013)) (node (lf 125908377182403) (lf 1044928581433901068) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025179297) (lf 1044949474571059248) (lf 123710025179297) (lf 123710025179297)) (lf 3227975))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 125358956118106) (lf 3288637449) (lf 3288637449)) (node (lf 121509793849485) (lf 7674737329858134196246) (lf 121509793849485) (lf 121509793849485)) (lf 130857051963562)) (node (node (lf 81605370723245044590002182) (lf 10469212184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 401455) (lf 999907976779907142) (lf 401455) (lf 401455)) (node (lf 12544308436063486623812) (lf 8191147090228696973344) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1693419988264583256)) (node (node (lf 84023517546408279848181766) (lf 7527091322972686172188) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155454634) (lf 7674737322161552801800) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321749) (lf 1044931881713664038) (lf 6510321749) (lf 6510321749)) (lf 3424537)) (node (node (lf 10805829783) (lf 8412670155297269645356) (lf 10805829783) (lf 10805829783)) (node (lf 13893165251) (lf 7453376395475658784780) (lf 13893165251) (lf 13893165251)) (node (lf 1859683) (lf 999906881764573252) (lf 1859683) (lf 1859683)) (lf 3260753))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 8265123241897275113548) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 7674566195271317061658) (lf 6375989323) (lf 6375989323)) (lf 909391)) (node (node (lf 1187857) (lf 12214255640) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 7674521149379438624776) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1044946174962384928) (lf 52232641372183) (lf 52232641372183)) (lf 1121531562716496056)) (node (node (lf 50031738724379) (lf 136349911810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 860289795624386718) (lf 7231799293808627335180) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8265136760400524181660) (lf 1044939578295173158) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227943)) (node (node (lf 10625756950164884652048) (lf 116560447045686) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027366537) (lf 6051252714582900473878) (lf 14027366537) (lf 14027366537)) (node (lf 13134604253569890156580) (lf 1071971072872398928) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391835))) (node (node (node (lf 79174032212100) (lf 12482723851) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 9150593983432754987092) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 882806692369694746) (lf 1712209) (lf 1712209)) (lf 974947)) (node (node (lf 11879456905) (lf 1008918473160097816) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 6272631650169745866760) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565912) (lf 7010555471708161441828) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 17249009888)) (node (node (lf 8043618172539877081226) (lf 8265123215508996046876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 7453205258689818394636) (lf 14161600707) (lf 14161600707)) (node (lf 123160269373598) (lf 891813893100847152) (lf 123160269373598) (lf 123160269373598)) (lf 3359031)) (node (node (lf 15235063971) (lf 8486511180285328752694) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 828753600967917590) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777095) (lf 8191327250706466537534) (lf 131407277777095) (lf 131407277777095)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 14227783764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458639373) (lf 999900282413105174) (lf 51132458639373) (lf 51132458639373)) (lf 16040960227)) (node (node (lf 95118293049477) (lf 15436144742) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 999876090942701580) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 1044925284241145888) (lf 5839151171) (lf 5839151171)) (lf 8121147447)) (node (node (lf 1745043) (lf 1117015860944044056) (lf 1745043) (lf 1745043)) (node (lf 34638710399003) (lf 855785093397463048) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 8191291207615796346916) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 8191147079233580695564) (lf 15369674949) (lf 15369674949)) (node (lf 123709890961569) (lf 1071984266475061296) (lf 123709890961569) (lf 123709890961569)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 7674755344256643710998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 892973)) (node (node (lf 1433745) (lf 981870486713761816) (lf 1433745) (lf 1433745)) (node (lf 11879694508) (lf 5534653800828964536328) (lf 11879694508) (lf 11879694508)) (node (lf 14832804051) (lf 891813892027105312) (lf 14832804051) (lf 14832804051)) (lf 141303956300009)) (node (node (lf 100066162565254) (lf 102265050841116) (lf 100066162565254) (lf 100066162565254)) (node (lf 855786745484361882) (lf 8191291192222633558024) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820701) (lf 891813892429758502) (lf 6241820701) (lf 6241820701)) (lf 3244315)) (node (node (lf 12819095707) (lf 1116987273641639980) (lf 12819095707) (lf 12819095707)) (node (lf 14027382981) (lf 7969903243938975268876) (lf 14027382981) (lf 14027382981)) (node (lf 15504023779) (lf 936857586492899398) (lf 15504023779) (lf 15504023779)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 11543830572) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 9150593979034708475980) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 6494019610548032061466) (lf 7449862223) (lf 7449862223)) (lf 131407076245678)) (node (node (lf 5435957261) (lf 12482723864) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 8781325793804024987656) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 1044957170078826528) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 761917)) (node (node (lf 102815008792731) (lf 8265060165114212745244) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015575691422) (lf 8191029985643268849676) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338135) (lf 1044949473899970598) (lf 6510338135) (lf 6510338135)) (lf 3424553)) (node (node (lf 88521290514576) (lf 125356540198966) (lf 88521290514576) (lf 88521290514576)) (node (lf 15638143185) (lf 7010483406417541988374) (lf 15638143185) (lf 15638143185)) (node (lf 1062977070778040484) (lf 127558248497246) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539291))) (node (node (node (lf 352267) (lf 13690830859) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1026940568519524438) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223437) (lf 127555698114586) (lf 6510223437) (lf 6510223437)) (lf 679987)) (node (node (lf 14027202705) (lf 116554004594712) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669479) (lf 7305649318299359805448) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 8191147092427720228900) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 33537319477261) (lf 8412724189696705167388) (lf 33537319477261) (lf 33537319477261)) (node (lf 8338874188302428700867) (lf 7674584201973245181964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 127555698294832) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 8191102048734865047574) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 7674755370644922777670) (lf 127008828350631) (lf 127008828350631)) (lf 3359079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 126458065109076) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114897932) (lf 7305766419586253045782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906463915)) (node (node (lf 6346382602072256233604) (lf 16643981323) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 936836691275677728) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 7969741125347505913888) (lf 14295916691) (lf 14295916691)) (lf 7986798679)) (node (node (lf 1745029) (lf 94568469331996) (lf 1745029) (lf 1745029)) (node (lf 11584834534455804051482) (lf 999900281473581064) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 999920078253801626) (lf 1044953871812329508) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293455)) (node (node (lf 6375612447) (lf 8043699245025388494892) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 909828289194442764) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441441) (lf 936853188446388286) (lf 141302345441441) (lf 141302345441441)) (lf 3375437))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 136354877866086) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854107422429315212) (lf 8191327228716233981974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941733)) (node (node (lf 1695883) (lf 11543085080) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 7453115184498247565320) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 127555698163744) (lf 14832804037) (lf 14832804037)) (lf 136905775325369)) (node (node (lf 48929945346057) (lf 8486340029205837201436) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 1044953869933281288) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 999900283486847014) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 14966841503) (lf 9150566939844758159404) (lf 14966841503) (lf 14966841503)) (node (lf 14564335815) (lf 8191291194421656813580) (lf 14564335815) (lf 14564335815)) (node (lf 1892579) (lf 1071965575314260038) (lf 1892579) (lf 1892579)) (lf 3359063))) (node (node (node (lf 581639) (lf 837769595577647158) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 1026937269984608340) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730831) (lf 7969759136447480545306) (lf 16040730831) (lf 16040730831)) (lf 7315529777)) (node (node (lf 3288604689) (lf 704536) (lf 3288604689) (lf 3288604689)) (node (lf 1515685) (lf 6125039683181291503624) (lf 1515685) (lf 1515685)) (node (lf 48934106603545) (lf 7674593222366639472676) (lf 48934106603545) (lf 48934106603545)) (lf 1941725)) (node (node (lf 120409073885339) (lf 954848888681562140) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644342851) (lf 7305604284502109274124) (lf 6644342851) (lf 6644342851)) (node (lf 6376087631) (lf 828759099868315690) (lf 6376087631) (lf 6376087631)) (lf 3195179)) (node (node (lf 123156108132496) (lf 8265060179407863906358) (lf 123156108132496) (lf 123156108132496)) (node (lf 1044953874766020804) (lf 1044923084546768918) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1892455) (lf 8191237178713918963774) (lf 1892455) (lf 1892455)) (lf 3342687))) (node (node (node (lf 1400971) (lf 14228217940) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 1035951066443415638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573325) (lf 8191246166121964421146) (lf 123709085573325) (lf 123709085573325)) (lf 2023603)) (node (node (lf 10109185075051814371347) (lf 1117009263874179096) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 135801968320663) (lf 828753600028393480) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 972878685588357156) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 7527091331768779194412) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55531042021381) (lf 7010510422517748121612) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332287299617) (lf 7969849220534656024624) (lf 53332287299617) (lf 53332287299617)) (lf 3309887)) (node (node (lf 6778363941) (lf 136351925076026) (lf 6778363941) (lf 6778363941)) (node (lf 14698537163) (lf 7010555464011580047382) (lf 14698537163) (lf 14698537163)) (node (lf 135805189808295) (lf 1044949476047454278) (lf 135805189808295) (lf 135805189808295)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 15301640278) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 1044939577221431318) (lf 114912724082829) (lf 114912724082829)) (lf 130857723248842)) (node (node (lf 7527046286980775231620) (lf 123154362794070) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 127555160940592) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 7231916398394055458848) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 47832447000599) (lf 8264916049926136627228) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 7674701293364533772296) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321755) (lf 828759099599880230) (lf 6510321755) (lf 6510321755)) (lf 3211543)) (node (node (lf 4228112407) (lf 9150503889449974857772) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 7453340366678639755276) (lf 56630687883331) (lf 56630687883331)) (node (lf 9445746397716005191840) (lf 1071961177267748926) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490125))) (node (node (node (lf 1122437) (lf 5771558919) (lf 1122437) (lf 1122437)) (node (lf 11611234467) (lf 8486457149184428113996) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 1071984264730230806) (lf 5436465223) (lf 5436465223)) (lf 15906676909)) (node (node (lf 1433759) (lf 1008900880973791256) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 6124994647185017716744) (lf 1499315) (lf 1499315)) (node (lf 52232775720983) (lf 8191210140623480274976) (lf 52232775720983) (lf 52232775720983)) (lf 136904835801273)) (node (node (lf 1261056276323049480) (lf 119857237147676) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 4228309039) (lf 6272568601973985820684) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 7305766428382346068006) (lf 15101304989) (lf 15101304989)) (lf 3244321)) (node (node (lf 53328528777241) (lf 9150611975841031946284) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564253833) (lf 5903651740395191353366) (lf 14564253833) (lf 14564253833)) (node (lf 1859747) (lf 1071967774337515594) (lf 1859747) (lf 1859747)) (lf 3178841))) (node (node (node (lf 1630343) (lf 954863185621057590) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 8412697198885266473044) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972615) (lf 828759098794573850) (lf 14966972615) (lf 14966972615)) (lf 202317387923504)) (node (node (lf 10805715085) (lf 15435874328) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 7674566185375712411656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 7674611236765148987428) (lf 66526963769429) (lf 66526963769429)) (lf 210014640652350)) (node (node (lf 6862900449933387776138) (lf 8486457122796149047324) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 1044919785340747788) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 972878685991010346) (lf 123710025195727) (lf 123710025195727)) (lf 3391789)) (node (node (lf 6644097059) (lf 1008906378532274230) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874766020744) (lf 7010501420816051503126) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 13208400238163494748198) (lf 1044943977952362558) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490145))) (node (node (node (lf 42334217805837) (lf 14630469639) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 8412724223781565628506) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 8191291202118238208026) (lf 123709085556881) (lf 123709085556881)) (lf 135255098540210)) (node (node (lf 1728659) (lf 126450683002904) (lf 1728659) (lf 1728659)) (node (lf 9076626847213796245654) (lf 1044926382142177288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955624935450) (lf 7305766427282834440228) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3227913)) (node (node (lf 10537361549) (lf 8412553061706957799468) (lf 10537361549) (lf 10537361549)) (node (lf 13758931139) (lf 7305676342096147333132) (lf 13758931139) (lf 13758931139)) (node (lf 12986944727638820388896) (lf 8191246178216592326704) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195205)) (node (node (lf 11611185285) (lf 8265123232001670463546) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 7969786155846221561878) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 1071984267951456326) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p31509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e41fd409f80e6027a04dc0730135086602e8218843b017410e421b80ba086a10fc05d043d092603b82489c5f01dc717413180b604c204cc0730131025e0398096813b01cc04e412b80b604aa70cc0751c31058603a816082bf01d40af416580ea05927b9c13903893dc60d3812e9edf03e4096c05b02593db62de802e9ed71b9c36c4f6981be073a7b3c64104e93d96320842e9ec716540e9458f8b1e165c36c43ad80be0eb27b0c1ab0ad91f5631d82768eef1f543bb4f5f936226a62a789a88f2b1de43ca472b90321caa7aec1a701893d6e0f082069eb302b4058856c8e2b15544f640a78e2a029a033c03d00b2019a7abc0411ca93d560208e729ea703bc22a80c49ddf3bbc0424f51852a0aca7a7c0b101860aca7a6c7830df53cee02880710dde3cea7a5c68106953d263c2879190361e4276fc077051e03123c3c0b103ad1c4e0538edf02491c3e053870f0e26206440486fb0f0e019400483a09e8f017414880c49e8b3bec0e44f43905e1b727a0c4550ad93cfe05882b29e7b00c40424f3b887a01441ac83a29e7301441d14f379dde020279ac2a106991c6638c80a69e67014409981249e6302b4797c0bf05593cb637f87a49e571c3c0534749814e1d240e44f29815a02fc1594f278676219a397c7210e5d3b4600b80a71da21ba23adc7d50eb53c9602d81b502551e0640487808f1b1de43c64f2381c20aca777ceef014d1c4638880a69da70c4c0538ed30291392605384731c921c3a790c6ff0e113c7e28f848d0a9613f2760c05d1d8108c603782309e3b3c2c114875110253c2e3408f0a9e3720bc3b7c8210edd3c66390873e9d7b016401f8ebc9e0b01647824f178f521de43864f1581c209ac1564ef580e603841358ef49e270a4410c4f118d523c3e368880d1042207a3a8c8010ea13c3605680b91dc51aae340848909c6148435546f58dea1eca760c2911d813c2e34486a89e1320bc3e3c8210f8d203e408880e8e2f1c5c0534f078f7a1f8441a47ad90421eb2782c0e71dc53c0e349854f0dc13c0615c833b062d3b6e06f8eda9dff115c0624efd835e0d32776c0dd1dd93b1605680b31d891d5e11980a71da21d5a3aac8190ea91d1e404874685d306cc174812e9df71cfc37fc8090dfd04be02d812e80cf03740334ef980a6029c76f81288edb20b43b6470790361c1a718c6e110571b44718882a9def38743f1474b8b8a19c43a587e29deb011c04b4ef390361d5a778c19102d6029c0418eef8e1e20643824eed80e600f404b46ef8f1a029c37787189dd71c4c0534ee9814e0e8c3898ee790121e1a772c0f31db93b8e01f80669dc301e422880c49dbb3b74053472190121c8276fc72110121c4a76ec7151cd2048a76dc073030a3b1238ec8190e393b1e0538ec70df51cc63fb87309db31e0c39d4ed78332048a396c81b0e593afe0568ebe9dab116c2b6478390321e0a769c72d1da3206c3884ecf8e760712766c0d70386029c3a4cec70e75058e03a81628e471c8c3fb87489d971c7440c86fa8e9720b440246ed8dda1d2a764c0e10561059e03a810102cd3b1e40c870e9d8b011404b4ec380ba0a74760c1e104311ffe02e829d03c2086a379c6f30ffd3afe057834c9d7b03940334ebb80ea059a710c45f0ad90d2e3448e2086930d2c05f83489d730e243b5c54109711bde37b876a9d6f07ac0f6867e9d6b13c4759c6090d811aae25287b30d561bd637a88149d6314ac0df857a9d5f022c21c46f990161be44158ead8d121b82755c1b71d3e0d3274cc6d10afa3a6440f4ea98d3e0c143624ea79cbe00ba752c57b0d0a121c3ee87af09493a8e0f18047040d3a8634a86e08ecf20b43b34e9f818615aa74ec5791d371eb474cc8210fb53a5e29b86d89d2b047c17047af90221eba749c04b040d1dce3e687e10ee53a463d587c5905a1f12747c0eb05591bc6378876905c13a3629f818c900f13f433887c91022201a3dbc82d0f6d3a2e2a2808b039a0632744c69b09b63a1e08f84ca9d0b0a641244e838a8218f41ca842e9d0318e429b83f3085d39fe36e8659105620b43fc4e7d8d4e39ee2bc8e79901e20443ee4e778b9a1b5c25c4e7583ca078c1964e7380b2039c0334e4586ca3912738c0ad016215a2737c45f036a1592736c0b101820742735c009000a000421f84c1074204943c48e698fee1c8a733c2c105b1399605b80bd005d398e31586830b92398636887e71022208a72fc1e503ce19fa72ec05f0d821a741d64e5b88c6031272cc0ff0939395e29e84348d8f1a743634e5581ca394e02c80669ca303e408c41d98a7a10e20e9c1d9015a074a727c4f30d91393632086d89c9703ac1594e4990321e82723c2950c9d391603c845907f5390e2cc85910db138fe2c485810db1159e03c835f1c7d158e2b380c10ac539060d5858b08aa15a271fc41908a20fea71ec20503fa00ba71dc6411c6d38e65a28135174538de2a286d89c6b13ec719c6d10f8a38c6416881c9c5f07a41244e2d8d021aa42e28e2b901a1f9641087e49c5309643b1c6d10ec620044124e278c8214f436c4e258cfa19d40d681af05f9388e23c84810189388635486df1c3f202c70ec82d1055386e340868d09ba1aaa70cc10902c1385e340868f0d55385624a8497005d384e28f854b1c23123427d44118c5a14a42084e0f841a08a2353c6810d4d) (ReplayFast.packedGroup 6 0x40843755049a092128a85ac6811e1d42ce5c9816b195542c614b81e9043542be024809a83e307bc0f8867ea15b01bc13f8716a157078410d50a98ad602b424150a79e920fa2852c5870ad5428e0778482a1430bcc098509f81c2098c04d509d835e0c8c0af509b8d221b7a84cc0eb0356031284bc28f04c242560f18248a12700ac83a8e1502314246315906a9c57172471586a8a11f196c846c6f310253fae7f583a09e133c2427e508b8c4e18e41fd508989d61f0e3e18702a10f00c42008082a10b13e41f25083833203cc0a4508185260d3a83fc7df103d41f603b8299018941ee31c8620a0f3041c75d471380a61c4a83bc04f005d41d62dc90738d4219fa838c27f03ba09341194e85835a04040984e1f86463a1215ac0e101350abe15a80af055d385e19d8e171c3e1b82837c6450cb541b670e86dc9d4b1b3c2698ea4a0d716a42e25069890e134c25247e38bba1f5c3f15063890e418a3a5c5a90e95419e2bd90658fbe20d2831c4d31e0612943d78830a0c314ec25c505f81f6057a823c53f208d10563188414a0bb12e433c85cca0b7124c75c505985320d3a82bc493097141560718482a0a718ec36c50518e361bcc32f504f81c6026a826c6c10ce6173a825c67b0ba541263d9881ea08f1b9436c50458a9a147c2bd5043901a3c2a820c7ad0fca170c33584a2882b0dd420a45038aaa140a81fc6370db140f629b86890b620fcc289861f0c86152436e503b901a1ab281cc371206f11ec7405035872a174a819c80f1e1540c6160902f84820cb2816c5b10c3d40ae19b8328a05314dc1f98512a04f14e40ab85149cef0e3c73b44ff8a9a13fa812c8150d4d408e3e490218f5e129280fc299069940763bf87a2a0372034353501988de104e3168412a02f16d42d9802ea02b119c2bc50138926144a7ffc5211ffd40460e681cb0189403e12086209e1f3c3c353500d84820c9a805c24120130b04193500780e201ac2378412a00b3c7c3e49003901e1a9a800c2b906760c727ffc4890a013ff603884490f1d3fee03980df01893fe629b85189fef012404c4ff58e0e1e127f9c5b70c3d3fc614087170eee0d027f7c0cd080a00e40424fed806a0e8c7f5cf4d00c93fa601e80989fcf06b4080815e9fcb190421b45a38a1a38622cec5a30daa16727c4c0811f1207127f1c1070582057a7f0c0fb034a05ec0af4fdf819e00e420480849f0718dc7c14fdd82be058c08485129fb706a40eb4fd981f23f5e0d9812a9fab06dc2b54fd38c760ac27b6c5bf1ed93f4622a856a9f9f00ac07e80ff075a17ae2f585f10cfd3f3607c812a9f9713dc2b64fc98a861b627e3c0f91e493f161b483670cfd3b4e03782871da53ce61498fc084df09bc79c4fc3857e0b627e0c0ef05653efe22f83ac9f7b05ac0e14fbb88821e3a7dcc58b03ad3ede01884091f6b01947d9cf2101053ec60da81309f5f18e43124fad8036394a7d5c5b10b993ea628f86ea9f4f0a541584f5d80b63d727d2c0bf039d3e8e1498e4a9f4303ac0e78f9f817e392a7cec5410db13e6e1a6834f1f330b1c1964f9783ea09e27cac29305653d4e14981b71ea53e4e08c80fd05b13e463278f8f8b6e18927c6c57708e53e2e1a983a09f131c1c39e4f878a5a1b427c2c4631ef1396e1508e5a9f0716c43124f819df607127bfc40901053df60748e529ef715dc0e2442b8bce0eb2168c2d10cfd062e071818b0856026272fce5f040d3c662b984bf038a3c640924ecf8f1e3b3a7bcc2a10c9d1cbe092872f02953dde39d81c69eeb0d741d64f6985820cb279ec0411ca53cee1a983a29e7310b404d4f338c7609d2795c1a9039d3bc631587e09ddf18e436c4ee3836604ba416c0e30852026a1b1c36306c219fa414c19d0f1d209e150834e904b00fc7294823903e1f7c2bc48218f3e207a180c1851ed10be617c8677060120760358eee9037032c7784819888a3cea408c0d508e520260c98f32900310fc79c47f780d63cf2032c05100c9171e34185c6829301b40a4408580d60212119c06f0465052e036814a829b01b40a643a380ae0e8a040c06b01010f9e03883e68743015c1d043a580ae0e92107c055041d04a60298128824b014c092412780a6049a091c05302450f9603883e4810701ac041408780d6021a208c46f0821129e34284a689571a1425544a98d0a12a2252c685094908de037823687d301c41f446a98d021aa2356c6810d59128e34284a2846b01bc11a45c98d0617222e1c6830b85171634185c48feb016c77140f7902203da3f9c8110fe51eee40887ba8ed320443b4474f90221d3a393c8110e4d1f9e40887e68fc3208440e479990421e623afc8210ebd1cce4108732802f202400b478f90323caa3bdc8190f1d1dd63bd87748ecb1dec3b247538ef61d4a39cc77b0e711ca63bd87288fbf1f843ef47cd8fc21f323dec7e10f791ece3f087b28f3f1f843cf47378fc21cda3f7c8010fe91e76400879c8fd320043f44671905a19c23ebc82d0fdd1de63bc87d68f871de43e147a98ef21ea23e9c7f70fa51f063fb87c08e831fdc3a046e990361ba23bfc81b0efd1b4641486d0903f209c368481d903e1b42402c81d0da11c6e41286d08dd7208c3684671900a19c207bc71b01ed005e37580168dd31ba400b4ed781e6014c76b4f1380ba3c4a75ac69d1d693a1603b8e8487f7)) (q (ReplayFast.packedGroup 6 0xd3a8bcc24104e945de32286df10621da43f982df0cda17723f1c5a9212219143f151758092025a80ec4090072033c21f8353203a3e2c3c28ee70efe1e941bc84e108e540762048039019e135c26d8379203a11ca533c4d709b6137453346ef80da015c25e819d0dde3e2a8b9c353087e102401c8fdf103a1c2408e8ee7074145c631885c2a2331a2c2d491190d5145be3188e2ca2db148424484a295ff18ac32c4af595fe2c341108af4a0ff41fc2bf516b89ee15928b4c50f02c142b62c1856a846308c43ad90aca2cf088c64a51658c7a38da8b1c6750cfa0c0a812c1a1098e04923dec5370869132634684c90f7a40928b0c22319d1457e1338096a2bb095404245db8c8a176a8adc68d0d4d45661128d6aa2af088458446f98df23c2a583c221160d431e29090c6a2ab15ac59a506d8d4e41b440550fb8f123b9c7348eeb00160492877c5af0b9d206e036881a9ffb3ff437d46018b52170a2fec6010ce617f2620c19318813fb632188a38d121b7244fc3f30c3d2276287856890c3190404a843890bf0d641f248398a6a1b62253c83b15c620e425386bf0c12216402e805b10f2223c08f820d17cd129e41c84f11fda20ec44e811f21de04cc41c84d11146119c02f805907b60dc443084a715c6217a253c487094e1eb43ed889e90c32b8c430489f8a4e15ea44ed0ef10763fb4099883909a2228c233805f00b2227c27883db113a0dc4293857b1d3612aa7f6c83909a2228c233805f00b23fb427883db10e60dc443c869b090e43ec25350efa1de016c02c80b9017a15ac56550ef90763fb408f88789fdb2b8c42c4e0d806a01941bd877f0df92aee31990ee908718ac8724839a2aa2b8c05c80ab03ae2aec421805d00b630dc6a88ccb0266381c30488389577210c02c91551669211624384a290873834422822511462b8c233805f00b2210c55d81371fda20e2571c69f060a452255dc0b90156075c05d805b05662f2a421c5770272210a422ce0d1146119c05c80ab00be016c02c9157060a075c5718abb0aee21147f6c60907bd2b8e45180b9015601640eb8fed108615dc8aa8ae29fdb02e405581d71c1a02ec02c9159026a0b5c56a822105662b62706c0b90156017402d805903ae20ec7068abf026a2b5a706c05d00b604dc09c8bc897b313045ec4d2186a63fb266accd5044e34826fac22104462c2a451d1551145352619b8302992f2f8c579813319192ca65f68133192d228e70688a31c0221e4594805d1aa202ec1128fc11b11228e706887900b635244518c3297df1dfc1bc48a39652016c02e8bef017608947e08c00908b218410688a29073211441c4d4980be21e42608df51c1a2ca402e805f1a9202ec1128fc11afd2ca602f805b00b22cd456584c11651456605e80b900b6455c8ac81370ad6303a8acc0bd017215ac6e45157817a02e402c856b162d2b0e58a813515851c8e10787230251455605e80b90ad5454e0998cb49c1b02e405e856b22a6016c61e80b9017a15ac41d915300b22cec05c80ab0266075c6674dfd9aaa37f42ec8e0ca2a71afc1e78dc2a2a336cc2ec8dd08fb31f647444845841a21128a7c0bb01560aca156c2610559453629c86d8a297017402c8af71a3e089c6694ce5844a088c672504b8c7e080482582d8a293017402d82bf05fd451e1118b30a28b16bc2ff5143844a359a3ecc7b70fb14506380878907420024032513f8cf219f40f9513d858e0ca289dc1ad025544e62a184b8a26f16dc31351359952089464c478781821e1a899c64b0b6e17e2898c425225f0d7c1fd512d85060334775512b9d6e0862894c19901e604a2893c05303421c5a1b6c36d0cfd449605580a906be013401751238a1e3912890c04d073612d41ef511f831a447607d8ebaa237404488a5119901a1f942e148078a4a0ae40a38806a22f13c475c51158a7e1682889c1a920f9418e2939062a2230634022809aa21f0fcc21b50f38b5e43ca886c6d50da60fb421a48218a3e153427d44118a522084208510b8c82025413b510987060e4c01751078092027a7c7c07900ee3e3a882c2a30cb5440e321865b0b8a44063f387fca1ff2fd468f82dd1ac943f66b08b9d049e35ba87dc7ab21f31edc26550f7816e02d403c80770ce61a7486d50f58a5e430a879c6070b9943c62e7867b05b143be0fb85c8a1db01e403b8623016e02d403c80771f21308e03c80750a72145a5a3cc2316960ffc5a34c238802101461150eb86b23b42874c0250431439e2378822a1cb41fc2bd50e388f6169286ac07900e618e486a50e18f66128a86fc52d1e1d43762a28434a1b7193c31350d98c861b7a86bc5251e21435623d8434a1a71a2478850b380e601dc31f90b2a1a313b425c50cf89aa3c3a7d6c0a91f590d2e340833b06952e26128824d1711433605b80b300f201d42b5851699cf2db41278ce69e231a0478850cb8dd6432640786aca18f122425250c589b6152c61b50c180f201d429a90c09d2b1a6c74a50c3890e135c25240238046006c08c50c18926146285fc6d7031917862f0867ea17b1c6c379865890bb0cec42e50bb84ee42e605a80a9056542ce100827890573e44311481790561b7a37bd0b318c90b8634782e08de31bc441842e185c21a9c37b881698e7153427e4ba398e632f40b58ba29e4300c40328f210fed42de379871aa043) (ReplayFast.packedGroup 6 0x490c0174d498f6e3874246855509961b8408d8d48a56707d471652b182ae0ca2957c55520553c1e78384caa057203440587c71c3a40ac27e50c99e06432441850f9a1f2202a802c4d920094ab60278e5ea5570f8c27d52a99e2e11ca953c1f50fd908c613f82309c1f138c26a88fa8fdb0c1c73347538fda1d4c70752a5860a182436352a38d2612342aa8f090dc14a862aa8a42a53f1f9c848504989a64122833d0670dc126a62a689a891f315342a788f8a4a71534929529da09e063294dc11f18054a6610685dca52f0e9c1b751e988ea47a294ac1f713114a4e7e283aca52347842e4528f853e44aa802c68d20094a36082812c8fb31f642bc528b81da075c944c0c109051eee3dd8e12a4df18bc322926ea50f0aa432d51978a9e29ca801c2a9232d31ce2a685270d12137c80187c9106231cc7568141066e4652942c7c509f94a0e74e916ca5031f243d7916ca4ff153c8ed527d891a152c744527ba212173293cc2e7064d41661969059065117461c985d0a4ef0aa44c54f438fc23d0a93ac4670a9215e2939c29f0431487e2d785d0a19f1a348674a3ba43e28ec294851f147128ee51d852314b931ce2448c72a4e31a5436f526f8552493a12cc2a904b149b62938521144949ae22a83eb085d49a622d856aa093121c82452679c0633342ba8e06a4cb496419351599a6a456458a526382560be2930c6d30b9926be194832b00ee4962462c8c509b626ba92fc07500ee0caa6f1d25f1bc615dc65f525f8ae615c465d525d8aea360a92dccbd1bc215d46f35259859a0b3c01752578d4e1a3c34689c8a4ab075c0c650e78a52439a772c0531dc9494e2a78a1aa34b15548d252518aaa228a927d08f1e1549363228658a3bb18f48ee524b8a9e136483652498a9e3ac23ddc7bb0f91491e0228096a3e315348f852458a52147c52452438d4216ec33f5241808a038404b523f8aaa153453c4973a47e2a0c2928972a47f147c295896c872f1504048839708712936526852314fd48f649f851f128148ee2aa8a74a47319ec19350cb8d02432a91bc23d04f148d61638343064d293e52789550a5225ca527c5310a56293a918d2310a5214ac4a85233a466281c2988940a46714a42958938a4632934298896ea45f15343e4883109fe40ae7568141205548b6163869f0cfd39ee73d86ac865f0b1c19750e18c661f823f5d0e10fd548ae29f8161065948a6244848714e53abe2a28eaea3f347e435352278a4214b452452258c620dd4824522389124122910c3752081487e290852d0a4e291a3d9c7b30fd548762a786dca43714b438d52198fae202a90bc5a90d1638b290ac6a105fd484e288867ea0931a148245211808e027a8dac53923690db61b5836ca41f1214252495ba41e48444a4852912b5484629585311475483e29685270a5e253a906c0470131482e4b085311481482650085311275481e07180988f671ecc2554a898936057428a4a7b9512134c53d5205858e41d2901c3d700860f7a900c1a503520caa537c489090e29ba8ffc2c7068a0c9a8fec327035e05828fdce610b8947e640687c71c2547de7098904a3eb1a4c2aa8e30a37b46f44a151f381820d3a8f8c54f14dd3c3e3468f0ea3df0a6477e51ed80523aea8f5c141031947a623e80c4a3cf053c0c651e581da06328f1c4a923c31ecc3f54e339c663ffa8efd1db206740cc41851dd871643ca748ce131d2241a28ebc6050b5e475a8edc6910c8a1b728ecd0910cb608842ee51d78d3a17e26b4cd69193a15d46b64a538a9a153c52951d58912208253bc55514ed474e2a686f8a3a302fc0eb4e799cf21ab28e7c0bb005d473623d84f30b35472e30485faa3930e2c2e951c7809e10e28e2c38d08710e661cc82030ba5470e322909aa0871f8482151c18c561b428dfc28f056546f60df88dca2ef1a44106917691df136447741d5834a0752787c4d91e1d450629f911e9c2f1a5470b4f8981963e2281ec63920793c660cb8f189da7066c76946ef88961bba2edc6910bb5339e06a914097132e24673512d80d644b27b9c0d11ee542a622a90a89f9f11847e7481981aa206272dc0731cb545e631d9178a2bb00dc8ae510f8a6e443a7bfc0cf1efd42960d590a48a07123428144ff8a3e13fa803c62d200d3ede0678fb6a1a314ec86851b78a7246da8cfc1eb233d45fe21e917e913b06c444e51bb836245a2430c54510c1435629e90d4a373069c095513b820244ea834c52720d109be071826e8fef03243fb4e4f8dca393a816c6372059168e0d885a2831701140c54e2f852e38ba8dbc1570a2d46d60ab91b38a2a19f419651b188c646be14d80c4a35b11bc2bc51ab8dea386a8d4c4ed0b35469e0f08218a34b1a4c36e51a389da124c83051a183ee18cc83542918522087a387c70f0006003c7f5519f85c608728cec1e10439466e31585c2a33316c431b85cea117422c31051978cbe4234356519585820ca204ec0e3013915a623181b70ad1464e4f5833312754646199893ca31f1484297852d1299463635085af0bf1462e07382b2a31318ac2e49101a202196a72dc05901ba396a7f4c0dd1fd1461e01f8e50a30b078c10351838926145282fc1b120bd46062dd802ea0db1a24836517f86aa0ffc1f251618212144475d4cd599aa08948b0489d88b622728bec6390b7a0fc430f517b8366))) (q (q (ReplayFast.packedGroup 6 0x316e037806d18b54f464fa833b13a14f3e67c8d6f044234e29e6c59b01da167a9e5c6850a5e1f82846d08d0cbd43a687480c497ff00cc0324ac3958604e40998c0c96172c2c09c813317fd2c2e5858ac097c74f2c09c8be2961704d458553cb95e604d455e53c9843e086c1778eb6a78f00c404053c581e604929e1c0f302954f0632682430c414efe0f88248a77b116c287912ea77706bc1918fdca773116c89753b789ee05823a4c2810e914ed60ca8bc2a767130427353b186b211141d153af80620192082c10502610c5e15c8316a75b06c40af53ab836a04ba9d4c06f00da2d4a9d3c63b208d496e37285a49ef703647bd4de39bc6496a9d2c92b041a25c29d1c5af0c0a173a9d0c1e9052e08629cfc0f91e1a04c29ced1a7273701040578e52a7334dc410f8105017e04c29cbc45906ca0eb29cac54f2727235c0df893c9e7f0a5479f8e46a723113c2218578a6c718dc9b1538f87e63fe22a9c6470aa61b729c6c29f043d1bd637a915aa71714ac87250c989b243229c4c52f09554e1e22d83faa70b19141a55383857e0bea9c0c54108714dfe70a84b8a6fb0cdc10482faa6f70fe42894ef7a3863bdc848537986661f82821c681066614c48215377809e2e3282ac41f20a94dd637284f30d811dce3b984fca6e705fc0b053719d6e08729b7d19f075a4a4c01682ef04394db62258f8aa6d710fc2608f8aa6d311141ac83a09f6b10147da53678ae6065c7b95365820246ea9b1c5b10c41460e29a918297c704cc5f153618b6e403a378c6930de23c0a376c6ed041d10463168410a6bf301c2638d92a6bb14a43f05153981e454c58b535b9b3e17646c9535987c6187a9abc05d00b6354416e8c36a35b14a48d65355828e3c7a9a9c64320d94d4606881c3269f3bec032534d8ede0c52730ce6122e1423684686a8a6972bdc2ec8b10985b19146165349898e3faa9a3c2c7201945263509148a3b316a4315882f106220cc3f287f30de647629a2c2a90c5e493a807c63b201d4d0e1c790f2a39b14f48e647e38d221f8a673c43f19cd3f9604a8fe4a1c714f487152c98a724b2281ac63d2069396e0db8e5aa2bb03348ae510f8c72443a803c529200d4c5629c9314a64f18fc99350578a6a415a8b9c0f92371424e0169092a1f7014c8b948438d06210a76ec0531db93fc60ca8ff08867014c87d443188661b5c2185341806a01927f5c13319ce39a44048013000a3faa99fc0411d4d438634190e0a0cb15e483286e0a67b148c375533b83ea172299cc29521314cde2a68ea099c301d40398ce0a66b01cc03c8436a66701d403c8518a6630bac33f532f81ba026a911c5212445473e05a91ce8be717cc33f532d836e0d32995c6a10bfd4ca680f81a9035e0632993c5b503f6173a8e8c0af23a1465e1658eba950748fc8cb8a82a64b2c3c1128d2aa64734ac1118b0ea64300bc0a989aea63f345c59b82231aa54c762a6902aa63705ec940d195035241628ead28123a949560c6810b24a926ee15f9074918b23144dd530982820c6292ac075005d47b603a80770659356e8f6824899c302a40599254971b01e49844b83836e0ca25b8cb711ab62e341288cec96e32dc4126825517052dc65b8824f19c14c66293852914014c5e07581d6a62b05548d95313851e0a543105311841a28a2987c2d71b954c3602785cca4bb49746524f7f80723dfa985c1af1d754c261af802ea60f0494005878ea60b0dac1fd4fd785fe3f5c17d4f518b623d42981c6431e954c0614e821aa5ff0cc478052fd9b32372436d8dcca5f7042c71e4ce58d420b2433f4b038c6a097a575cb0315d633946694d639aee340c1268d62a5f30bfc97bc1050cfd4b9e9738dc2a5eb173c2d985b525e7042c01752e585860b1401742c985924bca416c04910592c0e9728b029ea33d4431052f3859600ba978cd7b164a08946a352ef853e086a976cd37162e08946b652eb93ee0cec4e94a539b2e15dc655490394a6240a974cd3519ee088c58a52e79b8e1b6c6cb52e5844e088457b52cba59a4b2a971cb191ade4b861128d38a5bf043401752dd8a9240ca96dc20104f5297604a90dc920729542aa8a5c91f323e4481855511f52c0e68f8ce516051c3e02b870e8313062436c52d993d60cec4e352d78ed220c238ac71513dd4b5607e80ff0cfd4b4e16582faa5a306ac2b54fe58a8a3f927a8c63b04023d428a0d011018a02248a051b3893614527a8c27904ea02247a850df8d02135486f4f9b8c5a3c421ccc5b10c760904310839902ae14e48d9832b054206dc7cd4399a5a216c431d82410c4a01e431080950a8a0e6488583f104f20a540fd82b3015603ac017815303194b462d8863b04821884312845d07f60d7c10085d2a06740cc45152cba5962862966d2cd09aa4b3427188d6a59f117c1ef52cd941e137446a52cb9446135c47049a19342135427188bc9343268426e88ba883b107436c520387be480c72952c982ae1462963cebd07b14b1605780ad069d35263498d48a587354c6c58225166d3a1e2aa8e86a5831a842fd52bf8912121c50d4e87891a3a1a942d28510093c1e3498f070db94af618382d8a5771e443d152b98d3a1b942798eb29e131a4c2aa848d1e121b72871c6e509e6438a95bc47f08ee031253ac90b09ba29d295ac4d909ca23f2787c6811e1d46062dc9180a487) (ReplayFast.packedGroup 6 0x4d455c4feb887e3faaa56c193038915a629c853f0ad152ae24983f327cd51ce2d894750c7a5184887804704ce51caa54c5e92719529e1c585d4a94b245ca51c331125d528619a898a9843057c0b281b10a252fce5a38c2097b701ec59e8bdb04aa2fca9ffc01f005204627d2c0af1f49208e2258573097a0e849ff84e688070ffc2018822a8b7516c9b35085888e4212a4fc04503193b460388ed0a4870afc4dd9242a93b405c100948aa93703ec0b04cc396d610146615207808a481aa4cc0fb034a0582a4bc0df0133011404c42d185a21b0aa4ac49b093238f28cbd2e50cfd44c6312827908ba44c244fc639113d32460168249053645f2643c5bf28e92b5e6438ad715b2088c6484ad7844e088456b4c8799122b541128c86a28f00a400e8206a20318bc32291012341383e31d824104f1338e237865896772cec6478d190aea344259dcce31676088c64c85751aa92cee57285751675338e8a38d4e97230dd48b845d18b5e181c2e84b878daa10e25b9c66914b529e6298862d0dd5299e6ce8d61062631ba52dc52f204129565338a5b09c6139452a424d99c62e445b9824d170d296e5338a5b14f12a0623d81d894b7299c2708a5a94e329c42a78a80921f191478448ef91de243c47b84d3120123c6163919691df23bc70788f091df137c477549391c6239c26f88ec9cdb39b42b55491a5de188259cc0bf04352cd659a8b390db62c82a47d13b05f9523602e94649967117c7ea4ac3958632caa45c63f0ba5522631b9342a90f190c9b15485891a4abaa41c63d29011cbe079872e85c30cec15c811f09ba0b82882c63b27de09d43219104a9031b9c71b547f8c6e1732a3ec48706ea14b42515269a04e4b245c19268a8f71a8418354798c760904312547785d60d3aa3ac3f31f5d48de0fc9236a8e7025c0718e80a8e3038c04b4a5d8c822972a37c67b0ce60beaa36c44103461e3a9b9c0fb26e53576463833b119d338e6718d5d04a233c2671c255049e338a7ddc0d91f7551ae327845d0c494d260689348a8d30fb4a33c6391fe542be21290aea8cb078483b426184c20abaa31c4d909be283a283c50702c13b7e8a78ede8e273adc10d40438086394a156c28f055910ce21f8193026a1304219800f0e2510ce09a8193098210ca79dc43f1e7551862d885d2a8bf06540e4545d8c7609ea77fc0ef1dfd516e39f86ff28a1516623190a4a8af13dc7ac545586b2515438c45f78bde17dc33f45f38bda17caa2ac79507d1514e22685d907453bfe14a8efea8a30344a27c13900c910ce21983a0a89b16dc30d85faa897142c845544988c20eb2a23c1b302613d7610c802902591c8e0758f5c801b10f41aa83e68017067c02982dd00163bac77c87470022083a005c00b001a1c8a97bc10325ed4c1e3d287a10e424c1aa22c05901ce0312a21c19505021e3aa20c06f050e3baa856c457215941de1b19076a87f02bc058864ea87b09ac41645e18bca1782a1dc04b023150e627184e514c550de4e7833b13e550d64ba833b12f532ce6598adb026e2f32a19c9cd067627c259ecb3d04a209345a04b3d967a093c5ee54318a8a10ba790c0c91e411c4e3898433285f004c1d04cf999f234e41118b18a85b0cb40d78326a26b44d457250238912408c27d542b820e057a282c4210a0a4ee2a14c52f0a6228faa13c3af0b99437e34690dea84b11bc2bf5423890e135425254218c7a15041ca9334a83f01cc03b87d4a83b1b54670485d80e601dc369827890af217442b541b8da63e42a0cc5330db144de31d8f8ea1d701e403b9136a1b719dc33d85f89f3332ac0998c069da311148754ab5816a02cc86d4145891a13f20a1c143028a3b42559c07700ea3e62558cab328322ac41268ab4a833093c1288ae8a1b72b9c1a64f69816e02d403c807721b52c060b581c495cf01dc03a8f6895672acc57382551601505e31e85cca75b00ac24c8ff9275a144aa0ad1c31289504e509852b12755046442852b108d098e1318293065a06bc062523da47a14ac2928a24935f00bc0ae89ae87d70fac2af8512926714a42988932a81f16c40158241059e403c7c1832d08ba05741fd540d80ee01e47c1540b848245e4a04c27901c20262a03ce6700964a62a02c3350a561f82a01c62b0cb5500622e8f789e8f3d1c2fd4e2b8c5638aa9ffc7830f7d4ff618784fc9e9b3d349b453fb8f061df29f9c3dd07be4fcc9fcc4291fed4d0606a9340a7ef06dc2cf53f589c623f29f9c0e301ba0f7a9f8c6a106054fbe31d93ed8b6e188294cc241048e081a34cc69925313b0e07d91ba83d70a74761821903d60b629f5d2d5005d4fa617d82ff03664be409553e79ff2417c2895041a082406a178c67f0c063adc14e82f10431027e022809ea7cb0b0c16c53e3855e4ce631f820121dd46de31f85ce9a5303940e84d278a820e5425c4d0b88c64ce266dc3f3236d2e0e0d88b8295eb2bd466d8225044633c266dccdb044e349a144d1c3131d0a16144828504fe34a2684d3e31a16110c68453e3887e113468953e18aea071a9efc05101a609fc05353dd8a9a228a9bfc68d0a9639f2997c54326fd00f601e932ea7b7011c82753d98c1a36329ebc265055d4f5602684b8a7a70cec15c8314a427484c19651b38d1e1aa22eac63d0ba929f607d91b294db19143488e7e922b29f448a84d714d9)) (q (ReplayFast.packedGroup 6 0x10472980af21561a84054805905fa042407d918082130104729939d015e42ac35080e9016202b40548f57001e078402c867f021238549f583a909320dac1eb85f926163aec7ac84f528361682219d39d0082394c05790ab0d4203a405480671eae003c0f08059086617a42fa85ed07ae0afc2f98e1525aa046474684f488670e949ce80411ca602bc85586a10bae03a406380671eae003c02c952b1eb6092c15f843306a216e44dd80270bf212541b5816910c206341ea853f1686021e0438b4717e6048e2048c2e810f021c4a48c31024617ba4a4ca55292517be384870d1dce1ea41d18473185215dc5e84433a73a010472980af21561a8405481e10b6e4faa1d2d39d0082394c05790ab0d4202a40f085ef07524faa17bc6411501003e1e6800e85eb37346b586551b810b2e4a489551296463c8674123887e110c21e8df0801f0f2c1da83c716d60bd417b8123001e380c6fb84c101f632040338bb902d6042c4564123826a4c3a007c2f701f603c45b582f503264e7416d83cb076a048c390873f001e37e463c85771602019c5d6400f81e2064c16d81230e4a1e3406c80ff01f60b2c0f0843f1906175c1d283a30982003c21985f31c163d541418d8a990742c462d94ea85ef4e7402082f71ca510ce0c9843f08663b740798c8285ef078402c80a9015e3314a9842f5a73a016477c87f501f20bd417b80a928c93be616b8c10998b1a848554c4981f23c340954b6b876a3af466283c7199210fc1e58ccd0082078402c8f55273a394c0338ca905b602a405780c716d642ac03586a12a6203c416580f901f603fc5eb8c490be613040cc8cd105063be2a98c2d520ed5436305950caa5f16940d5859aaa5b16c499394c0a9af12c472c4c41a8f211748074bc98162535a5e0cbc1032206645e44bc198822f029dac63b0b7e08fc3104bbf977e06640c9819f18892efe5df819103362f3a5dfd3b5177d48ae12087d48b4348ac2d0552b8c0e4632a94d4f51feb3fd47ef51b180ee46c2414c06d1051549e25f93c4aa4b06bc190942a96df337c5b7824f19d549d674092752051548ea918cc90ae2499a9f5c059007e4faaa91c57324cd548629888e2a417482c297852d12a9547e1a4925920b14cc61649330aa3b01bc13f8eea96ff01bc0358b7e9e93217c7a493688f6714b41ba87b31721546e25e84bf182d546633b867b0bf545d621a9175085d545e1f994669a4f349c33c903483e708fc2df81f2aa2b1a0c3159378aa274c4c7e05511939e18c44e2550f88de197aa86c38b1f55542e26f90c6a1df181c8774cf799ee35ac1108d34aa130dc4a45550788ba0feaa82c92f0a4a27ba993c64d1fe549ee993927aa84f0ee4a1347738a5e051c2448772aa03540439f47738ee60c5aa81c9f9125d540639093c493f30cec492493193f214ac49854ff856609caa7ec6551b3d504ea09852f0a4e2502a7dc62b11d10a1e14582871a35511e08194469843308428c4f0386763c0aa7cc33b1d412c060c88b00a44318c4910545b806a516a856c1b7215910ce06c8432a43b1a4c90e50238a42408a9d6c3ef275929b63158a6ca7bf01bc9ef4fb983563ee242fc44510bd53de1ff800ca9eb10fc7c554f38c823a5a751c2671d45526622f90a49f4f03bc7d343eb8a660faa9e0c5bb27814ebe06493aea0ab114482a536d897a4db28e6c6e52399404e29a9012a92f0614a4b53f982f652627d5c6371f554ea603593a882cf06b40b3509381c64fe2013c02721254cfe02c933ea19f1a1486752f985964be28e5c69d23953fc606b8ff09d0f1a4c74354f18c5e400a915c533245540662949018a4d714dc93554ef8ae2365a8d7c61f0c4a11848d754ed81be3fda753c04b1d4d2c060658b00a78b06649e254eb843a086c16d827d1db9111e22383ff0aea45fc95d8810a78f093c9e354e980a6067c38b530b864603ec985507d835e41f2283c1b101f606042834f19826a3c62a73c53b09de1b942cd522387a60f344305041962a0f4c6e0429d853a087a758c52906ea137c8204e7989ca39e47584403903e488c3e6840309f51d5e3ab831aa84b14a4a1245698b5215a48f08b90a0cb153c83254e58ed20b7aa71c5c10c1953862a7833b1c611bc608f86f0a9bf1a748eb829fa28a43bc14f91a6a8471a3426f85270d4e20343d69422a9bb195465c54db87c23dd41ef54d989e2416aa6bc0ad0ad5535666486bf196139b60d58e6c8de30cec15c86f099c718b467154d38c8a47648ed4e9585723a52810c685204143e687c86a6a50b14940a39284a11f423c35454d18c8a3d2a910c52d2441296e3428a5aa99f0dc487946998b521a62a66c3350c5e1baa8d5c52f2356508aa65c4932993012c72f54c78c5e0962a62c7e50f5a171436590c29f333e6458754c39972304c0998b1a8ec70cd403f85310ec6097a880c2a922014f9e1f993e7093604640268045221d5306312861f17b70a6c327475780de1d5a59ecbdb167a2cfa529ca531b313a262a78e88a97f091c0f9471385fa0bfc14e8712a97b324c5f3813315ed52ee9d09009065a0a740d7834ea9730c147e1546185b219dc3624387870e5182a5bc6391c6d52d631b9460a9671fcc34c54b18b4e199c86c8620a95f51d433c938ea2b713648ad456989a651f21a6c2a1036e15a40c68463069a055c2b64ab98266) (ReplayFast.packedGroup 6 0x64a4a51a98032527288dc0192235460600c9180a32f00648cb51718032490a770c0191dc141de00c9076a2ab00649bb42638032098a672c01919c926be00c89aea02f006480b514f80324cba8a5c01924c943a600c90e89a170064685514980324c828a0c01925e92e3600c8b8ca22b006492a511380324bea884c01925bd43fe00c92e4a1b7006495b42c980320b22867c0192281426600c91e8a0db006492c50678032442282ec0192225410600c90989ff700647fd5011803240427a9c0191ea538f600c8e3c818b00640624e238032388a017c019005d385600c8e14a07706fc666500f9c12403a7eecfdd0a2d1fae2208472817314b41ba80b90cce19a43f59170a037488480d4f6d89c63db2813c641012a09e27fac1f529713db6910903a9e2f090491c94789dff18741964ef9859a3ba612383269d934c4c7644ee588c615aa765c63907e651d431185b71f093a5e8148cdb0cf23a5a758c01902ae409c0888ddc9d2f14dc1f994752776145a746c0190bda4dec0174e779c1219fa730d0c11c1300647b64dff97224784a3e4dfb845e521a6fcc6391d2d37de0d2817b039d0e161c2876a82c70c8c0b14df3898e54a26f8c01902224bca6f7c0190c7648ac12094790c4619eca168efe9bdb03ac8df4db1842a4b026c0d2f70255352e1a9837899f7121c8104cf5840218fc8784c3b8c564f2a616cdb11a6a17646e64c0587fe13ea5f8c7e526752f96263915497971a5419d906695c70ccc942477386661dca558c37115612b6631d8620959f0aa48464ab189ae211244acad7161604e409a8be304422afa447cad9179604dc652488984462f92442cab116e204dc59e486585824162427c0f3109d216627b83fa909f13dc0a546f5823e2f52253c9bb183902f604a864104f502ee76593c4817318c475840ab89aa1bd429784a680bf18c42d48e6080bb065c0e2405b85824ac202cc88519e9006600c888f01722254345805b0c1a02ec05582b3017a017c02e805915d60804427862f0552359c68f85d9211d02e602d80bb01560acc00c888f017a2b8c3058859111208348a581f50fc5006600c805b817a02ec055805d00b20acc9714019817a02ec05c80ab00ba016c02c80190c0e0acc567914910b20d3c87f8b2b10ca0cec9924b2ba5324022567c0bd00ba016457548858bb233ea43cc53b235121ce29d859a908f14949bc483b913e19e481444a789aa211205ec83b10f202f426888850d26153c25388950d0221cc8ad906d108e5044406880f0c86191473e94cd111e194442785b726f2403c43240bd910a02f405c805d00b621e42b5854f094e225486484d920da0cdc9ab864510b22cac447483b90f220ec61688950d121a9c4058e1d159e476c7568bf1111d2b3e41d8c2d112a1a24353880b1c3a017c02e8acf111e2fc461d86de97e30cdc02e805b060e2cae15f93f0959f02f405d805d00b601642eb86450c9e2cac2638bf1159e453c1128c049657017c02e80591a962cac8a782251b012bf61138afc987f26ec60d4c3b8c8616dca3d8602985b02f405d805f00b64ae4279888f0c9e1a4432288791bf630ec2638ded1c1520ee05e80bb00be016c43c883b112a4ae461f888f0c9e12f425f8c2c907720ec43c4c3f90f202f405d92b9111e193c322869300be016c6f68dff098230fa6f6c60b29a6222241dc4dd107521ce4429423022a21ca6eec67d0bda35fe123832c86570904817832b0cf60b1c0db8d7d904e403a663c4931c31331633f8325277d330e33d86770cfa17fc94790da993b0e2ca0b4c838c160e3c27886c10da61b5482e4c798ce619d42788e76986316d40f085ce985310043fb4ba99b9e36d42258db5196e3714608934916312d664b3855512c923c666785771c09178e7fa8f3a8a172ea46f784051bd904262878108874b01ac0388b5885e301b4772411b8a16116c982410991e20c9c75d4027828e4a8a007c2d7273a010472980af21561a8407480c7016202a478680671eaa042475e8027023607840308059001e0f0430486070bc617a47ad82d505fa17bc17893eb1c2a0dac1a883a516d73d642ce43a58bd2178c2eb856511de187c1348b6b208235ac1d286551c110e960d08dcd1b620a0c20e400f8082394c0748109001e0e941eb41098082003c9ce8e53015e42ac16a82d71eaa1a84013811b05fa30a47ad8f0d00ce042413b9299203d0426020800f273a394c05790ab07aa0b5416b86a1004e046c17e8c291eb61b4c13486c302120cb475f4c298c6e43ca5f9ccc3198d2f46511855514552ee6341868514d52eb621e840108e63c5c0424b6b80de01ac0388b8094ab0d4c20e48ef94aa23ba5a3c4c1097e35fa5a1cdf31bf619546be49bb9376131c25f8dda937737742608de6883b015c2268ee88837106c20e4955891a28424a4c4bd181117be33f85ed8936126401745a1a9ba3272013cc49273a010472980af21561a840338f55001e009c30482bf060a0bf43618ebf0da643cc9158f5a88670dac4dd402785ae009a091c68d1e21021e5a38bf302462d22013d39d0082394c05790ab0d42175c07480c7016202b405480671eaa3d5c00781e100b210cc08483d50782181c2f185e91eb6092c15f82fd01f60bc40178e1506a2009c24c836b02d2488c98582770da62d0c2b69115010d04269ce82bf273a)))) (q (q (q (ReplayFast.packedGroup 6 0x197c9c88283032e3b3280dc4d52035564e2979592ab2f14c4291893e85971b2c1654a7f94fe14944b7559581aa0192ac9c521127d0e4e10090b320960b641c1839321fd56462928a28a57f4e5c1ec4955a57e255211ec2cd047a563e196942d29353b5628781b11da9554eaa9898aab1b419ca45558b8d4a4af2456c8b109b222b28d4c38f2351562687f82d8ab0f06fc4c55585872a415aac1c2a9130d560605e8ded204d55fea058f76a9bf18346e554d782860c6aa69c2251ac94fd629590caa5bf260c19889e8a06b42cc31f9034a28302240624cb18a5e32c281ac1112281257e81a942127e925364af894ca353043c08b91a8a37b46f45164fb581923ed2758cae725bd308e6118eb08173137c05c54ab8d22534a9e3c0c9278d0a2e22d828a9bbb13646ee4f8d81b23e329f0c0d927c13fae0688fea9b6316ec6d84163835e058aa51c62b0c0131e63058c7886c30d84a6b5447866a528a9d6c53727593ee60768fb8874b01b41d24bb98d022ee29f3c2f3288d050e0368142a26344c43104ed18a6e4f9a5b9c0571da119863308b72a60f014c983426380e6098a7dac0391f6943ee06790faa8971814a6f54438a6e52aaa05c0d728853eee0cb8fba85170daca25400b8516002a4d7d25f135d296631d940a922b296448a4f8d887e3e329f0c19727c13d4631d8f50a35342cc8d4514ba4be452aabed1132a9d3e4e0268f92aaf7261419889eaaaf3229c19a88b6aaef249419a8974aaeb52844a05573930e0cd449e557193820ccc492556f914e0ccc467556d92820ccc4f85191a32227b2ab5c985066a24eaab4c939066a260aab3c9e9066624e2922c37f150129369228a4caacb23bc6e5556386c65586026839aaabf525486849698a3e14ac4b4555d85864dea74ac33b1d29550e297893c92ab2554507549587024deaa14c4b9256b12549bd4935a90a0cdc02d8a109243248449a833512fd248619883331241250e4a189f2a41f483c33f49438666250a53ad2b514e94a160ab9058856b09ac15a4df3891a155494245d1840a1742524d5430a622922658c52d11510b2e8c782cb0a62149451c495f8a3e253a4a9c95f2852254a165c6cf231e52541654cad8d1a1a3c4f04bcd980e04dc5874b65996a32c45b28cad195e37cc5e6555b835e209aaacc389087148ee804942d069d47c68f8923aaaaf1a941835555a32a4024aa5c14f048a03120adc15b2a96145c33e8b82aa97056c28c549d97064162913d227147a148c52f4a77aa965272538ca710a9a29daa4ed49d12b9257ea14895eaa8355044a14981aaaa248c1998980aaab0cd41988936a873251419a898e93cf279c26f89dc921750e44855553866227c2aa8c331116d553e16c811121fd5536a1189ec93af2704198897493ab2754295853113ad4826904852f0a5a24e2aa5c52f0a5a2542aa4d423127950ee16c9147287527564938529125524a6aa489d50a6224a2aa4c52f0a5a249aaa3ca090a62250a883c09d220d48369068274aa8b190c9ee4f9d8c823e72a0bc5af282d4d369a6882eaa8725a42918950aa830cd44c64a498a4a2922a9fc5ed02b23fe2a9ecb990b3954ee96a8118aa73023421a5417872a505a4cec62f0c5a26729dfc6d3277d54de75e85a509022092a9ad46b26c54b6e31f92daa7eb16cc9fa51e18c7e4782389c713282d51be06183ac8e2719cc33d86790e2603e409580bf036651baa99c0af0186120aa48d0b1292154c64c48335127d51be2da821b28dd54ae1da800f2289518ea318a1d09aa284aa94d397086148369068276a7eb16d49bd526ba4d615aa9a4d34927ea295a883d107007a0f8252cd52914b2137447a552989c6135447f49538a5a254aa8fc98d066227caa75c98f066227d2485c90b09be23ca884c38122114d76318935ca94b5294199833512f553760168021040d52762988a3ca47748ec53f4c21892614d461080fb0a3152562918958a927124c33f548f9c2a3392a43c391007e0f822fbc3a9093a17daa3dc343068a0312a32d13b2329506e2dc937b822e4deaa08c56b181706c428c4b13981604cc58953f1858e523c19453eb8a9e26b29dfc6d70b4939f6344851f0a9a39f29ddc1b701894e7607d8164a6ff0dfc21747638c6a1d8a9bdc10f005d4dde2438a5aa6af14cc2d2859f0ac2388a013c525004d4d2626e84d511e54cee297852112d14cc61ac841ca65f0b1c194913b06054cae10a932aa64b16dc672532183c617b2987c28128d94c2e2f69170a5f703e417f52f781f6046297ace1507094bce19b94b0a5cb0fe4a3c52df858204448178153201d4b0637394b6a1c30cd487052b78a7a1692827c18d293e413a947c33121c149ee1fc861ea4cb02542a2818c862f0cec70e876d1d42152418b81412305496631590d2a4ab16dc83d51338c9619340624db98c9644cc22c8ff2997b306c590813319791d4e3a991a09b4b06fc4214c8d8dae09ea5e3cdb5173a373c6e28c111be636a25ccc0b10182073a56acbe315aa323409b8bc695ab2f8c56a4b959732369420083ff172936966d18409172d2e665cc8db9080a3692921d04f0b4948e62a58e98994b2c2c6524ddd8a3e4dfa00cc0191bb946c600c91b08bdf00642f745ed803217b2753c0191d4d488e00c9330a3d30064a8f51af803246ba8f0c01924f541f600c907ca37f) (ReplayFast.packedGroup 6 0x42cc026811901fe0e4c8db8383244618fc6a98a3d04760f2407c86890d5220343d690b1079a0dc4b218ded1e7e0acc0588b69147e152453e8b350a3a2ca425588d4947f46a434486a9101a1eb481989530956464c86991a90c5a477c51f42c5858a54d630391988b6716cc2da8df0a4f342c493c42c5a96a596496682c50b62466431b83c9079a0abc57990b129220844a9a5659871e52d2162c6a5281a0b12b2bc54d1cf1492626d9248a64733e473993ce858b4af416282c320ce52d2499c99b21a524c649989309ab34d8c8168249018644ba4bec62f0c5a25f268ed32319e533766ac8cdd0442347285dc10b057e07e46f8907708663f92670c07719c21b5c85d5289815a4a228f2c08923c959567298af4a1f31a3487c56539dda2bd2b28c8b7122e39e44c5541f815202d4159941eac9f3af41ef54ff80ee01cc05480b529fd4726a068e3d2969354e31e91c8918b354c4624f5580ce3d5413b4b07aa663f022f9c5f325dd2be666a8b0715f159369cb94490c45563e160958e86b70d6c20e42b5808e0ad24f3d0cb13ce3c42465c6ab119559261548990ab9318b43158a0892af59244ab848d12b127ee303933892cb27ec1998964ab730ea4ae44f93860e3e4a9f2c21d233a4f92456c8ad09ca56e253dce230b4929ae53d8a6aac9719e430f56498912121c4b15647871652d202fc37500bd591616c81f926f556e626e8964a63f18dc10e95b91861354e6a984e509b222f26a9c8bf09ba26aa68bcd531a2e4c7c1108f051b15582675e96091ca5590ea5a83c9079a2bca692ce4307b129fe8a38d24933f18bc316899e92d325a453f5641928e0ccc4fb56178c56585ab1fd0db1cad58f6120958ea45348a4254529fa53e1baa967d2cf29b54cb6150932cac771a1450a55adab5a00bab1cc23f147958de1b890d0ac6b188431185bd07f558ce96a802eac630b04817962f82fe383ab16ca59008a383ab15c04502314bd608b92f526f5559627a9564ab5b17b4ad64c919c123244017532d9dfa4cb428a527b966e01dc704927b005d58a68608c2198424dea9becef726fa1f8ab13c0bf24c558968638a14ac47199c8fd56218b521772b0fc4632981268e31789bc9237246c297852513454afe95f842eac3b13ec708961b8912295ab0cc62b0c5e25fa4f3c68b0d1e279ab0bc62f1371246e48d8521123958564f8852713d55796317862b13195446a8893d313e618c44f454af845e0504a5755e38c6218cc4c1549dabca26429c0c8e12bc6251a912c3892701254e3228952a3c70dd48f18b909847055ca4e8c228a0f2e0c2839058979f14b49124add95ba04e409a8ac495bb2b7409b8bceac2716dc83d8e2f0bf558461b880aa9ab718e42a280ad01163a2c21a83f31ab502aea8192d92be202ac975560f8266307aa82d5030a4a272c19d950495732ae464b8255194926fe317862b137d58362a08eeeac1757d44c8560989021692b03c3c50b495816a9781cf0b49580e08b95de8c1f16fc3075601862e27a2affc9c52bfb0cec4f4460f9c12183c03b8b369ccb3f147329292abf717b428a55f99b9632dc09a8c10abef0dfc31c83f108f650c2afac33113ed51960ab853909320fe428c51f3818647ca2dcc5b928ca17e2af9c6750ce60dbaae7c5bd19233244ae6460f9c12186430780b52b9d539634a86df29ca20c2af8c9c9067627b24d3c5a90b8d264e4d386310c66264aad6c3f906dd50261b283a7298128f6a048274934f269c31a8a3c92c356b4530852512c14ceeac9933aabdf18e47d7829b0c3d57b636a86c4abd714cc5444bcd979a3662af4c6830d0a23ca54ac1d31529579e45d88bf20c622f2af2c335128d578e0df8a30952b1a0c8de8a94abc318b43158a50abbf3854aaf55dd826a301aaedc0af012d53ee31694fa948f14ac52355d9858243fc64895d8a3f71a0c8fd4ee39d0a3b8c1944c2187f23082aecc67b2b9a43faaebd3ad0a6e433401755d5849233b2ae9c4590c4d57460628e2307560f7aae7c5bd166e399432755cd87e23ebaae5cb19196e04cc60855c9875616dc845499b8c5e18b4315899aab8f13742728a42ab8b361c6a782211a21570eaa795c183f237c2adfc2c50261408e2a6902296070cd403f8b029653325c1118b28916b083445a4b69a25e53025a6c21f15e92ae65a68ab916d156f60fb8762ab77341c6a38223164956e69d094a926c5240648085551211519633a836e9beb34d409b8be69a4b461459b4ceda8d61882174c2e928c90a6e14d824899b32cdc723946b0b7a399259bc6210c4601e47044afd999a2cdc0998c3895e72bf46fa8af3044a33b257ecd2515fa3362adbc04d2a7509466698b7504a2346a6f9c3331be556d601580210231483e169920eab672b9c16085ee9e5f3cbc0e855b188aa167aad7c4c71b6d56b6297852112d956ae0768482ab530b640258e509ba719146e9504b8a9e52aa7c9d04b04023e4a90cd2190d51259e29485230a62259aad3c91b0a62264a26ac4d5143d5696808949eab2f565c29885231239565e48c8525132d550eacb8a050a4a24e299dc93b0a4a284252fd543141d257699d8a5f0a4a2572ad1c5250a46253aad0d07523023392acfc9c50a622492aced397085d566e19d91c2ab3301dc85dc07321754e463f287ad0b8619ac2544ecd88de18b46719425235a)) (q (ReplayFast.packedGroup 6 0x36e78588130de63d2c8198659249e0cfc0d1855701b639224a7c093071a443a4a5c64326c120869ee92d3104124c61f9863909260e24809938f036249aa496c24120163b2c74b491d923a147c292891e923b26c4295891c924f124c456c89f20520d2e32192dc862b3c2c406876f06964f4c321822f20f508de11b863b0b822e4c17781f5115a1a245958f0b101a202c3b78e1d0c5638b433694b1126e08bcab3831512622912473c371134d08de2e082ef03ea22b45c9899b0d1238b4354866b101620543db87df046e24b44738335200622e2473c8a911ce249a11bc2ef03ea17044cd8b930d121aa440587b71c5a16b433588ad148a275411b852b1152239e744894a846f26644738a432b8e0b8411b492da59a253a468c24126c2193491d48ad97262344496895b0c760bbc35281f50c62485c3448f0b22de202c2d38e1d126e1b9c41c88ad2ade410cab6965713dd256e31d86a505de07d43188a450a3a3daa496cb9305de07d43189233148a55d449684d92ae524b678588150fbe46b42a7957291a32e4c31882ef03ea256c52289e50d1218c48b786a9101a202c3f28e1d0b920dd449b9192915b3c2c40a87df10161edc70e868905de07e44969137115a30844b1896711a23e6a4b1c46f235a39f4495c54f12c52346456892b12ca234417088b0925b3da4610892c926f18ec160900d04824bca496c971125a25acb2d893697272e4c6be8e870c56550c70d4e8785de35f40fc81ff0a662e4c31d8b2b1e961be4321854914fa49ea70dc2ef03ea1a248698e2d2ace169c5674b2b83fe0cdc59595fe9afb0bbc0fa899b172655a45228f0b101a1f94904954303ea557c2e44b9397260bbc0ff941f03f2577c17781ff0c6207d43448f0b22de20342d387e50b920dd49048a4523260b041208b2b285a35f25c9c2ef2422279431881f50d123c2c40687e50b920dc4276905700960b5c8c2958f294a2e4a4f2c63105de07d43448f0b101a1f942e483752ad656f420389e497270d243188a450d5214c440695030fca2e4c20785c8959f0b04120902f1d0e50b4015816093cb2b3cad349c3a80e563a177c2c505de2824091c123058a0bbc4a1962d2a81048e16282ef0c5a551c0918a1e90bb0b34a5f431793c243244f242ef85de270c42e42efa9fe2b9c42e8317057e511c08b810f1f861b3cb168e092af255cc70d9485101a54c43f285350926524c8b882ef287252fc8d095df1d1a1524b2854ff90ba511cab791911c36203440a87c70fbe529408b863b147a01dc11f9603184255b4924892f127e43241878f1ea88f2174a23962d2af23db4ab55447aade3db48c951198d1a406a4fcc3750951217642e862b2466434a42ed44710ba58b43158317057e44644fc485da88e14ec3159447062e0afc88c90d313f2045c31d86d9147a217411f8c212a8527e6785880d0fca434caa1898303ee46842e289f91415511e315920921a5446688c92332b794466a2395bd062e446431d8117147a53fc11f9602a2333c2c40687e50a620afc31895432abe44642e485c30b4e524c35081f71245557e1b891a2a88f4824ade49f98b4e1a84a4948698a62291218bc31710d2270eab4962d2acd21a635287ed062e5294acf868f0d5220343b795cd232621a419982b913f20d2c9c289450df2190c2a493ef045e0c740a09183127e15548c84869862e567cae69193294a18eca23868f0d52204c37987ef0d4a1b34434960113ea441411f92b52abe270c373846f107227bc6ee9190ac03191434c55cd8d1e406c8c8559faaee58b4ab8551189ee391218bc3170d4a2714785951110164824aa187ed2c01544618b89c5058a3c2c869880d2bc61dbcb1689e92a220d2c9c2822f0c864fbc50543178d4a567c34795bd0a624824aa186a90fda202c18b892eab3f18c4acf90d2ab7b18c486949c393e258b44c5492b92560ccc4e154d7845e535aa90c2a92b7932c665895211155176e8ed84bd0bb5569ead3852d0a5e2462595c201165552fe2df94be929b259c4a6553f803a54faa96c6372a59568e28f95a2a06b080481a428b8cf20a2a641c5bd2b990e1624a838498f331e46414713872a1c4a873c62d21cd538634994e0a6ef135c9bb552b879a54aaa9fc0b32a7d506e2dd941a9d1b598474642f183320bc2a96c0c32a5941963499064aa471524a91426381c2098ab11c2a90ec53a1ea3c8c4107f527fe5c1856a91a327fc4b289c31d0e2342522d6231e212546474895124922912a87c2c10222055c00c8e76a00749244ca475d8552543a11bcf0b10261d44406875f05524d1480194c7045a191c324823710221ea43ae497f86ea17224bcc979270a25fab30c07500f2145ab2fd0c1092633925d6c0cf175956c6317862d13054d66ad885a4a5a7190c9ac4a7b89da29ea8dbd48b079246da17cd2d31e4a0be2108c21119d9581e1e49606acbb14a4828565b86764cda4bbc62f0c5a25da90fc607243d590e316862f13314b3619a89989fbb0fcc44f853728f2530423180c11fb944c6120913094b329640248e0ea16733cc69582211ac93e4e1f9889f298250fc22b9174966b0f8c59a42c5858a28fc8598f518b66522c0859067047e3d425b4ce4520592cd6321902c947f52d4162804d147e0b048d492f7205d28fe2d882c5236e181c16291a9259a1a9416291a91f26) (ReplayFast.packedGroup 6 0xa4c91d4be3821e39da55cc0ad1fc52abe55c8ad7027204d45f18b0b04aa2aba674caf919d12c46028805716214aae22b864ea1af19d486b4361895a0d841ec52979a5e112c69b526d8c0a1b0a935ccc919a2195465451e585424d8a8eac95b2b5936e61008fc296731a7c15f8b3903fa3f0a495c2bf0d3e36e408787ff1f85174e2a6892a8b6b18fc2da81fb0ba54116ad583d89d3b153474e90c69e1f3c3c92584d90ca239ea74dd0451d36431a43cc47b0a7a13b443c952f08ee15b253dc53b14f546be9a686de953f2a7c82850b78c5e191485b928688b311648d751c783c25242884c5bd25ca58f27b5c6a11ed542ae341935c94bb08fc017486190c229741b883e323a93d6e10a91089b730afc7ad8b3903f23f0a05ed027017a0dc41478fc110c117de6718a0086d71a7c36186d50da63f0c0fc81ff057e16dc6dc867f27d254ec96a85ef0bee523400795c321760f6c1b5848328f202b475d91e49faf41a474d92489eb70afc7ad91c68fff3f5c3ff90ab05fa02fc0954f5b857e3f0c088810b1eb63f5a90ac8b72202237a8e3d3ff16732ce498091c5a5f63f5a59cc2fd05f62ce47e651b18b6e44cc06295d30c05453e1f69430a24b0fd41c0929688ef18e405883ed08ee45d2884c69f21af19e433e93e880bf1a0c296805e92cf1a0c3158966a067191485e49678d2e19142a78f42929b259c4a6474b8d061d2a801c3e31f5d3e761f98e81221e57bc00f9470948f0dc47b4494d929a568c5234f6ba42a03e47eb49e7a4da279a7b4c63907e63a0423a94c10cf24e3c81481b11fa13b96899907a9d974fec6a54e97847e269a743c63b08663fca73ec093071a0bda17fc7ff05fd36d69f786250c964c12610c52d1425176e3f8882f0bb50fae29e933307d60312608d109229d0bd631c83f106fe50c2005c0ab0d4a308417a8c2108f61a9461090d50c7202ac608800b0697151404891c680171a94055830718424354608800b1eae07340e585c1055e18e47ad8a7f22661834971400b8b821a940558c2121aa304400584d10c721674025834b14fd164e2a280912389002e61080ab0d4a002c17ad41f060e57dcae1400b815604543528307055e308405585c121aa002c23d859303960734a6f913305e9164e61086a5001611ec86a80ab0b8216742c98c11a57a0444aec45938a9218e4025935314fd002e61086390156164c00585971c6d164e61086390b2602aa005cc2121aa1a9418382af0c7202ac2e095f71c6e553c2c291470096081c53f8f6f1c1257648c28f5b28ea127473b86a30bca17c42eb93c124760d246b78cb71b8a30446e78d391b6a367406b8441098e002a2c9c5931c6d392611f90269c3718e472b861f1f5e022c8d84e018cf238240aa938e9afb587c30f4c218c7202ac352948097270fc40174b2b812a18e42a29581204e02f40c6823b047e3f0407d82b321ba449421c49e79422147c5094715908e19e438a49b18c72151499a8fe507e2570a4d3c53912e34c54746496b8c060ef42fd49658c720fb422b943092b70ea4a04492f9c2a39da456c60d07560f62431d17d20f6091c017484787e64b2238ac54507e6227c66d815b1dc9109e4ad9148863b0ae418e43159b12195470042378d12423206dc3c5079e12e2055c6a5046e170421380ab13ca1a942db89d528e902ae21385b70d4a08dc31c8f0b101a202c3e38e1d0156036c37388ad0db23e7428e9259232655b44b5833313de122441040db862a55c436786cd115a02ac213823701b61be438a91910666155449f40db8ade3c2c4058e1d067627bc431886701b64b64423864312c9211e31c8f8f276a580a06dcf0b101a1f1c1fe848901b6190c36d92ab28cd0c560558689084e16dc11b8847062a27bc4b8892e915b02ac21385b7046e1704a528847062a586486995050e2a1be2423c84701573c2c4058e1d084e16dc3528237113e22b432184931e9602acaf88371243a3a0423d943292e318ac86b44278d4a08dc31c89a713621b9c72689710582402c120896323e63de43118293084e48aa4b8c9b1046e269c35286e729e6393428e89e70d121aa44058e1d10261fbc595897093cf55c492c49b1934e08dc4d882c1125a58f24d8c6890d52202c70e88130fde279c4d88b2b965650548e1833313e926c64f38237134e26c44b8c6890d52204c3f78237165625c47a5862b0c8a56447884b2bac024f424f3c237134e26c4423c6890d52203434189cb13822494315884693631a9431c8fdd0cf216fc81485491c7e1be474096292c21269e35286890d52204c3f78237134e1b9c777851d13622e4c11b86a5134e1b9c777851d2c1a18ac4f349b1aaee49624d3cb2b0d4a1a24354880d0fca170430682372bca26c44f289a697275804a1c49a7855e1aa44058e1d294a0d247889505134e0aa46bd4b2b846e14f435286391f2619e42de85bf2052152437c833708f624c47408371071a26bc0554a43860e59124f2d58f13ab0c1ca0349b193a246844ba4931a0b613b44984263848245e47078c8300e6024c836914b23e6098a4b8c68f0d52202c70e892f12e250524d3c97b051225c62db831492d7540c49f93371249259692895f11e95258e120923a92b7091c8a545578b6e18e429b892d129e0fcc9d6932728ce51d411f802f2a7e44cc84c953888fb3a04887847d248d))) (q (q (ReplayFast.packedGroup 6 0x178e62485e295830104557c3d51b39178eaee8d9880832abc2eb869d158201040078609158a0efc6ef91450bfe178c33c824b1cbd2b166f481351892307a560caaf0c122abc2eb8067174a341c7828d7b04aa08846a38a950bc60efc6ef4a959bd22a5409a82ed183d178e0338ba507a20f2c6f285e31bb12afe6a38d07044235ea55ecd0119fe2db467e901d1a05018e1828062955f06ec18282630d7e0b5c4128f051a0e02bc6bd8221043e351a377c945037e28ba131caaf060a0b5c55e8067273e209478280af01d2087c54a83c1079a098c6bb8d030442350a131c1350dde098c1108be8957b0c147b788ba955f0c143048a959bd204e409a8b25273e307a532d52b21e5298e0398079086928ee58b84f915a126ee09a813715c926ae0259184934b13648fc49658c564a7a0adc15b0e29240e29b86391fba3e4a423d02f0cf651e20adc5390c720fcc4238cdb02b619e471f8e1a91eb3e0ca96909491870e2ca5a85b123ba18f4a608f83205a02c423a89650862011c8af48c1a43a20bc3d69068912b149c90e8889905e1eb486148218d0a486a207c6830c6a1f943af87e11576103c12f47ef8ada4aec8bf4271a7b609c471f47b38b6e1884387d407212d1bbe09a813917be4e7c57645df901a202c3e38e1d10410336066951c842342c410894908adb10f41ff881088971c743c184c7089650bc8124569806a01949a080d1192907b60f68d8884730aa445b41ed968e300425e8bfa810f07b4043823904422be42608abe84732bbc2608abc810f3354113822517b1018e35f86bb0c16182416982d71ede018c11c8f05104a0f4c1e083cd010d0a2e154898484c715a45fd8bfd168240745fc4087815e087c01f8ebd1e1a019c030943f20b248ec97b8157051606042b194b70db2021c47c88d70ada237446d84d3295623d2043ca3b0ac6021c131856d1206430c3da8729027a131c5a1456d9a2a36241108d5084c7136c26b8a6504c6298a043c563143a280cb1886172b06021c2b4925d1b1115a609a86ee84c7240ca55423980c63dbc16b82d30d7e1aec35a860b0c1208e413194b70ada235c46e88db11aa234c2b488de8adb1fbc98d856c84c752ec13185df03a62b5c8de91792429177e13181d30adb52ec1444263855e3d3c94982630bbd08e603182d30d7e1aec11c853f2636496c2cf847917064a142b6423985a6018ca5d8f6f05ae1afc35d86b50c161824444847b0772120411c962d0f6655e43878af311ae0aa40f647b39ede1eca444c50711811ece16994bb05ae1afc2408581051208e61578f39056608e480445819bee4a020f6cce909822f744448ac080c7018c0888f6f05ae0b4c35f86bb0d6a182c304834903da0184412806707a60f041e68ebd05162f243d98d5d0b011ece1a4889527a250dcaf892d9286616a426990690f661ec43da87e90e52468409e9435023e38ec4e248959bc628744dd8c1718362d1460c901d18290a2e29f960883db18240f68d5d05151fbe1578f4f1c764a4c2efd563160e0f62145c8c722ee237a0f6c3490c16182444a81ed051622ec9e894372be24b64a1985a90d2e135c8348289192e32943d88209043e089c3f780bf01862b245f285de91772b7465e428b830a1e1c949828b1c764b44461428baac641120f6c6090c16225429f88bb0b3e0a249d094a9043a4dc40f6828b0c4d255e26b95f0917714fc0c288bb11820ee47dc88c38692230c57993a116e250d461f898691870d2446184d725b2129ea8d84a691870d24ac195f117ee04dc58248c191523bbcab148bb830a5172454c3d90b36117c9494895855e3d3c71d92932ac60f649d390a2850b4f44a1b92d90b520a12387c8c3118222ec02f88b88ddf328c5b18c9f203a32822c8d39311f50a2644a8af280c7008c9ff8f6f05ae0b4c35f86bb0d6a182c304834900c63c14412806707a63af405780b1287e51741248289179216446ae95f1286650d426d8b708b2352946f1961711b616446b18b3d171204d464d4591923e26ac9bb89a48513496c95b93570dae58d2031c34927fe087403183c52ac63b44777853d03a616442b182890b03378c46d40638046018c1a493ff043a56d40e985910512236c37783b90b011bbe1ec8fbf1bc516460e995031aba57c496c9433037e135c5948ae08b03074c14485811dde42a45838d0515e62b5ca8d857311f516062c886d70a3a062c29b85808b23158c47c8d048b0355bc54a8467160e53ec13d95e705524142144c1d31641018eada80631f7e0eb41dc953c80c70d249ff821d07b211ec2c086d90c52018c9e88d5d286e57c496c85a909ae0a163d995fe80c70f6423d847908ce4ffc82994a500c657a465887e120a220bc154828880c70abc5908fa51fc23ee4327824915e633744ab8d05050a04dc0318cd5182a1bbc5e1458188f6481c1a493ff043a56d436b85330b2216049ce8e59037219fc71185a704fa2b14157870f286a2abc6ae470f855e2efc59088a91746255c6828ad719aa546c068844b0e1d2b1611d827892af2c145628b1d1646131cac1426d84da0aba459cd071af6089c592442d885a1692454ccb112ae22a445991e31155141e29985070b3a4fe49404885910a50d245ac62b26ed229645a88a496432b745948b209a0b341459182231a893e7e7cf9316a59b1b9471352c9864e) (ReplayFast.packedGroup 6 0x58c6988cff16ea03841414cff9a6e33540b18d3119fe2bdc07382838506347a67fc1631a620a0c68f80eb19fd341e7c093ae85070a0c13f8ca1994234ea67fc1631a6202146998441018e324c67f87010e061d043d4847307fa10247228d2d0c924e5c1d88d3b0bd634d428893671a0b05ac6264cff80c202b45fd4163810a34cc22080ad19fa1e943d186ff0f221c1c0b18d1f01c203ac0738c1516e9058e0428d33050209fc6958d1b19fe2dd40b18d2d07664b84681c3b515ed058e8bf8f7f09ee13e40b48163189933fe15180dd25c6021469983b329ee34b267ec0851a66031c23983ff19d333746964cd58e462dd40708d1f010a34cc32a8d3b1a72179ca1f4723810a34cc69b8441018e01ac3918be700a606843c787190f421de423983fd081210046968d311c8a13dc2ae84bf17cb0ec469a4723810a34cc69b8441018e02c405780a917ca324c072872315ee347c0288cd5105320a489d8c4c99bb0ecc69c4cd5810a34cc06387a108e64b842048c9b876634b2624caf70062014468f806b010a34cc22080c7015e10045d684730496093c3d08aeb1a3620a4a369095189a0c8c6954be580d602146998d3708822f947dd805115ee30861e08d3897cb021469980c70df61e8423984091a5a0ec469a83b515ee00c4a27458380a62f9a077ccdb1a61021606380e301d22dd457b8031189201940768c9317ca160c69a86fd0e0e1bec3c180851a7603a457b80e316ea03b464980ef1a3e031c0568c21193634bc66a83c51a5a4db469b8cdb278e328266dc16902d6313407d916899ab1bf438386ff15ee01441ee85670c36346ca8e93c7252e05ac2878c4c997b46ec6264cb19e4232961278ca18c36346a64dc0e901de0ee49714c219a62326c6108d2e9937160c69a86fb0f06021469d80e915ee01440718b7500d603b464980ef1a3e11149b493b1281612f42eb8d2b1f0a34da610cd310dfa1c1c0748af701c62dd40778d1f25c20ecc6108d2c8b0703b464980851a76326c1db85829937065c0ca8d37215a34aa2c1cd2f0e021d0462480851a7603a457b805101da324c0718b7501de347c06380ad1936111494b85831a61327e44e8c4c8b07160c44e8fbd1899326e37d806b281634ac8568d370896325e7e68be6989303a40768c3f815a113a618cfc7297930861548fee810b021469a8c1b879e34e260acaf717f74ebc227cfcd297902160778d1f050603a457b805101c62dd4018806b01da324c06394510df6021469b844f032e1e3a042c0c701de03a40718b7501da324c5fd8d2d15ee00c4a288aeb0dfa1c1c37f813900a2347c0428c4d02d606447da93c7010244b46988d1b049611340258d2f0c3a185ca139184810b1bf438386fb17f634b40778d1f050603a457b805101c62dd4018806b01da324c0638c1528161e3c695819317ce040404284051a62143c9b2816702d24f1c1918d1a810b0214041824f02d2427468d4c15815a02bc054844d089234bc69891230a1e436c7384bfb81de347c14180e915ee01440718b75006201ac0768c93018e0ebc697844d078634d4a2886fb0f1e2f960c88193189a44ec5f349e7986249ca41dc6830c5620122e1c73b01a615dc0e4415597f6504c0aa871513cd05564f3815517f658541f986390d9e0cec5f286431076188c2a4822f1d423c6c9e941558b86279c28e941317f643340aa86391829305e1828d6e982b5204600c69f060a0afc7e1804b18011d4e15481f70ea50cae0ab8241065530063ff8305057e56847ad930a82ab055424d938e8b87271c29389cc817b17142e181f501792fee98c8c21140d2fe6305919897ef18ec13d8f33011e3a5a5f4c1b51fa12f9634a86cf06761b7c417876f27a652bc7804a3f9c7a28fa5efc6e71bf12f6634e86c08ddf1bbc46f4bc384022962195c32b23692b860df8ae0977f1a0ca904ba592c640341508eb097473744ad78c12973b4bac005943697133e3c8994b879b36364c25e8d9896ef0b0491d4af385824b22043c08715e5129e2538c3e96db12f45b64b718a9e3c3a5b6d36d0f121f042754b638a1e4e1a5a3c45527752d1627991cd08f64b3a442c88511750d3672d834c96871cf439680f302962d0627b8562967b05ac5ce49bf937e3d0a590cd7d0a252c760898e14962f18bc9434b05a7424d8a57cc92d1da12bbe182869f27e12bb634e926c94b318fc2d88399048252d4898947514b12b9634a82df25ae3a82570c4e11d352b7610082c495a318cc9434ac58b6e1a849da8e872972012cb194ac1a58a3e5255ec2a913192abe10181fb005d2a566ae8d9c8bc704cc9a04041952a0f4c57085e300ce0f541e0804105ae2af2020caaf04422a541e083d507a62b845578ac10bc601040338add158a2b94576840915a12bb66a08de105da04d460c4ae59baa34f409a82ed18292b4601b915d0e1a2b443d48f8d1ba92b165628e3895bb34fc6ed82ed026a305a568c7090f023b9c1a98f3b06f6175ca714a9595c22abc56085e300ce37645d2882501d237945688add1a0e2a546a38255077e0bb46ef8c1f054e43ea570cad1079a0f2c55785e31a0e088454a4add8442341a54aca951a8d2b4616b85e2955f3c145688c49155d2b461ea8f051af52b263698b86958b0bb45bb4ac18bc601041834aaf9aee04d45fb45e3955e178a020c0411582)) (q (ReplayFast.packedGroup 6 0x2bc05880851a66039457b80a92082347c00a867b0cee36046fa865528b234ea08dc0150cf619dc33e80af0496093c6628d1a81df2bdc9d7804982c62dd200cc57702723d14a28401581de2dd40428d3301c2347c66a80851a661414697843f01de2dd408d8d2d0092102c69a840d15ee037c64980e11a3e0054286945100064b842e180191a55170e09c8051032a502c2e1450d810a34cc0778b75023634b4024840b1a6a103457b80df192604e42bb8015018e1c043a08d390032517c6954019816202b40548f591ef2178479a850d0031141608d8d2d081a03bc5ba80e1046b0ecc971411b881634d42068af701de2dd406f8c9302720214699857701c2347c00a837103b615a438187a90caa15b469d8d3106ca3efc2f383e081df103457b840b015a141411a8d2d023602a40588015015e03bc64990411a3e103457b80851a664ebc79086fb049e1dec68d86551a76186ca7b8d30846b046c05480b1002a02bc0778c932082347c2068af7046a3c841258255049e334c68d804f230a172c9704711887a34c2282cfcd1be9046e05480b1002a02bc0778c932082347c0428d330236335211ac40d15ee102c5fd411b87fa00540428d33080234c42048d2d06be2d8c62693b90236141405480b1015e03bc64990411a3e103457b840b0c36346c13f824f0e2208d43ac86ff275e2fee6fa80ad1f991c461848313265a34aa077c40d15ee00c42058d35002a0214699857728a204e437e87010e061c1c3a087a9160231345fd8d2d01de0ff4200871081df021469980c7015a020c239843d01dd2fee2068af7081634d401894510e061ea437e8707010a34cc2bb8015015a3dfc2b680ee881b10346108d2e881b03745ba80e51926102c69a8015010a34cc0638bfb1a5a10341fe84011a620d7c9dc8b6309ee31340b58191192e052c07880f31e4a2f9a64bc5770e563dda206c0851a6610fc0728c93081634d400a80ad1f1a1e943d18ee70f221c1c20680090742130464b440d81ba2dd4072840d192531260b584f71853526c6264bfb81ca324c06e8b75010a34cc063840900723e343d287a31dce1e04383936b1a96020c5f3849f02d2461a205c015019a34bc2058b7517f631246148d2c881b515c2064c29810a34cc2048c2898930f2c5fd4c2981ca324c0428d33087e031c0568bc91eb215bc27b84730f461cb43c88707081a217c0028d310a1e336c7e38c4d1782052a5fdc40b019a34bc00a80b10aa24294649455196ea2bdc01880851a6610fc26880c703762fec61887090e7e1e4c3d281711a5a15442398b0107fa1004400cc4d0e234ef46984551810a34cc063856f1ce213dc20684011a62143c626816b0322070a206c0c7015a020c42f80ee82e34ebc37e877f0df61e0c01884091f6e3f7ca7a8d4b02de05c43178cfa8817005406680dd01be30c40ed82839a5a0f2469c41db81be324c0708d1f01ba2bdc0428d331a5e10fc02b80c7006a348403285d70df61bfc3bd86551a763e146958195288253dc2068d1a82c7038497140cd877a34e200ac0851a6634dc00a85750ae2324c69a80e501d62bdc68f80cd1a5e0ef497040cd815a02bc05880851a6634dc2ba8c931ff62dd40728af701d6347c2b88d35019a102469683c925c103360668d31015a02bc05880851a6615d46498ffb16ea03ac68f8163049e32820b1c0ad015e02c40428d330aea324c7fd8b7501ca2bdc018805101d6347c2b88d350882031c3fb87091dce4b84153881d0aa253d41e48d2c819b02146998575192603ac68f80ad015e02c47fd8b7501ca2bdc220835908020aa461487090e0a3b9c3bd93690a960f9200ac0851a6634dc0b18d2f05062dd42058c9301ca03ac57b8d1f006200546988c49054a2eb200ac0e515ee03ac68f8801010a34cc22080c7002a11cc3d18707194a1fda00ac0eb1a3e01ac02b80851a66110406380ad0812186c6968d1b04fe0054779875b0e22449c0ce8be7189a04040954015849e09fc02b823320e2076c00a8cd322aa33fc066819d034231340808be699ff3b9c1d084c7182b45cc5f3440b80d6015c0428d330882031c0cb840b1f763bac3d08bfb08e62bdc2048d2d0fa30f3469c440b90020214699844108162bdc0738d1f050209fc6958d1b0fa21e943d18ee70f22186c698835908024da484283e5098e313427b8be70646059a3e8c0851a66031c2398401081b186c698440b832e200432180851a66110406380b1153600c45fd87090f4a1f4423983fd0802102c20684091a6234b4897861b09ee346c143855d0d26205c129816f01012fee03081bb015a1bfc5fd48019a76200468f80e701d6015c3248c9300d6021469980ad1f761bec60a4801810a1954699428382c634bc69b80851a66038468f88010506335632a8d3a850734c406e8af7010a34cc69b8cd5050634b266ac56d0f4620663c894f6850734c406f8c93032e038468f80dd15ee02146998cd51a3609fc141881899ab012407080dd15d6099c8c285cb25c5200606f8c93032e038468f8057010a34cc22080c710021bfca8e8ca18caa3282400c0df1926065c0708d1f00ae02146998441018e195469c8d3b0c36346ca8e8cd51dce200266ac0df1926037457b800906a6514469683c91a6920060428d3301c2347c32a8d3b01ba2bdc40082838bae50fa0b1cd3719aa) (q (ReplayFast.packedGroup 6 0x1c6498ee725c2089c06e8d2f22e60ef46fa40dd86a610fc1d18d4b29ea0dec34b85a9298a1fc432a9620818f2dd469c83d5078234d480e8d2e8093110c2208d3b1a1634da003c001000e00de4128af6802b000472940078376018409c94bd1a6a03e46188d37000e0054096812b22763dac0608c4d1eea4e5c6968d31076e13e42238d32802b001c03081bb027234d46188d37297a34bc94b8015006e0124ad4849f096a34b401a81b31a563134036819701f20344028919505b207d40638ef51e62425c5ba824b050e05ac79b40c786a600d4036819701a2014468f828128163bac3be8ee71a960df41d083a30c62130c262812d0e960b6c1888ff0809306cc05f92971a6e065c07c80d100a20b6408a8049010b04b427a869f05f501260b48d2b189a01b40dd856f0a7e063478a957f1a3d00de03081bb089d005603081bb227652f2003c061037652f415f8f6e800302b400a8037000e2dd406e80ef000e2dd406e8af701c2347c0008d37006e324c0428d33018e037c68d804904ce2baa06fc1970aea11049ef8741039101260038b7501ba2bdc02880e11a3e000469b80371926065c0428d330aea110400a867b0cee19f406380af03de0924662831f189a34ac0368748800f000469b80371926021469985750882031c02484730f4e1d049f080371926001c056816902d630a2024c0851a6610246968007010a34cc05883fd080244bc6984037802a0b5407280eb15d5001e27b8007006e31340248b7502d6324c07280eb01be012c57540df802a13dc00380370002460c0b4867b0cee54ea024c001002a19f427b80370a3602a402283f921fd00de00a800702d22ae2003c0851a66000469b8441002a031c0038b7500d600dc64980e501d62bdc68f80510062037c0248be702c64f0c626811b02620204695930f0e09058e018805100d61cc438580a7054a0202098c01502f6549206fc0011a6e00540ce81a1034631345f38d2b05e63a12024c103237100de0038b75010a34cc0008d370882005406380ad037615d40cb80df1a5601245f380fd1a5a04c42ae87790e860714a5e8135006d04c60008d37098e12fc5f28d2e81fb10249548f7e81bf000469b80851a66001c5ba80df27c103be09894bc81bf000469b8197010a34cc2ba806b0882031c39d87430f5211cc36d84011a7634c430d82870e461e3c02b8d2e800f021469980011a6e110400a80c7015a037407080df15ee347c6498051000e0124695828127c220a439d404982064282003c0851a66000469b80df192615d406e8af7018e2f9ca5e94ad0e7e1cec37f844b0ad203bc64d8d2e800300540b18c9301fa0004696800715ee079401a93511eb201245ba8163008a00540008d2d000e07940ed808515ee15a437d877b1a6602a427b917f1a620d9487f4049800234b40428163000e079457b85690df61dec0248c93002a34cc056816b19b63134698810702c213dc8bf40078092058c6498015015a03745ba8007000234b40428d3301ba2dd4024801502c6324c07e8f7f0e0a1cac0e193e72a4a3d645f3884f1899070e0428d3301ba2dd40008d2d1efe1c2c3a08049002a058c64980fd0cf619dc06380ad127a070c6c082f917ce08c608f892480930004696801502c6324c07e80851a66031c0b48049189a08c407380dd1a3e2dd485f803908123dfc757870b0e82195469d834d1a560a0443681c7103615dc21f8d35077e34ba118c169000234b400a8163192603f457b81e5011700d49a8404f81e62f9a024c169000234b400a8163192603f433d86770cfa021469980c7015e012457b81e500a215a47db86ff16ea03840ed80890116347c66291231a3634c421e951c809305a40008d2d002a058c64980fd0cf619dc0428d33018e02b407380dd1a3e2dd401c84091efe046c38587410caa34ec1a68d2b0502071c2368d810b062072000c04915ee000401bc3cb1a69001e0b58fe3189900060248af701ba2dd40738d1f002a058c64980fd010a34cc06380ad0aee00dc0b4816b19b63134698811b285610f45d68309064a000400382311a3500de12a804915ee03745ba801502c6324c07e80851a663dec3a187a9009e00dc1ae835f1a5e34c42008f8c809f0214699825502c6324c00a80fd1ef61cf4383857700922bdc06e8b7501ce347c0638f890106013c200835f1a6103f60ca81931a564f9c5f3403781ba2dd400a86770cfa02a401b8cd301fa4cfa12ac1631926005433d8677015a04d46c08be68093058c64980851a6602b403081e504aa2f9c0c983511a6a15dc2058d2f076603bc38087030e821ea47b9840d1a62336c024440d810a34cc21e8cfc881713047f5435180c2058c64983b11a5e15440708061002a0b545754255802a02b4098c103057e04c20f2cc3f02c7005433d8677016202b40728af702c636048528df482c7058c69680a9016202bc8208d1f015a3fec5ba80e515ee005433b867d010a34cc9d786fb0eaa0d442008d3106be03f4026802f1d4e07bc66990711a35013e00a80af0152092c12a824f19a6346c0f2804f20da09221a8d3af0dfa1c1c00a80af1e424574125824f19a6346c0f282c10491058e05480b1015e410468f80ad1ff62dd40728af7002a19dc33e80851a66031c20481631e42092c12a8cd301fa012c7538e5f06a217047064163815a) (ReplayFast.packedGroup 6 0x34d4699800702fe31340c88f7b0e7e1cf43a086ff0e5a5144002814b09ee39bc69781db19cd049e00c8d2d010a34d46998007000215c4220812702d205845f387f515ee03540b88c9326ce05b439f8743097a1bfc3d48d2f275e2ffc23983b316ea334c1fe82b525c505c60b08c1482db001c9b3874119ce33746974161810a34d425f81711a65049e69980851a6a15c400c8d2d009a00340038e5117ce12fc47d408b801a001c97b8d05116100660428d351a66001c00080191a6e15c4220816d1926022c5f387f515ee4d04a2d870302d21ea40b188108117065c06c84410ae2001c25f808b0aba13dc0938c4d01e6549c78c872502d21ea40b18472824f001c07d81cf02c6058423981af0f4a4c1c6958721067e049a0e7c16902fe03f45ba408b81b2001c3e987790f4e1d0c239808b295905b600c8d37010a34d4699816d17ce12fc0b8c571000e23ea0b6c001034e1fd40b640198032324c75e80010032324c0d58d3302db2bdc12a81d080330dc4042800100322f9c0da87f507b2117c2b540198032029e0e18af68033064c69980851a6a036401a8018811705a40b140859a6600041528037010a34b464980d9000e4d0438187a90116058c0538d370aea1faa053c0a7039d058e00083fd081202645ba40a7800e16440c98d2d014e05b40b18b7482db001c9a086fd0e0e13440b8816b1a5e313422f81b10ad5058e00680232b6a34b426881550002011404c92f721fe0ff462682d902c605b477a8cfb0cae347a053c00726821bec395800d115622c47db8b75008a046497b80f1189a052c1438e908117001c0428d2d00c2324c0b48fb716ea05fc626819101150216649800d07960f2415880a717ce03e467c82d51fb20212053c3b11a5e10fc1e58b1115ee0f2406c800703263fac2638d3705e61c049d7806516ea000c9718cf9014e09f478a42f38ac613dc0c98169000e1cc49e18c4d01f606c40ab8eab24c6357469542b1876234bc21f83cb16222bdc1e4804d19260364006800102324bdc07880ff01f231345e08be700da3fac2638d370ac613dc1588731029605ac5ba8ff7084a3fe2158caf7000e1c04053827d275e2dd49718f1519f10a966998283054a3af457b42a583a609560038169030a0952143c77b29ed09567db8b748117001c0458af6849315cc844945083cb001c214841916ea03bc69841c99db24da2063c00719ce102c7348c93278a4fe4626400d818e34d40068d33093e34e41248d2d20ae072469781db03ca09545ba41c9800e0f0457b93410e061ea40e4856d1a624e5c72285e707fa34ec221881084ab031c12490571a5a34e469a800d1a66127c00382551a5e0f0457b93410e021f040e484e684ab092469680c71a6a0034699849f000e0e74a7a83d90f121f0427385770ae2324c69b81ab030a34a2124cd39018e34d40068d33093e001c1c48381079a0ecc57b8d2f03de2dd4a4b8c930aee076c47d41ef800e4ebc38087030e821ea40f784bd098234dc5f39173192615dc5808f8d189a10045b18d3083df001c9d787010f821bec38e80ef09ce34c42bb8571192634dc8b98b6302022f9a0f2d4f50072102476541db897a130469b81cf9f8e2f9a0e4c5770ae2324c69b81ab08be1592063c00d1a66127c00084b51a5a031c1fe803702c7001c01a93410dfa1dfc6a580cd1a5d031e25a8d2d001a34cc24f8007019a34bc1a9816303862bdc01a80c72681070e000882482c712d4696800108122dd4a4b80450132324c0b4817f189a058c7298af682c70644003808a818f2fbc37e400d82c6031c82b800c83370eec57b40c7818e12b4259800d0336404a063c0c7036700040ce400d800e158c006419f9e4a34da0b1c0c70002058c0cec4510905058e1e38af7018e00041d78d2f096a34d424f8d3102c634dc22a84828337302c7e8416386b2001c25e882301de324c098d49716e904ae69783b91a71046e5f48d3682034f1462640ef9e9a4eba063c3fd018e324c07783891a5a1dac82b80ff21ae04b45f3810101c3038457b41019a6a0ff424f803528a21bec37e871d0efe0de40098809097e0402077c49f07a212d457b8d2d01a200d400383b700ca34bc37e877f1a95031e60d800720b63904006c8f91a6d001e0038c9301de2bdc063800d1a660f3c0038c930b2a03bc57b92e11f3e347a077c00d01dd042675e8c928203158c69b40ef9a6603861e98d38801b00040708007192603bc0e7800d00ce001c64981a7001a2bdc6fa8597292e389c76d40ef800e324c0e980e1801a001c0c28c9281bf1f4457b40dda2e6324a006c001001a34b40218af7000e324c69c83c9018f45cc6fa400d96ea10241b88467000e324c063800d01be3e8c06e40df800e324c0248af70812037c1258fdf0e1a1ea4408856f1f3d037e0038c931f4634ac0248af700a2033c035800101be05a47bf87050ef60ac4798827d051e1e3ca36819f033634dca7b8be7189a34c408081091d09037e0038c931f4634ac0248af700a21024067806b0002037c3d187a10f220ac413e878f28da067c0cd8d3729ee2f9c62693651a61037e408856f1e5d0376695807500ee01e492f8c4d1a3610c4189886a801b031c57b8b751a3e00343c080c715ee347c5ba80dd001b102438487930fee19541278d3b1a36186c0068d3081bb347c57b84090072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c468f8d1b252e4f7a004c01316ea0614649817f189a06440368169000a15bc0038d3301b2071439f87430dfe1ea401c8d2f00ae10fc767800915ee2ffc00c82a719a60ad468f40099a6600e4697843f00262dd40c28c93000a15bc003816901b200041e580091a6900e6681801316ea0614649817f189a0644002856f000e05a469980d9038a1d0c3d4873f0dfe01845ff8cd300320ad411a401987fa10943888472802700140b4856f002634b400c8af70072324c0508d330192001c9d781610e0234dc3a0805c8143028462680391926006457b80131a5a001405283c31a69029603a80c902d215bc0038001275e1bf438087070e8207149b381951a6e34ac22a907d1ea6346c9e38d1e814300e403d80050a7e47aa01cc019002634b40b4800502f6072c6268c15000e066401c858b0b2a34dc69a95270e3e1cb49e184f709f2159c698403995ee0324028806b1a6634e40508039087e0ecc69740a195ee001c37d93ae80730664003871d0e561e3c76b908304fa0ce416d8309068e34aa00cc109007234cc00280131a5a006400083cb1a6a05a42b78007076a34bc21f800980121fd45f34009832652b426080090e7500e600983c71a59006606783c71a65004e00980c90196042457b401382d200142b780131a6a00e45f3801907a20efc6998d2f087e03f200cc1690ade001c57b8fb71a6616546498019295900e60098d35000a05a42b78007000203e47928d370fea2bdc7db8d330b2a324c0cb8d0680331cfc37f93ae802700040098be700720064045cc4d000a15bc00393af0e021d0458080dc8073004c5f380f902d200040d6817b192600e420484051a6634c477087f515ee516c69b850f1d76091491a812e807300e40038001018e00663fa8af6802700e40b480050ade001c00984c1097e34bc69b801902f6324ca56873d0e0e020c1fe8405224634c200cc45f007205a4002856f000e31340cc80f300320ff40454019989a03cc0cc845f000a00e40b4856f000e0064045c0830e0a1c2c3958741029652b427b8f611925006603d8409080a34cc698858b0b12391485f914c8027001401c8169000e00643c4870b00263dfc0418d2f1a660ff42028d311c8a13dc0458c4d03321cba045c169224605ec69b8c9328b6066a00cc169000a15bc0038e690e824f14a568c4d02f6324a009c353007215bc003936b26da0e849b48d331a6e02942268d310b1634ec6498f8904963e9c6528d1e800b001c0008005002634b400c808b02d202ec1fe841f16ea00e40638af707a20eec3fa8d351a5e2f9c26080a101061c24382872108964f1464f8d3681430014003808b02d202ec1fe8019083e2dd40098d2d0072031c57b83bb1a5e0f4469a80010fea2f9c26080a101963e2c649878902f639a408040c7a75e03247d940bb800a06cc00c408b80320014000808b083e0262045c001006e2dd4002801908a2004c696800101160ee469783530176120c02581f5000e4ebc37e87070192004c6968039001a055454d83fd1e42020c706824b066a170431991851a36093c114874f0dd502ee06480070002334c24183fd1e4207dc706408b96ea001400c8451011602ec00e8029000e004c002801908a2000424183fd1e42092c7d5820681170184006808a81772dd400393af0dfa1c1c0008cd309060ff4790915d0496094468f8f311dbd022e04581188033006469a8c1b0009006669c800100321fd457b80131a5a34c41aa8005000e0ee4697844501762dd49d7840501de1bec25e877b1a6e0f9422a81b522d502ee6988005077234bc22280131a5a000400c87f515ee00d4028807100e602ec0b4818502fe324c62680d128a2516c0c886fb1a6e1e3c22a81b504fa031205dc045001a394400ccd31002634b4002800700022f9c69c83cf07720f4c69a8d2f15ee130401a801901de4da45ba87890f1a0264734870307fa4f14a288f49189a324c27b81a526e5022e0258cf8810b2bdc00393af25c633e477a8b748033004c6968035000e05a47da8b75030a05fc6498c4d01765142009c005000e0f0c1e383af1a6a2bdc697801317ce130400c8d3101de4da45ba8789212639a40bf810080332bdc6978d3517ce13040f281b280270014000801308320672009c00d01f2013408c800522e6324c1d78d2f1a620f1c57b83c31a6a05a408d84bd03924d9a002cd33010a34d40028577192645cc5f38d33010a34d400285771926049c69b80191a5a001c0928d2f0982004c1e68af7018e339c27b8e69278a31342878d311e9203bc1fe81308027021469a81251a6600142bb964f1925001600c8d2d1a6600148b98be7002610fc21e8d2f1a620ecc1da807900924b8a009c1271a6e00140428d3500261304697845f25a1004e0028001024a34bc0098199011505b62008b74824b0064674408b989a05ec0ea4013810a34d469980071cd6002437d80132b2a2bda009cebd000b006469687d1000900263c1871d0742004c09240059a66324c00c8d2d009a021469a8af7000a00240458b7480130364000809907fa1094698843d08e61e943d186ff0f22514400483e6800b2bdc6998c93024e34dc00c8d2d010a34d4003816902c22dd40bf8c4d03223dec0028b4317cd058606c800700624ebc37e87010e0e1d04041908716020ff4400400582d22bdc0938d37010a) (ReplayFast.packedGroup 6 0x377478f854b091a11b423882f121f106ce9898f22835b196485e87fd0cc652ca0cfc6850fc1067633a867d092e1ffa0cdc2e50259065e98685ce832b31bc59e8cb6832314c431a86ea82e3534c5874059844601620b6c4d319f5058e276905b10f1058608b9603005a07e4ac4414b8a223862098c5b128f207ec101940f07f200ba095c4890bbd049e3219250824b11fc757411b8d1a37744d2846707c63a0a084c20d000104062d785cd0762512a077c07f1519037e19b900b286d0376af2862d0c5628243158a1501ba03bc356880d0f5a431c06f810081c33f941f889b105ae39246f840df901a1eb404a86cb09560dc488740dd81ba038406f86890c561aac51341018c56289a077c62b09a903863158a1481bb18ac06f80dd1429037e31588dc81bb1b2c27186ad101a1eb4252866909c61a9c40687ad0d9603741b884aa81bb121427186a70c5620543ef880d0e661b2c31486cd20524e3c740910f24ea38fc0a0807b02ee25ba06cc68b2432177206bd4530bb21bb43c540cd855a2bca065c08f04ed031e58d82251ae1008e6dc892b004618241b5402399c2008a05dd34b1635029e9f28000814b2c94b078cc0814318246b7408b9d0a4eac9468514810b3394895404f9d7e0c0a01dd52311e2499a01cc46108ae0f5a01bd2d909c2357200cc0af052a3d1a00ad4511df63dca009c0511d8e5142004c05101a23b1c0274007a822158a002c01d059e40bc04b4001800a002400a80191a5a00ec697800117ce03e40038d3302c6004c8c38af7007258ac5ba4013a0ae45cc2ce81b51c41001e01d812a800300ec69780151a6a0024002856f000e000401b80fb189a070c0098d330772021437d87010e3a1d04a938d3708f6162c04c8c9316022dd2009c1c315ee00dc01d8d2f003234b400984431f9e34ea01bc08b189a00dc0538c93003234b400a8d35001200142b780070002013c380874116022dd40398045248e026408c83852aba591201bc0191a5a00240028001006e34dc2c6858b1a66058c75e8af7007202845ba40378116313400a8d35000e0004a938e690e0200dc00c8d2d00120014003800126824ebc6998b750b3202869238e270131022e00c80150012022c9fc8fe120ae0172045c08b1a6e005469a84bf007634bc00c8d2d001200142b78007192616741dd8af7006a013c12487010f82139c24f805d02320594768804b05dd022e00c8015001200142d1905f20c2017608c804b1ccd013e01a94508077006400a8d35001200142b780070076127c29d84b901fe013c5f384c127661efc3c1871d08964da49e28d37197a34c2027c005007614ec00c8015097203fc24f8d2d06a634d400391731926208c0cf403b80760004002801500320e7423d8049904a0f6201dc0151a6a00646968009000e000404c8b75007634c4202804917ce461c57b8fb5275e03bc37d84bd0ef645cc69b885f192606d46244049807634c4000800901322dd400a8d35000e1304077803680770004004809916ea00ec699839d002a34d4002856f000e013c5f384c100924a5c2c58c9300ba3b0c626405daa022c02027c0151a6a00646968009000e461c57b93af0df61e0c9b68d3726ca022a024c001001202645ba803b1a66005469a80191a5a001c2608f8b0f1a1c0c9d780e08077005469a80191a5a0024002856f000210fc0b180cf002611cc57b87a50fea3b9c9b58be68033005469a8009000e337469780191a66424c5ba803b1a621f4457b81db01dd00ee00a80191a660f1c57b835f083201e4004909316ea3374697804d1a6a001c9d786fb0e021c743a087c10076127c1cd83c5233238f407c80fb17ce313426093c48077005469a8009000a15bc00393b309ce2f9c25e80f922e634dc8dd80a0803333746978009000e000400c87a50dfe0124698803b16ea4ebc01b403b884a026200cccdd1a5e00ec02e80151a6a10fc233804d001200142b7800703862bdc06a8019009e11cc5ba8d3107fa4ebc1cd870107be1d043e085cb05de13ac25e84c11a6e2f9c5b19173014331345808c9280bb0024ada404f800a15bc06a801902da11ca024c0151a6a3b9c0ed9368807700540048001007600ac1af83851a623fdc5ba84010072037a01dc49f1a5e002400380010fa22bdc01d87a50dfe4ebc5ba8389013100ee06a80151a6a10fc002856f003211cc5ba83fd03dd00e600393af0e061ea4380874101920024002856f08e61104221843d1a6e34ec69891bb00f232c46268d1f1602012464940198012424c6998001013200142b780d5003100560668d2f002a306c69940158002209457b843f0506004e00480050ade001c0b193411e5a2042004c0050ade001c0b4801316ea01140c2817f192631340c880091a5a00e469980d9038a1cfc37f9341002a2bda01cc0091a5a004c5ba8185192605fc6268191000a05a42b7800700722bdc01a80d1269e071201cc3bb000a34bc23d80091a5a0d4c1e88d3500ae004c5ba8185192605fc626819100da01140b480050002026c01c826f04d6427c71f8cd31a3634dc01d81dd26da1e1437487f5009d00e62b780071a3e035c0e2873f1dce4db469b827107a64f3a004c01316ea0614649817f189a06440b4800500120ebc01c83c715ed00e62b7800701a2071439f87410dfe00e45ff8cd2807320b4214943d04ce)) (q (ReplayFast.packedGroup 6 0xdd494882a48383550486941bd80ce039402181d8836b14ec29e956082db4e4c0df823081af0a3406b416b81f63f840bd805c82bf18149f1411b96720b9207bc2a900f903d626d86f481e32b5c043859080fb01f445b40e3991e32641108ca880fb561c48b40538d0658ea009c1bf140d0046199852b0a9e1a4c2b7811b0c5a11bc0b686450c8e192407190e71be638c49bc8805103e538474c84db067a1ee43b687370f3e0704803805300220504188816b05e2057c80c8485091e0f8c1f4851b0f2a21fc38c40118a56046c316833301c6207c39b81770a9e14ac08d862d08de15bc349833302da191c32480e321ce38c4a708e9909b60cf4402876d103e1e7c0e090070c8a1cdc02980f126f21ee43758169061201f403f8013002203d407b815f097606d47f38ad3077631da0dacc2b07762b2a0afc4cf06b619c207bc54f0c921914349866f0576133c52a8b73082103d624882bd01ed03c61998169061203c403f816b18fe3f9c6198011a9d23b743ad801101ea08cc18d40f187fa105c5db80091fd22cba029c3fd02d20c248548bc900a615ac22d845f01e205ac20b8371001229542858fe9164d03c6078815f1fce31ec9988c7482bf30bc9988c2681e3130476e8c7501e2057a029c3fd066606c40da81bd178a014c76e8177002203d403f8756837b05a40b582f101322d2a071c11b07fa18b4237816d0c92191c2b780e30ac642a427b8297037e07040de83971faa15ac55181b1036a0cec54982f115210e5e22d845f15522a94038805728a90a5e2b780e302360ff4854846f02d239b454b40e382360ff4316846f02da192432386450ade153c2958aad01c62a642be95ab0fb6114c22887c7154e2aac9aa8359214e4ec2071c56f037e07040de80e308a611445538aab06b201c420e40e38906428c07480e3153a2a2c5478051275e1bfc896416d8a9e1a4c73f411b872e046c0b683330a560a5c1ce856f12623da41b88a33142e18ac82442978736182434e816d0c723e3c2db811b066614ac0b48309052e0fcc2ab951728ea38bc7ce8643045e17fc1d7921d0f7a20bc03d875f06ca57944c68abd04b90a5e1cd860902da16dc08d83330a56153c2b785630746051c9aa8f090f9e1f14321877520f6472c11782970636199440286510ca636347e08e0487470e8c26d88d887470ccc2a7852b144e369446c439d873a1f6c92489110d0618ac6f98906873b0e5c08d83330a561f1c1b2935515090e6e0b6839706660e6c51b811b0a5605a42a78693073a0e8c3ed924912261a0c3158df312110e8e199839b0a561f1c1b29355150d0e7631c8f8f2a2e24c42ab8643177226fa1cbc11b02da0ccc295864524fe259c41788350f8e1f7c9aa92491182241449888f2823705b4a86816d23ba0ccc1cd8a370c8a23048ee8333073628dc93f88350fbe492441787c726aa242447b811b2b0905b60b683330a5628241b287db2492234a0b6c39714160e740b68c7914010e76199839b073a0e5c51b816d291229020b6c3330a56153c34984d307461f6c41785790dba19440b643a38f5a4f2c4228629299d0e76199839b0a5629441b287db249223b21cdc52b16e10e5e93f8831106a203c3ef915b249223b4322852b0666259c93f88350fbe230492488e302d231e44a8437d89b61f621b5c69d1d650d963418ef086bb182c81a43558a7e414a1a9c53b06a35254a14434d8c6214b41ba9390868f00bc0fc827a86730804a5c4325867649c2011c30500450c7e315863b0ade055435290d30dce3c2c40a87df063e464c71b914d14022844237854d28c615e218fcf0b1016387440986f30d1218ac49b900b048238b419b81f52386441450b4237846e2862181c60b21c6529c7ab82e285f3044480b42f38a4612342aa8a6d23b620bc3f287c7180a528a172c305125504c6a06813085c74ae45a242cfa952279a15aca6521dd0ac624a9124855b14f423b42a58a5a27e20cdc2db0015040e081819a853716ec995429583324f0a082c1b502090a1e3259468850711fc6ad427d95ce543a13bc061165109c6a0b871284df18b43ae425585c649e2128c5bd12b5093e29691e2849316dc307423595ce5552101c62d03f711bcb2e41ef8f5a431a0f2c1f522dd040635f8637020107761c190f283b7030c1fd4131826229620b1c38908f6434427681631592124c9238edb16d5075657394652af9064619a819082134f9408441d18c0a4ce20e1d3a1239503f6322924e819f033c07e416f8f7649f208dc11b09e22382091c3fd0245046e08d84ed11b5046e0e1838f09a21a24353880b1c3a05bc7d5860703a216c4925927f0c8623ac44f811b120d074627688e511fe24c447c91de8387235c0b781c31262234a0e1c4d10d121a9c4058e1d24961924321927f0a9e0744315880d0f8e05bc276856311a6002c16d81c3120e43ac2db84d10a82519c8be863907c6384c00586a112d60854a4781d5079e0e5caac88af012655e49fa41d58d42373c2fc82e3073a19fc24284c883a3134434486a71016387440687c702de23a447e924b24fe190c488946712620f8c8fb416f89da134423785290c5a1a2435390cb1cf6203440988150a9223e42a787990de61f7c8098841107e50941f1841302de3b320e7c29b1ab107261ba85a9294637fc3f285da838b18145ec41c389b2) (ReplayFast.packedGroup 6 0x216c1988f010eea20dc781887a802b059c03680150a920244428886710b60cc47808f1b29f102460488015113a1a7c034806d00d6042c18282bf29722d541b68e3d1d45024600a889d00da01bc048830518a10246433806d00de0d2442d833b18a500560378091002a0624035817f170902460b3885110ce221c048854d00da01bc19883190ee21e7444083f3200e21ba048c015031205fc793885b00d601bc1828b7c802b06240b3861b1c5e18741718015110e0e9404891cb11224e5c6fe40918c2e060c36c861d1d921abc35d8067082602bc05f8243215e458433f810720f2024418044139c5e425457543a582ce186c171801500d62ef45db8655055e2e3a00ac2e30c3a186c82a806b02ce38bc5dd806b23960ee400a8890872f191444842e3910e153c43d41898312186c0c4816700da01ac30b861d05c62d74642905518fe3b2432a8c6285c70b8c1cb905500da01ac5af439782ce4154304844c85c701b403582e316b6221c6408397030a311a1cbc06d0ae631f435f8c6a85c7062430e888708de21bc2a681b1913e22020c4c18900de01b462e93a902ce41541578c550caa313a0c4c06d00de31649d4818920aa3154036806f110e15c462b86b918b506269d4806d00de18440c48c43110e15d482a8c5482cf10b41cb81b1074a01ac038806f1702104c0b38b9f1d7e41f20b3c071036201ac1cb816708462ed20b3c39700d601c40d88413074a10b417181671692113c5d8887b098e2e9c22a806b00e201bc5ed8b8088ab01ac03885e71765108e2278422885b0b8c20983970362113c035807101860e940b38b4917623bf45cf842d08c211545d3442d80e201ac21641b1889e104c171839703624ea4236910b1e524472236c06f00d64ea40b38b3f170a39145bf8455898e21ea0d8c61b00d24ed40d8917d1be106c617181b0889f0b8c2b1442d976a108e36d8bb088270e5c035806f1c1e090416b8b7c85c70cac20983970c8201a4038806b00de0fcc88782e3165643745c093a1212e0f1c5bc8b8b044a2ada209c301110d0e5e04a81b1110e0254195830180d201b4037886f10ce401c3cb876d05c6400442d42e3821630020d8c07100d6221c0d88797203221ba0d8c8810f8a01b403884fe81470924a3c4003a74e000a00acb7b177a17645d54003a08e1b9400a84f30006028c209842302f60e92051c53f030a10b200ac53f0dca4ae42799537000611ec20982e32a5e0f64180839680071b94279853f2a6e0444823856f02d2028c00a817b0b4a167c00181b10a1e3d02051d49724850056036806b00de2d4c30b83a48007000c051807100d62ebc5b38015156d1136448806d00d601bc5a983a51c5e186c5a88b610bb22d5c1dc8b5e888b4d8444842ff8bd24bba12ac3fd13390796344893703ca58c202dc2ff00b6080412a82e5146d095617f805b040228cc0fa8a210d263c2c4058e1d0c5624dc716405b94420bfc15f8fc32972237c12a8a3709ba2b7402d8a2f0c1a345c27696312c7a2be4b1642ff857e111451b830529722bbc34f8fd905fd11164c78445146607dc352860d055e0aa4225cd6f05ae33c2222cf0b101a1d7c4c782bf058a07f410281f5268a190c31b9363045e2884a6386cf28725214514810b24f5016e02d84418a9e288202dc6f9066e110402d89451cf2237a220d13d028228848028a28887f090431d8f17108e556c3114439892e124c24a8405022600ba05cc43d28c602e4005841724ae20344058e1d087e10e44c19119130910e63e3800b015611044e284391e0627a221cc32b08722812220c7c7015644644e38f0313d60cac21c8a10887f10f405c800b140e44645094439a00a10e470940b9801602ac5018115143a02e4507443d822a02aa21cc14107c6211a20fc2c1297510661608ba4882f106420b85c1083e092c3528123127210c6373960c88530a84845441f822a106220ec49328ca49a4089906c8833105c12584190662107c20e89f12a9a55ea20fc9412a9224ea20ec2c128c61ab440687ad02aa10745098a1d28fa5214503871514491076a3186ad02aa10745078c73143602e438a8a02883b0b04a118935219110660aa84018c66434a048c5450c7250c421c80910801105e0fb81690496170420b83350c6629140aa82ef1e1620343f285c50b4e249c91e4417866a18cc0558a45242e5374785852b02aa18cc40687e50b8a169c91e8a2f0096597a091c12303ea105c3188419083a0cd4434441d882e250409181f50c62485c05582bf0a5202e4522956b294a50e43448f0b0d4245bca65866b263a24fa20cc12303ea105c05586a50c62485c20c891f12461a24785852901721a8478888152ad61f7ca65807d135223142bd44198c62048c0fa8531148a528478588150fbe22dc9249572882f263431a83fd038348c40e0441388f64ada206d40d0c7e2abcb1c802e88171b9c8294409a3521832202c02d0c7616fc11f83fa880301e45c943fb8c42541c31243e9a16217cc311431195fa26ec18843e780b202ea1f2c07300ee01d453390fd10950eee10f80868747087c061936e873b3dc49d5859e8737182c8264397877254a21add3a1052209d219ec45f1f7e182472e4311959a04e45eb42bd972219ac15242bb867645da01cc03917b50a5e19b91768467019c79e827a846300b41a995b483b3))) (q (q (ReplayFast.packedGroup 6 0x26140d6847714321a7c2478a150bae18dc2d88211162e1fe470e91c3066e103a1a0c413068111de78588130de611dc58b898488ef11dc247c48f0d2219148ec909a891f0cdc0d680d91432123c7fa87e2891f06b434f8209081f0c149c140d98c8a16a431580d901fa088490b44078a9a29b20f2c5af160a17ea0d6c1e5080e28640d686430c8a285c2d881c326c506b62038a1903ca283c0d686e51426487441986f319c6543450041ad880e28640f2860b138e283c34d8877081e123c95c84f326ea285c33b867322ee327419b92d9140218b424888330dba15242aa8a110a664ac4af5859b24124784233956b035912463798b17201a2612247c40f080e28640f28a0f02aa284c2a7921d106620d437987df091e13448d6857b11aa28040df91651275123e30586c10ce632742fb440f880e2864322840f06d6285a207c407143207943228a1702022bb2203c1e5058a101c50b8645268a08044c2440783ca27ec0f286070d4a0abc1458237860e35ba0f2c9c7142a18ac23f8a1900161a3c0558a010d5220343f281e5130a0a2c55d81f7081e08dc203916f2af619ac160816f141e4abc50841e5942a28644e3868f0d52202c70e800b140202ac0f289eb141e0b8446a447f88fe285c95c8a130c12271c46a8a0f0a9e1bc408f89eb05823b8ca5d8c3d13fe0eac23185fc890737ac2b98cc088ff28544e3917722020cdc96c900b130911de56e8a1488e30b1416b808488db1554ac14455838a4ad2209c7770825002642984171141000e0018008889f000c767444d800651b2222c0030dd110b600187188847000c3c7441580063baa209c0030e2d005e0018016810b104c04286070b5e1a841d485f525f2503471e9198810b181c2d786a10bf646346d88217075216bc30385fb23ba18dca06902d032e02142f68e448827181c2d7829b0d4250347d592d520cd104662f8d57062635921d3c10b0ffd0e969c0807d082e46f21cbd1cf04350e3e585888e86b70bac7e2431da33a0d6a185d3ed146d05ae160804b02d646141964301a3e63f52066c349258a0332171c3f111850b56733870f20110ac62a6855513bd09a657686d32745097646c81bf144908ae05780b1219d07461548988838b07e410a823f227d06c66b583bd1acd060e134918482ef18342e583d882eb1b942798ea8801b13dc5e88007028e0ccc2928a35144605143e2883a800f50341c7810f000e12548e44007871e43440038a83000e14d42a4851307f20e3c08791c8800f043c1c791c9021e003408b9017071e434429a811702ea0fe41b783a7000d05d601685351d1900361c78117202e4724a449659071e43442b182d705aa19fc51b86a30c6e0ac41088251298200346d985d91ba2193ca00962682cf11bc31694b506e2104459a90bc82631a147c34071858240341208f332c62383c14982b3011a58b2037c1ef10c21f6c80a406d80aa0144115406b860e0002034d4651c79005635092d5086600ba001c00300d601bc00a88510c5e0aa4785880d0ebe096c0fa81f7026100560018015109201a4433833315ba222c344862b1e22410c292852f10de2204a21887480d3059c0019347066e3d2c3218645088900560b3800300da202c70e8069268e0cdc7a591c3002901a6034886680db3c2c00140698006059c034806d00e201bc15f8add11161a24785862b101a1dbc3e3817506361b3c0bb81f503f207fc90b8e2d1122169c33586a10a0217bc440417780063c2c40687ad0fca2b744458115165621d415e886e82eb059c0018add11163c2c40681750fca18ac336830b017a0d94437852d022a21d20bac0031e16202c70e80691e96470c32188911d0e4ed46f84167800601b4037885b0d1e1aa4406876f02ce214456e888b015610644338f270639059e001885b0d1e1aa4406876f0ebe1a94036806b00de18bc15492ff04b64a9c4334131858a222a001c13110ea225c0018c791115000e0c181670eca200c3b087e700062144317833503ee0c042e28ad1177e14942d38643036221ba0b3c1830006214419a806b00de18bc154825c826320f40c1800310a20cd4036806b0a5e05dc39a87af21ea21ea001c175110e060c0988897000601b403881670b62220429281c51ffe1f3441a8339259a0744567885b1122566c43341c58262220444b86e500da21d443d84ef1e1207141cb416782ce04c44404167830605d40b3887b0a4a225c372806d00e201ac28187cb0f3a414c29d888b082a21d20bac003109204c400181750666219c160963c82eb14ac098806d00e201ac44084ff0f9e1ce40ba81bf107904c600182e3109204c44968867002221ea098c2e30006212443790070c5a1e6c3cb879d0fce38743b683a510ce04c449b962d111607d42e243a58a5601b403783330636199438d436d85820c66120863b205e4034284833721b2188a180c68323810b8e31d8897110e062637294188307000c4244167912e21bc9668886812313b4608401592962242001c897000600540488167110205be1608c2282cf024442d888700e220f40b7887a8123221c00a80710d3e0c140488881022a20f443a84e120450246163806900da01c403585392562055c1a2834318d22d5419683f71ff6091c30e949f0bdd00560488305002a01b4038806b172e05fc634409182ce01b44288867110e) (ReplayFast.packedGroup 6 0x83e515820f09d6083c4c48a2b144e4d1432284711451083e1079295041e005c0fa8b2b0485024608980908487005c08a8242841f28ac785880d0fca424451586891e16204c379880d0fca18ac71585c50b4e16b418581d12806197c3218649041d033e067825e841f28ac78588130ea220343af82db002e05a41148209041e1d143838f7f14522624350860304b608bcadc430b94563c2c40687e50c56005ca0f811501c2090e51588d9024e3db450241db8b6218dc1fd909503b623d20e7c3fb039e090c84a42cb8b6218dc7c1936307f60774a00900884bb0b1ca3d83272a960ca212cc475229d03862e4837101c108f635092d48417190c322830a83871474726894c802f005c12c893f0386182495c825d03a60abc0e88ca883870b2c5138a29002e44044c441a1860a24ac15f8305254a13c4a1d401783421904acc825906764ae40d0801709e24bd411e81c304ba24fa0e1c20b04b20cec1a492b9002e158c0e986091ede13c46678ccd17ae330425f95f0802f070c12c833b2572082c0d083fd04960ccc49f81550c5606b443f8a25002e236219dc20b139628a415d829713dd082e12c82cb05ca09640e1833325724a9426884f114220554315844483870b2c51341a18596289c12c82cb03420b940d081c3129a0ccc41d87d71396580451441c384b21b940e1853b20a5070e12c84f30dca3aa40d082cb0666281423f805f1451068612c92b9129a281412c8683066618c43f087fb2572220c5128ce302e7190c0a6d3ef0b6e2b140e140178d061b4439c86eb0f5e1da439381bf09c23f5c0b9938b2712296c09f813b0cc205e40d0837706e619bc24587f70e121c1439080170e5644a4105814d06760b7a12cc25914550b2e26a82010c7e0b2c4af810f070e045c20642cb89aa0804b23825909aa080428282cb09cd14163168bf91495139e12c802314c10b2e26a89fb0596096419986850fc220bc26c860b12da28dc53991db26ee240226cc2012331135612c833309aa26dc4b680070c5e0aa44b08a610d0a1bac85b87af146e4774525876303ea487c1b8922889ab543463c83332b6224fc0118a1b26ee2362165d18f147214c44ac425989aa18e426c82cb04b21a241998f110c5618bc4d982c5040a07f42d891dd071657544da80af23be025c5408f5e89b3136426a84e70c7a0b140fe820505960964ae7940d0b624dec8ee838b02aa140eaea95db1501139e26a82cb12d2058c4ae44d989aa0b2c273841702c64cea26ad54309aa0ccc86944d585960ccc36586891f3618bc4cb42cb859618ac27542cb89d60b2c06c8a2885970ccc86984d50d4a136417781ff03f218ec87695df0595136626c833321a6147426a933b08f6190453184ed08aa3ae2275cadd144d136656e80ab01be278a26acadd144e0ccc315923d21a50966160963d1e1620343af83332b1e08bc26c84d50d960964273c91d2b2e058c48d44d589aa3c2c406833306c9136694a84d589b2037c1628add03ea074406f86a506661354a4491dd059656c486944d9944e2b740e88989139618bc07e847100b513569888f1c86671364513833309aa28aa199cf0b127e0cd419986cd1312202c70e8689126e4acc03844d589aa54c419982c109ce0c1446844e789b2270c19944d5945224fc19982c109b213545138297060a52e434f81f526f90a5e4e582972015136626c833393de0ccc49f44d9927e2f0c26ac3351311133e091956885c3402c12092c5019a483206fc2e105b602ac267954701be28243478f9a899f0b6c35282e10fda1324267804b125a081a267c2db05c21a944f242e185b602ac50f89f305c22372264c5bf0052091c16684a328ea47f206fd5410582037c46894d1146513160f182ee89874e849f644bd8f5210b2215c461085512ee4858a6a896b08ec98987d480df138403743ef8a72190404a83ef06fe10da0f9c637011f07746f8400d822a251c0068a310022288a006c115128e2264276808f06a6007c014802d058612d44c881f92c8a0c1c0068a2b09263984ad0863b042207ca25ac007146a28345df8946811f13b44a3905b001a28aa037c54d00dd0226044808f268e0b1ca3d902f1882054c70444b3962e37eca63406b841a01aa255c07700f23eba251c2cd1afd124609385211311123e093959312aa128a23bc5250fc111164aa9020882b174c5ac4413acc257ea207c0b3016e15aa19cc20d15c90c7e3059374824f02840118a1915ba048650a812101ae280431681ad00462864785880d0fca028419c8a170d4221dc49d82ef241207d4a8a85c513d6169c16381ff03f217bc56741218216283c05081ad0672285c35082bf0b6e19fc0e2863b00462864785880b1c3a21dc088801526163fcc0938a1081af06b40118a191e16202c70e80a10672285c350887715ba0afc50a85b7063e19fc50981c51cfa17bc5078a1124a2190c7438e588047028419c8a17035a4ae401140a181ae261419c8a17035a0abc15483050141035e2078a15130a18bc19c81ad05b621c450c8f0b101a204c40587e50ea21bcc3db82a9162e07dc55d865f0d1219243238e2d1e3a08b433585ab0b5a035401a80d7041e1d143a38a0f088a10542ad8121099d103e2078a19035a0ce42388a16881f0ce450b8985035a181415782a9182d0ce6322848f142a06b423b8a190672)) (q (ReplayFast.packedGroup 6 0x1a043528097024e4b2c34486ad0d56202c40780171c3a048456e89870322096c5014121927a1a9404b92cb0d5a20340938a5f0f5a4e2434486ab002e287c8708375130e280ca7986e70d4a025c9658127127a1ab440687ad2712287c1ba8a0306e21a243559037002d025e49e819d127a06e40908a1d09ca025a0dcc93d143e037c4e4819d1e1620343f2887d0c5654544f6801905de07d490b8a450b8a2884ab985a708aa48140ff8ce4833b14c400c8a02824324f443e8121012e14c42928a03002e0e54a3941218d4a1344118819c812f1ab4407868115ba53344c3408b8032022c46d81b91461022e0278bc91d56074c2e08097275650cc46d88251175013e02785c10032084cb2088e101160482109cf0b101a084cab785c10032048461d88a684273c2c4068019037211ec10991910b82048461d893c842716747d28e4b1e16202c70e84dd1da2005c2aa831524a106e6785880d0f5a284c50e90f51281022e51188b5128d013e02785c1012d013e2e080ab009e005c29b808b03724734a1981d30692006446d88bb27fe29f401f95d683730d244708307173a058e5e68ebd03a1013e00c804f06920ccc8e68a1303a627c4a198cbf1b36098c45887731191013e27b83491ede013c23d91cd0b3a23841838b9d1d7a2f32027d39d1ede0d240e989f128660c7a00cc389009e058c63c94d9222e13c400b8485092a04547b7830b239a074c19d836b0c121b4c36382cf06924e7410986830c5600644f89433063e074c5718cbf04c622c200cc04f02c631e4a6c84f1022a0c2c8e68389222e125419d836b0da60b3c1098f6f002e06e400c42138692074c8f891bd286e32fa0dcd571232255bc08f90c48033058ca6c80170a9a058c278830b239a536400b851f0d060e2408a833b0c121b1c16b862b03a6013c7b79117092a0dac36982cf273a0d240dc8541266a4ad433c8675090a38d41f1842f086e11d484c80670426006457a433b82c613c418591cd009e0e247b7811529b2445c24a8c79067618e4167437383a646f455e8ca68677005c9ce833b0a9a0d240e983731aba540caf881bf09b6332a1b9c1d31bc632fc23391bd080e1bba19dc34903a627c4a19831f197e46f4a5586ee863f005c47c84151176051c0208c448617058c08a84f129b215042b18f590dca11ecb024163809e058c18580b9022a0b2418f94212352257c0fe95cf26f50c2e0b181150615058e31c854107124cd4868867d09da0e1408a804f1486058a199c349060e2e746cd431f822a0e2421884ed02c60e1432082ce861724c42b1804f15060c1c9c081d319690b3e2a0933509924dea164c0df139d09c660e8cbf02662c8a0cec115021e28fc003404f822a067416481a1009e11ec218419d809e067416b83891a4e0f3c2ea419da3ba013c1c4854104e20f3c25c819d1a4d0b26027847b08620aee8d484f1012f4a94172404f809e190491280670712150404b92bf05760f6c2788408812f013c3209225012615041c49335012e115425c4097821e0afc25695a0809f013c1c48e80809f18e49128067009e025c1c485410c7210bc1f8911709e219e41b082cf20f5025e1c485410c7210bc1f8922500ce4cd404b8eb9008a4c9415d83db07e215041c48639266a01149928389021e47243064097809e0e242a08639085e0fc491280670cf241ec256830a809f0e242a08639085e4cd491283f100ce011476d804f222e434499290b1022a49049bd810f03c647241d28ad6809f18e4912804507121504217861d0c364cd41f882c90cea125c70a886303d2045402280971d8a3f34027430b86c20b3e21583e08593011416442bb871215041db959c839f18dc2d881ce853f078c1fd42978a6e005a12fd16d002d096e16291bf2079079619b94d0832f385c4fe415b82b6005a0acc69f0d85041e2b081590825008e0428fab070616c400b86d50c6e065c8cc940d0312008c1da81e503c617b401781072a3203ec209825b212e4b8a12dc9af170647a2083c61b0bd6041c28c41e59f56005c042818900460e0c9b185f10b6218dc0cb9199281a46fc8cb41898c6e0b3c2614023810a330c8cc86371f560e0c2d881970046062436a8f571e7a022c96281e52bf22a520f2cee9135d07460208caa83130f7ca8992e28047021436a8fab07860f2c01185970b0a022c5d44023a91213d47d5863700461a74363808507620a7c0f240238daa16c431b8197233250340118f8326422c82011d199281a46fc0118cf5233218dc2d891c7055e4b8a011d19903fa3eac1c18637031216c40cb9199171a008c9cd85b10c6e33d4aea40238daa26bc544922d0601005e0e8825b18f2286c0118017144a097c44a88d884bf07443218645145247745b491d6802f074412d8c790046286c30580170a7e1b9418f84f30d3e272c46c839d09ae047c61c425b83a2096c95c84f314521b945138ea913960aec88089ef052e262212dc8d9143628942a78563144e074412d830505ca18246e7425b89b6153c00b81d11396047c37889ef05823b8c61b8c0f09e21af435b8023296e2814ab1837518490966305947e8487190c2db91ca841f096412e41f38112383a0e8ca2b048650341078017139646cc409875115ba0b140e881f503fa08a410681f31451090e5138017041e28ac344800b140a286c08a901b0359) (ReplayFast.packedGroup 6 0x51942518df084df0454109c21304de006424980ab0b820bbc0fa94c90d423c2c40687e500b6239c868426f842617040ea958f00321312131c371267a468c00b42138426098c3198f0b101a067c34092090fc1098e785880d033e17044d095a704c6488445c891923562652131c9932195084e1098231024e14bc48b42438c86545a118c19f24b1084e23d8127033e18cc0f380170156036402d86a109923a042db838d2b6507be7d4933d1331079e29090d2833f07bc0cf80d929d5067e0cf81ef2af6084c27194a503ce3c2c406834d25be151434487ad0d9e044408586ab094a005c242933322e1084eaa888ce83df067c0f7956b2af2138c3668f0b101a1b3c0cf956b27220dc41a695690f5a11f4863801683df079c0f7821305d6042c0cf811115ce3c2c40687ad0d9e1a949658e09241e049a109c19f03ce3c2c40687ad057e1a9495880172596431c09341ef8222079c15f86cd0b823f0c0fa820703c2485c7b5805a83cf170435280ab060e07bc160816f1cce501ca6e804b040e079c91d914b018610a20f7c19b13ad067e2e08019033e0454267419f8d12006436685c109da07540cf86a920ae0454406837117e20bba0eac4ed00320d4c00d8115040e0bba0cfc0190b82007c08a82ef230a563ca52419b8b820b6c347819b017202ac0cf856f02d21aa440687e50ebe075408a899b0b9207bc0d6837525be3c4425089831e9653c415481fb8c8e033a0f7c2db25b20dd4afe41d58d1e0b6c05586a9101a1f940cf819b022a07542e086a50d1e066c16d80b901561aa440687e510161d9c0cf863b283e04540f781f903fe07ec1a482df042618ac2e4837102160b5c6f88d9d23aa1834121823102e107ee33681fa84873c341158f3c846318ec79487b304562e22109c5a703f718ac2e241ef85b60d240f7830719e507be16d81d5a5b257f40dcc63112fd067e34782db0d4a02ac354880b0ece066c0fb8115033e06e496c95fd1eda35720dcd41f0c761a9416d81f5257a19ec15b868f0d52202c3b3834905be082411095571aca34747a78f29262651120cfc2db03ea4af415b8349055e50d416f8209060e42ca0c8c38302e7503488941678032012c608802d0b7e0a7a0adc0ab0591042616d8109146d0536a3a80168263054c12080a328f2188c06585b71e7d03863218894817b12242938402812f369c6d184f918cd01be05e806f00be025c0709191058218ecb16902f03fe0b8415d92f681c303844f680bd0656090404b93a7143a18ec160900b083258c42b1902f11ae3d547ec830524a64fe48a940e1817a025c9d38a1d0262287c0378a0300be1b3443e814d19c61fec3fc87e51c3a038419281f5297227220a6c6430c8a05345104131826202f402f8bc3232104c605e835d012d02f64c380970262287c63c80bd024d04c60378a03012e084c88087fb144209bc95c8a1c817b025c02f9573130e0cc44f688d70c6e411c50e84e1017a05bc18281d4817b01bc501805f2ae6025c31b9047143a11bc2d882af2b06158c9298d891b0a0f0c12c406f812e01bca868a1e80df017c03789ed23220cc44c38545012e4e9c5958a1d03fe07e405e854912e2494a05ec331130e02f44178b2b012e21f4a5594f91442272434e90ba80df07bc02f806f012e4b3450e892d0ac6494ca558a2103a64e4c3048cce80df025c9668a1d0d9e045409388d700de056a090c01902a9017e02f8a0301de287c04b8121239a4ae42a494ab1441048602f8a03003203bc50f862b0d06025c0aa86eb06ca1f9c3a787fb0242261cac181f7045208240dc4121943a06440908a212956528c5239252824324f450e8019024e21f42ab801715c2235a02fc0ef143e048450e80970dca1a0c95c84f314423aa4322805f13921a6409387f3022a29e449e412188de14a40778a1f0c561a0c04b887d206607ec85e8a2102e6560a077c0972a1a04843fd8a03012e04c449e8bf9040248440b38987055e560c077416783ea0804b1189868263025c3168637208e31e450e812702aa11bc342813102ce1d940fa8201130e560ca638dfb0cb9048604b8a030c5a18dc090893d208e31e40938155033d048604b862d279631e409340979446025c46b40bd8fca18ac59580bd03ea16a409041ef930e560c0fb82130e9a2034114820903de3c2c51141ef84261fec0dcd10115a2090c51041918c562cac0fa80e0812f21f435280971e1620340dc8a1f0322049c9659221140607bc00b8213130e04441f78e0102162974a3a42138fca07dc8d08121824228820dcc0970d4a21f40dc89c9060e18dcabe81dd021228820dccadd130e11c49378a208323045404b412182424ae434e87e50c56172450e81b901c2261c1579583022a2874093815506ea4a3c50189ed0c120a1c38a82c113fe494c6c640e18b9221f40708190837318ac2db8683127a14aca029379130e27b4160900b205e51e4468867f033b0d140a541218fca18ac2e2866b0b6e288c785880b1c3a048450e84170dce261c31d89370db2177c4f6851d002e54548a6893c82433c2c40787e50c56172409080ab001606465018375022a049a090c62b0b6e1a0c43e82bf0d4219fc090849308aa006400b8115140655cc99e41218fca16dc35082bf0cfe18ac2e48371024e0d34501853d0c7211ec2178e810866396204bc93d10fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8433f8023226e1154102800912860374865422b8b6e1a8433f91370312071400a42058cfe3104a3c822b260907fe31d85b70d4219fc2428f0b004607fc10281550426083a115d4790482484a109c5b70d4219fc24d9137038a0624985420f9016387440687c70012005c8f884fb07c63fb47f94205a26e16dc35084550cfd07fe01191370b6e1a8433f84851e16202c70e880d0f8e00240e28455033e055400b91f109f60f8c7f6946683f716dc25580af017e08ec77241ef9e1600242a6902b2a3d073e01181c3801228b20c4c11103fe0bba011c63703ba43cc56e82c523ba008c0e7800b08e21a940c4940d0c6e077430381fd055e0c1c87f802f25c603ec7869058804718dc303847126861a9401186a5060e5592011c4f70c6e181ca0c8307004506b635286e68337569c4a9934481b30024aa040b982c200640d640ab89be1ab440687ad2a1501a6085940d00d1002e10282c48013002400580d9015619e424a849301720bbc31d81f903360fea055c0d9015610f20d9c63b04ea06cc13c40ab815618c406c800b0b821a94785880d0fca0afc08a82ef03ea171483585c90b4e0dc486881c320e6074c377860d196d070e06c8115001606b616b82ee815718ac00580b905de07d4785880d0fca17142d380d9001218ec055849509260fec202819b80ee4ad2055c0090c7618ac00580b905de07d4785880d0fca17241b880ab2ace291428e80d909721b6435284ed0dcd043683a93248173045406c40ab8016280c004863b01b2002c34680b90a7643b40cd80ab087e13b4195843922724f54202810d1719066e004863b01b243b4120800b058e48d48ff902f03360cac044843903e6054c202922b009645c466c419b81b2002c1778cc703ea58dc71540b9801218ec06c86a501720b1c9a386e7205e0cdc41c8fc903860504951801681b303640558009083206b400580d9033627120d6c1ad0d121aa41a6880c835b06b406cc00b00123c2c40687e5024e036431d90ed03de06e47b681f505de07cc46741ef81b2049c0f7800b13d107be34480090c763c2c4058e1d101a1f1c00582c7268e0904817833702823d2c37c86430a924ed431183e31ffe005c195831902ba0bbc0ff8e8c83cf12f423940d9824e3c2c40687ad0fca0af4004863b21da049c785880b1c3a204c379800b03ce1b3c365851d0a42005c90480d914161a842db81fb220a07bc11f88a30c863fcc1fc8df083f70afc0fc81ff0bdd07be2a480091e16204c379880d0ede44145fb822f047608fc15189a72806392ca4f86db2611079e00583091e16202c70e880d0f8e002406c83651416559c35085b7057e044433f8485038a17b450180170aaa4ff4756408b9e0a019c13d4039815a08aa005c01900123c2c40687e50c82170435290ed0016183401c804f03ce07bc11d824101160dc41c681fb07da0fcc21084251c9a1b9c109820f20224452109d4a31229083e00c8f0b101a1eb424741fb80121904785880d0fca187c2d3919a8117170430681fb1fca022c29e847b1ec9022e00c81d311de13d47b48ccd0116158c9ca8e0683f700649cb81fa83df19042e0860d00720064b268ad90c46169c0f781fb83f61b9c27a841b07ad07ee23d83db00ce0bda0f7c64106e210947cb85c683cf19042e0860d007200643f28f3f289250fc11981e71ece442c3ea81f527e613d423d83db06e210942e385a71f5d079e3208f3f287e08cc00c85c10c1a00e402792ef289208ec30c861b2556480c27a81e715e900e600c917d19060dfc0ce84f50071013e0fc8b2b27fd002e004800b057e190487686a10b6e19fc0e2819f0032013c0ce8e5883cf19047d782671cad067623d853d07e24dfa027c00b057e1a842db867f001219043529481009e402ca3c819d205d013e00486410d4a520400582bf21da1a842db867f038a067c2b18019002e121478584f50bbe013a0cfc94f0bdd041e11f8c86811b19cc481401d803a19041f985ed020e58fc04683ea8243144c00b40cfa306005a004c121082e033c78588130de620343af87e5001205a40cf86a500324b2c55d84170ade18cc1548ad103ee07eca7840cf8242105c2b780ce824307bc2b7819f0b8257940f3812121a507be0cf85c12bca21348698f0b019e204c40583fd00321bcc70e80d90922263c02f81ef0556090c4518aff0ab211cc3d082a7089a3d2a0f7c243249d079e0cf841713163c2c4c190ab1019033e0f381ef022a3c2c40986f3101a1d7c3f281e702d2067c093834d11a6260c1548ad109c6191c0fb8abb019e53c2096c2af0d4a0c1c6b28d9d0df23d2c2a48643025a560c60384bf098e4bf41de8d9283df1704af241e783de00260cf8009003213b417781f503ce578c785880d0fca1a042e4837120ae11dc00b41e78d02067c785880f101a1f940048019122e578c49c826315750026785880d0fca079c0048917041e2aec81c920880133c2c4068009024e14bc107951512f5083e0cf840083cf005c0cf85c103cd07be20b898a8013084c20b823102aa083c004891f0a6200644cc40098b82084c20b8231041e00240aa86cb1e16203c0cf8681083a005c00c81ee841f0554294851f0a56005c860841d00322462092c639156604941074213833e3c2c4068365042609bc573829f002e148409341e7abca079c093429f82ae) (ReplayFast.packedGroup 6 0x569c86980fd29a249348ef956905560a9c23581a3109a0d0206ec02300d602e4937805a81b3017c56e80392b6102e602f8add007256c402f8add294a017ca06800b00720bbc0fe808d2bbe2b74011819b21a502ae05f901f23c9023604680391e16203434080ab24661f82055c03900be2b7478588130de6008ca1c95690c8a49bc671898a811b017c01c82ef0d122b740fa8f0b1016387440986f3101a1d7c36586cd004626742598f9b2c8649fc4ca405f817200e478580092462202c70e808d031218ecacc86a50dce1b6402f90d3015614d406e40ab801248c4055405f85de07e400489430d120db456785470ce6017a05cc0091e16203434080d9024602e4aa087e08173008c035815b15ce1a94306803905de0afc31d80b9268e09041a1834519da388c33985bd2ac63d54b2683da8247056c57380390246266a0adc0d9001200e4785880d0d02250c3f08629133643b4091c0b901b9036601c80092a8d02ae0048f0b102a1f7c8de8a7523e215ec516408d8012048c5044039803200e404681550155023600c803900464ffc3528add0c1a002431c90ed1cfa389c046895d01572b740358f0b101e008c004868101ba1bac4a1805b03ca4d1a046c53d08f618e41f985ed1cae144c0338585259d00e631c90ed003201ac785880b1c3a203401180090d0200e402d8981011a05543f080ab04b6268a055c023007201ac02d89810d023c2c4068019011a05543f0801701b2002453480ab2c2d036600b801902aa3c2c40687c70046230c1f18a2114e23842046c02300d600e402d80190c72023406c85b1058a002c0fe838b0a0500e634480191e16202c70e8039011a005c9378645024e494435588bc81b30024aa0895d01ba434a046c639055e11ec876806b1e16202c70e82bf00461a94481825b07e6023474086790b7e18341f48e57255a594a01cc02301b2240c1f985370cf200e428940d98d120064785880b1c3a005c32293dd01b2284a096c977270a25f206cc0ab0d5649bc45f406b82b62b74011806b131e03640ad8add004601aca1c82c503ea1a044a287631e1618bc505880d00324f2c06b40d980d6056c56e802300db0aa44c7406b82b6008c98f86a500d6056c56e926f12e9017e00482410582402c196892f066e05748f886f8807315248ef40238012008c01c819701b2266c02f82c105860754036892114ee434a036c05f058204b202fc06d00be562a036c0230012017c06c8039032e1a940b7811526921ab44098751025a3dbc6568169133615bc0fa82af157a0c1c0b58bf5045a01b4114908f211a0354321828d088616840c98133089d04b6011800900be00e40859437069204b20b7c02300be056a06cc16f022a00e40cb802300be266c0048cad24620364788416f8072008c0cb805f1336002435284bb0d5a055465681cf216a547c50a816f058229bc00b91f12055073e00495412195065e004802300be065ca1b80230012017c0cb80390d4a0d241578abd03830c1c6b2419f802e05548f884fd028a586a0cbc0910046017c35289d516ed037e31c859305ea109a048c5b7095602bc05f82451dc900e601c93610c9a090402f8b768073008c004805f0d0250dc0cf80170072024452480df128627644f0862d23e9024601c819f0046002402f94372606065c0048cad080a005c89b863b0b6e187c1f186a9101a1f1c04892272c3a15540374197801250dc31d86a50dce3f240cb419d8b6e4e8410c864d15b1065e0048a4d002e1a940e091f10976065c356848d041d00e60cf805f00461a9400c81cf1c761b9c04a81fb050e44dc31d8e7d2022067401c9265056603ec1a341cf802e002406f89db0d12232a0cfc02300be0024a1b9303033d07060048316833f017c011815b0b6e18ec30f83f9276a44dc6f8405f857e1a8401185b70012079c02f819f02aa524c526419f833e008c0f3899b00be002435081c10b6e19fc2428933039e547c0f78017093609f20e0c0090381017e0118009033e079c4cd85b70d4219fc78588130ea220343408abd00be2b9c0ff821303ea451ca6e86d3045208241198ae70d420a7c24e932f03aa0d0c1a2824714f607348d8405f8012266c785880d0d02547c3f0822b022a017c11880a084570024115949314ed084e7c78009033e008c0f3899b0b6e1a8433f8f0b101a1a040ff914729ba084c119d5410456524c53b87e084570024aa08a491265084e14f849d09da059a0ffcf0b101a1eb400482ef022a0a7c9a49625002d079e00c86390b6e1a8433f8f0b101638740ff819d0426190c0f388a28427545c72c41e783fe15bc0118019033e3d2c0d183fd1e16204c3798009268a037442a89ad0cb619642ac82ab0502079a0ffc0230012067c785880b1c3a16dc0ff889f0c86228c9a293eb137107fe31c819f00460024352856323e20abca408372833f084c00c81ff042644dc31d85b70d4219fc0ce819f093a16dc11e419f820e067a109d1370b6e1a8433f80230012084c11584552691084e01182128463437c5044213a26e16dc350867f001211541099226845744dc31d85b70d4219fc785880b1c3a20343d6802300121154109801704563fcc32182311f86483c9288a56846318ec1158ff30c9616dc350867f042636d411d820503fe44dc0118ea3046214fc8679011031a0b5c71242318b6e)) (q (ReplayFast.packedGroup 6 0x592a01cc1ed0412128c088906d005e27fc01c420983e60824115413180e64502065c13115ce09640a781532016013c190863b2c5e032c1a1804b1c1233b435082450409032e31d8ae72102209c0654259a32a0964163902e84b3219409881cb068a04c429f818d05820cb413392bc826304c40f6840a826340c405084190a9a0b1c09887cd106a403475883370c861b8a098c14109fe0f8c31d81308197032c807425582ae07b4118424383f202543208242848b0254320810b022248dc922802e848749146f840b7818202c405b8458824307a4090423f83a60b6c46f86ef09b6047c5ea93ab199508f608f82db0de2136c51989f3041a107c1748bec8477162c07680cf9bee033a11bc45110b108ce27b849c82cb13dc0b240178a2a005a118c517002d08ae28c80168427146c00b420f87e6005a105c3f7002d05460a8801684130fe400b41ff8abe005a0fdc561002d05760ae801682af055c00b41f38932005a0f7c49b002d07b629c801683d314d400b41e78a66005a0ecc63103b10796249836083b716c412c41d598f2001a0b5c51f247104ae0578282820f148474e40fd8d06259206ed3770345007600e80690a62023200ec0190256007407e81b0803b05ac09580dd0a3a43540ea892d275a39f408383f3005e17b400e851303f61524a55819a83ab1704095816b07e618e406e851d055a0abc23d8e810f7a45d41c68eed015e20ac75181d515ea1834a8b85b70bca56da0ead0b1274238bc0f485b70d4256ca07ec01902d60e2ca3940dd81fa2f7c06e41cf9bd2130460f41c38692024ca1995f10a9607b2049cd7318c213e46bc4005899201e4049802f01f60012084c54d1795002600481088363002451a41ad8012082a006c0090019001e004800683470024470419f80124e020cdc009146d065e0048b6c83230024b204189801228620bbc009293905ce004899e82df0024af0416b801225820b3c0092c15056e00495f4825b0024b24412b8012482a091c00925d5044e004923e81fb00244b940dd8012293a06cc0091135035e0048892818b002444c40b9801213a2055c00913ed02860048a30811b002450640898012274a035c009132101a6004894680b700241b88375146a08042da85b32b19013e19191ee80734c5400b40238926005a005c2c70cfd00260058add001215bc0d6806880133c2c0048a2d101a1eb4005863b0072008c0048a3323be152408888dd00b6025400c80d71502013c2718371134e097a02dc00b007200240118a3300b627cc46e811123be1524a68868910261bcc406811514125724093852d1f36493407e84e3061e0a8c035801717ee07e44d3406b8f8e1eb48b683ff1ffd01a6004800b0072008c78580691016387431d914d002e4f743228a3280d300e400583550385017e31d85bf276a08fc25a946a801701a4005805f00b6008c0048979137901a6011800900d2002e044803900d614fc011805f058a16c431b940d00b61a9400581fd03221b64aea80af017e026c183957d00564754128911f0b2e3af46924089a81a017c01c805b0d4a573c183957c80d700e435294830d4a017c01c8f0b101a016c3738637229a005c08a81550b6201ac8e9812b25b101ae02f805b00461a04aa987e1140e04b412a405f80be008c004898d00d349bc519405f858a016c02f95cf02e600e202fc05b00460b1431b85b10422017c0ed802d0056575405f80ab05ae498a02fc05b058a23d4a06803907f2444a02dc03900be503416281fd00b60b8c6f8405b80be0b1401c940d03fa016c085906680b700e402f8399022a16c431b80231e1620343e3808d016253041f1805b0282055c044801680b7017c31b80230b621a9401c8399281a02340348481287e07340568fab058a07f4160853f00d6471c0c6905905ae37c401e805b0002031c12881770176176426882250361023602f8039073250341628069001614fc31b809b021638f4a3282cb048a02347118e4323cd023602f863700720e64a0682c500d214fc005809b021638f412886d9011a06342cb92c6811b1a9401c805f07325034162800b0136042c71e94650596091400b863704a2008c785880b1c3a07f42d891c7029e387c06283f5205a0dbcaf986431b02458c1838b9524a2280a034c03900be0e64034801701420b0404684df09c622fc011926f1219023601c805f281a01a400b80a10c6e0b142688167011a3c2a034c05f058a01a401c40a18072017c356880d0f5a431c1608115011b284c4058e1d101e48bc1f19545205901ae02f803907320aba02fc06b055e002401186a50c1a01ac02f8abd046d01ae02f84190071017e01c8023058e2acc05c805f0172008c352803900d618345598009011a2af41578247014237c4afb81fe8173008c352860d1566002431d8639157a0abc0ff80a185ae35ba035c023001201ac314863b157a03f402d406b80722acc011806b011a091c05094651be1028600480391e1620343e382c723e21be419b8329028204540cf408d9e1620343e382c700720cb4193814102a6055c19b80171e96190c3118b3707c6044c044cfff014101ae55982c700bf0cac12081f3011240bc91a922b02a633b479f8f4f1f8209241a596348073008c03582db1e16204c379803905de017ca068add001607f404695df01720c2402d80d901ba) (ReplayFast.packedGroup 6 0x51c801850080131b443b28b031c5200240464017808e05dc06e806e801308bc0a64007801201ac01582bf0222001c0468127018a01bc965803d036248840e4882f033604340e28df103e604947434009802e049c003808d0226056c41087e90a5a1a1401590b70336002405b81b0801318dc04282d721dd001e0158007022618e4876948108f657dc2c9800900b6017c6f880291ca60f347574029800e18e4089802b001243b4a4095f708f6164c02d805f264a0a1c01493c120220abc096847b0c72068c11980bd079216747e3838e80bf18e423d85932bee4c9414385b70d42584c326901101fe324414d8233041e02f47d783b1076a04acae881fb0b39002631c948108f6164cafb90ed00123bbc091860d0282025402f910d222a163c0de94da8283066c0d885a90c1a43b409682af028237c43228d8f0b7e50fc1089654828307d48818a7e824718e4a4095f72226591a02dc6a121762caa003c639000d00ae0158017015500ae089830902460d24062812701121a1415c814b02820234015812d055e0702015c12322ee066c02d86430055016e8bb819b0d2a539436f88330de620bc3f289fb0cb606c411081b8805718ec7f9834902460c1cae1802b06be016c6c84141a2ee066c18481130282059c3208b2b048652020a0c695100a205c3b6864302824f4a0a5c309024602248bb819b05721a5409386cf0a4214b40468639041e16dca3386250c8608bc8d74141845e4952092c6432349044e089862f00d5044e31581b10c5a0234041c2012c8d01462518e14806336646af811300622b0c89d8fc718da372418989f10a9e01ba018cb1500a22a840dd81d3262e05a40d281a718da30340798313210606144f8873117361c2c01880c90106020476985290c6a094c234907e8227044c5619201262d044e89d832f1edd032e15782390822233a051c5551441011e0658047058e40bc0898e0f01f6012c0514113808e032c08940a3858e40bc120923523fe18ec8768e09014633b40a5810c82270b1c8178241246a18ec87680fb221201140178e09099233b43508204808f044c80592c50196090431d90ed024a45e490680470992320c836802f01f640ba092c24115e5044e80592c51f2a48aa002c2c1048218ec4b1900d285a02bc84082a1241a48ac31183f100090366adf8ee2817b0a5c107842e80730b0401c409b825e3e6203cc029059a39d40f1942d276d00e6a1693b706590026004862d0a8a0364004816f007a05ca004c1ed0a8a14fc2a1803900f2049c04680a10d0a002405e40798a7e044c0f640398a7e07b4050854d0dae001c0b380c5007206c401ec2011ea100e62a2808d0a86049c29f80a103da14741ba81a309c211bc9414017800e18dc005400989c2068a003c0070112002c16092bd03fa2b9c6f882d703ba0022003c2c700720ca419b80070312005c0d1852100de155434988890dc100e600b8007031214840058141007a00e40ee819b121e01ba01ec15315ce0be4005403982a62b9c00580391c7a354a01cc153002e2b9c088803c800f001c005c11100f2032c0058ae7024a005c04d8207022a13d44778038824b032c00586d703de04b415781151682044c27a88ef1b11026e014802d0b7e00f201cc00b007206c400b8b41022607dc68a407980164b02027c0790455002e0d1806f03fe155401c81b103ee013c31c81ff0582002c0a780cb025a0abc092811502a6026c67793d929ba16dc35082330cfd026e04d804f0c720b04005913b01960abc096814f03fe06c47e58ed508c6161c05881cb039a04445ee8c891ca604cc57441cd8096060a0e5d0090c4e0cdc2db8ef70335049618394071ada40248f98fca813714fc02786390582002c0a781ff0da605ec048c09b0b3d013e00b804f03960734046814102a6148c08882490c3e190c784806e809f032c0d88039058244040cd809108f6164c02792bd230a2dda027c0cb036200e4880819b15ce0a1c23d80df03ee04b412e81251d160dc402781ad2311072e0e581cd8582002a0e5c3e303fe00e40d88141022a06247ff87c90fce023405bc375157501262908e32807b00bc1238b370c4a117442c400b83fe14fc065800b0db200f4024858d1706082201ec00b0a7e1b64065832d13560ca414c84a323da07fc2688597222202b496282d92c060b9ca3b8189218e00f403740498196002c105832d06520a6425191ed0b3a07340e59011009216f46f8404981960cb44d580b700920ca41968299094647b416c8df11ca651dc90183631159082e29f8e43209d002e29f80cb065a26ac19486d30c2e184c005811104164f342cd859f08f24172105c0cb06520cb414c91ed0a7e082c122859525390916232911a84170ca425191ed05b24af41ad8df08093013401f83d8801747b4194832d0532032c0ff84a31706082c808845f069e162c2c381cd001619d458e95630091002e30a800b05d6501a105c53f041344440588fca83ff14fc0f7c1570412128c16091ed1be1026e9ac8fca807b35243d54039819601aa00bc15715ce07b436c803903fe128c10480170cfa07bc194832d005e0a64ad2401783da082c10484a30196005c11585850b1a083c0c6949f007a026c8a4802f258a03e49118ac30345082e33c867b1dfe08aa0ffc1ff0416095201cc1ed0072082c12a822b08c6))) (q (q (ReplayFast.packedGroup 6 0x1c30492e915d60ef479f83e68053001c7b7860927ca016c05380092866357426d93d1066e012c02f80290c863cfc8ac84f1112a4b62014c02922b2031c1de85d922864d2a014c009212e3e7c7948f4f055e00c413594c30ad6092c1e483bd079e17640148b650aea36ba02fc0070c120f541e08e53287e30b202ec05b2be250dc0049433066e017402f81151aba055496c84d720d2121c3d587c50f6e3a246b089c10a9e0c341898a671b9e05145e78cfb02fe06040a88ed51fa257fc314843480bf016ca818009286601ec00481d3196d017602d95f1001250cc9d0805d2a0601a402f407b837e3572034d0971e0a33e202fd3a1279e4b8c7518ebd032a417c2a78dce80bb016c9d0800100ee57c4a1b8009022204546ae9323230a055496c84d7218607d484b95c1090e1ed4971872900c2394c09e80e905ea0b740ec89c480b7001c19b8009232a402473382c115ce03ec9d081e3009600bc02d8ee309e201740ab817f03022d0402f82d51d26060c12586d90d621ae47e2907725c60f445e3405f800e2b9c83381da80b7001c733804b066e40240f1919501f62b9c02d90670c16405c93086c880b70cdca0390088013001c02d8009066e393c305805f232a402457380fb03c6012caef802f0306411cada405f800e393c03492b90c1600249e8943700be4404a1a405f800e01a400492b927a2016c8ce8001041a215c727860b286e16a4af886e51c4e058496c8487049e57fa004c00700d2016c372805f06922ad496282c109e6393c362860b0cea01ac8718075078a4184004853f03ce062ca1d95b5046e37ba004c00700961b9436c800903060cb403cc15725ed01d600384f3058201a437285070b4901ae160858080bf001c02d806900be1b942b784f32572393c3058f291e9e42e413682af025e058482386d902c63664ada81e7036a0eb47e58d911b26065c6cd406982ea001a02fc0071aca016c02f8f3d25721204a1f94fd1b2d017e00381712572029a02dc0070dca13cca30404982f6074a01ec0e31e7a44d2005c0070daa150429d854303d200f436086750cee1a1c34e869f1682074c005805b03aa54cc04e92ab0092017c2aa8cce80bf28843228cd080930124037405b807a016c25b83e080b7001c36a803d0d8219d42a1800b0a76074c0f4869f0d3a1a1c33b85411fd20abc63c94871ca650fc037926b00931bbc3228048809f153447d40498a3a46f4377807d0d0616a43198555009215542468b41009e136c0b68f06809f12345038941139a01fc08f8807169e3b8c4f84049aaf23d0a022c2af19e211b468c403d800e1b5401e86c50cea002c00386d5007a1b1434f81e90a76150c0e98c7906d615041578f6f28c2043c08b94dd1d26461403c8165069201140248ac3019501265a083c11e7a070c0588858807b001c01e8fad0d6a12bc01f804785a62f8a022c99b2b062af434180452ad20bcca1c404581ee0aa44c5898308de05aa01ec007096e150c29d81d30daa0dac2a084af05ae002c157804507b24a24a998fcd27920a2401e4045800e1ad436a836b008a040c7e680c125250116003854103d254442a184af0016027c15786b505ae14ec0e986d506d652e4169810f022e2d049498e65018247cc0f893b7065222146ae8239012500f6157802183a603c2005c4b709721b5c830876b2272002c9038021160e00ae16b827a8043001c90381e90daa1b5c36286c90cee1a7434f83d3063a043c0e98f6f1586000445281d3251254cc9db834f20b2357437b400b800e12e40f486d50dae41843b591390016008436280072b3231e434e869f0cee2d040fa824b1ede07e4087937b04a20f64af98fe91e7a3d54786861b258a4edc82c81d316ca46f437792e725fa3bdca5585712865008616b800b89721b5c005808b07c1002e00384b90ed644e436a836b001602647f480b107b20eb41b48021000d002e00384b90daa0dac36b876b2272002c51e8c8d051e462c7a783d9075a0da4010d46105a61ad433f400b800e00849ea86d70daa0dac1c8803f009601146468279051e3f047a783ad07b1001e00381d50015003603a804e801700ac005800c805700ac023800d800e0034055402b805606c40358069177e0232015c019000d00a67e69152803b008c0904017817e3a7a004d3f70121001e093800700d21a14003801d0226005c0c880ab0dd61b443d787f30eea0024015803d03ea0884014819b0c8a1a442ee96210b4e19ac0d89509095100f600381910156044c00e800900560a8c34287e1105e1b4439c803d033619148ed80fd217a15240d884670b624b6c100948b010646dc03d94ed02f216740cf403d80560a9c155863b000e007434281130fc220bc36887750dd61ebc3f385b7005208040d891fb1cc606e4333866d06ae16b41b88377011a00f431283e3041e051c024403d81ae08bc133831b05ee050c2a980a0805718ec003801d0d0a044c3f087fb0da21dd437587af0e9e035c837819b005207d410081b123f6398c82882290cb608b433681df06ae0ddc221828d035a0354a6b40298b6e001c00e81b3045e4f4c04482bf0d423f0c33f89fb0346483ca9d95b7090a06c42708045054a028417b808c80131a14055806b025a42dc0cd85b7001207d40fb95350361002634288050f8a1b443b28b031c520024046822f0912) (ReplayFast.packedGroup 6 0x8c25c838106d60cf49cb801c802f13c40034013800e13c40054011973206ac7e540058012001c01484f11ede00440098017000a01bc517854f047d0016037904b22ee1d4ca1980051315005e0148f6f0022004c00c801711a6237c5df9177116e00146ae4017805201bc08f8007005213c47b780110026000400b8ae7083e580c16b885c802f001c7b7800100de002c1a4802f0046005c00682d3022e043c2a48e7729561ad49e88c1e805f18ac34185551be652ac4fa4013800e00040378c7909e2223446e8a33047a45dc5168337286e3be4b014011800e01bc63c801909e23ad495c86090da6074c00888dd145a46f407a401183a601bc0088a0711a6004c26d8ccc8023074c000801111b62efc4c5831105ae022a008c06f0a9e18c40e98693177e00442378e7f0c8600bc0df807d26c2233a017cccf21523322014c00700de31e400c84f1139e2714463802913a24ae430481d3139a136c81d402980de412ca5582f3139a152400bc00700161b94439823b0b3d0056003863f0dca0804279839a8013001c18280008007001ca6a8b130d7e2cc40998c348003000c7e180008007001c000811b000e00a43048d9d000e000430481590da6005c0f080851d26566402586d5042e003c00182bf0d3e002401881192302523401790bb002a0ea42dc83db08ae3e449448131040a4ca2018c007000218240ac86d3002e07840428e932b32012c15f80ff0219005e0038001057e1a7c8e24003800e000408a82bb18f20682000c0010006399c1a44003800e005c8d38001258a0d3c1a480cd1e7a0b04a1692e30096182c94c40018062000c000802911be01547b78c0680ab001c0018001144200a426d811f1b3213c483189dc8063000c0008009145d000e0038029010500062eb80170052017402a80010c9e47cc2318461170d000602a805d002e175c10f80010052002402c939700620c0422f856b25a2367c6cc8d951eea063c655828d089236440018d9d07822c3a018c0070bae017402a8059272e005c01480311d0a45ec6328d951b3613e410982310cea57b2018c05d00aa01642eb802900b600c46cc8c07097e366a018c017043e00041469397001247cc1a783ad1eea063c0d781a906ce084c04b80311b92373c6dd8cb5078211240018a3a80b7304c6e884bf1b99016600b85d7043e0004014800926b645ec180805a80ab001c02e80170bae087c000800909a213c40aa805f1ede01a403d8dd307aa0f241e780bb00b215245a08fd50876116c02a8c131b6e36ac6e38dbf073e00d43f783ff22fe1e4c37f87810bc60de41bd8ea51085015602a828d0bb230246d78da11b5a035401a917f0f261e5437f842d023a019202cc0170bae087c0008ba30bb2089402c80cd1acd01ee0348009196601ea034c00100524d6c044807a80bf017400b85d70052017c32780c108c61184097935f1b35017e00b85d700fd017600b85d700ba017c034807fa3e6193a034c5d70052193c955843b08ba11846cb8d951b2636741ac83c90742364440c878480bf005c01480090c9e01a495591f308c6023202ecf6f002e175c10f80010052002402e8bc9081e01fc0478d9f18262d1c6598dc71ba636dc1ea80bb1fd6017a047c00100aa00a4004828d0bb202246e9935b18120f541e483cf1faa02ec6d08daf08b6017c06885e31b5a064c7fe40898052002465983bd1b3901fe00b85d7043e00040148009060201a49ad845f1b3a4b441dc8a5280bb005c2eb821f0052002402e807b00d201fc0448dc91b9e15dc1dc8dc2811315cc2ba8dcb0772370203fc0170bae087c000802900fe0f041dc8089011b366ca778d988113005c962834f056606a46b4822515b501fe00b80291b3a32dc0d4834e80f7175c9cb802907620ef41db83bf00f6367465b8fa325c501ee0dd80091b9e36a46de8b192b963714027844680bb005c2eb821f000200a40048dd322a201a49ad805d07aa0f3c05d805f0aea36bc2ec8dc680bf00a49ad805f195e3e8c8a1405f8bb232e47d180c680bb00046168573069e06a465785d91971016e0008c2d22a212fc4a44017800e017c05f81eb00020a4c02e80af001247441a48e670582416406c815d1e7a012c0ab811909e2005c561805b00f64b8c304807e80bf001c014805f010718246ce405f8052002400b8d9b017e474402f807f00f6029a03fc441121901ee10688c680d328848bb89de80bb02fc004806900ba474402f804f8aaa013a02ec007015e017403481eb00020d247338f3d052608349718609014501a605f80c3001245ac02d405f8052074404d405d817e030c004916b0562016e0148d9b03d60a4c05780291b364bb41a48f3d1ccd00c6051820d056100a60038337001200a434f82bf05f60bf4018805b254a0854304821709e2056489d86d30daa52e4ad491731f9a50746f8818d018210cc751882a80b7001c01482bf066e1a7c17e800705ca00c600382bf0d3e02143058c7902b21b4c87883a72b5100a6003802900b60024a1980310726182c157943500ba4f949e782a91eae3cf45e480e91ad10176003869d15da1b4c15a4031800e016c01483370726182c63c82af07ca4b8c9f2869d15da09a42d785d10da60784047953a8053016caf8800700b6017430493d1001250cc6ae84db014e4f94014803107aa00fc7398cf68063)) (q (ReplayFast.packedGroup 6 0x22405cc11503a502de093805d0126022405b91d11d1e002405c82a91b16134c03740b9a3a23a3c02c878703a622dc27080b9286a37a205cc41f046a039496140b780ba024c04481550012284c8e88e8f03a6507402c88db131602dcaa98049232902de02e8093011218bc15486850da61bac3f387af016e28b40fb81b9153e35ec503846701be50ca05bd0f3156203ba010c2890041023600083d900960f6a042c2a912e901aeac1854f24ed00b610e821f005a51ba02dc0890b3d01669628fda80ab0234000403388be00a600583ad1eea125425c40138006005c00580290026000400482d705a604540198ebd104a0154962806b00b20014a81805b026a229a019c00115f62bc4042822100fe02340278b090db23d3c7d08e4725264efc56f8b33164e17643774029805200cc00080671e0a209416b8009083e3afc9d0805904e650d4a1b81f716dd01160fb80448067004c0008003166201fc02780090065001e8e58006815f0cf400340ad8202001a055c303000d029e966800680c7018c00340a3a9ce001a050c2d1000d027e9ba8006813b4ae4003409ba1ee001a04bceb5000d0256279800681271b04003408d8d76001a044c6e5000d01fe35a800680f71acc003405f8d3e001a02ec69d000d013e304800680971afc00340378d7a001a018c4ef000d00a60038c790005004e000801300520b5c0444029802600c46c3800700260184004829127423c4c760869d005a16ec75b815f00520f842788002805312c4adb9561204e0aba009c0310052004a019c3a303ca4dc2009c00700020b5c00486090d6a1afc0098d831a46107c9cc829d17fa01ec09b8d5c8027001c00082d70012182435d8f29055e4204148812f00f601745f581371aba2bcc13286d90026000a014c0070c12000435f80310446002416b8ceb1a1a3ca48408f3f025e01ec6898be1026e0b740144031844a000416b80070006034c1138d1119ae18248588cdf04fe00cc0168381006100ce003860900021aec35a84f11a1a002c01b93d509724dc475b803307660b6c17682ff01f62f846848c4b026e0bc201bc0070002467c278800b00c2008c25881e511520cf41d683a31a1e02c406082ed03ae2b5402740339d6e0e5a018c00700c200041138d1119ae1afc35a86090436467c1ec80c32525000e003800300020024025803700be00c40198d5d012500ce00082d305ae15bc04c919500ba2bd40248b3b1e9e27fa018c05f006e00c4019813300b615bc0aa8009006e01fc04687ad0fb615e4040c54f2be101fe832806e8067001c01b800105ae012c2b781550afe1f6c3ee87ad0e4e04ec09f807f011a378455190651a0232ec35e803303a63f840b48187030a31c436c8ba1033203cc31480c920fe095c04087090e0a1c8439581290292042414a408d80124b6486195f080ff000416b8099232a01248b38c8a80bf001c0258ebd006e01fc02f806700022094057803f1e0a0b5c0048127020e01e403593a1043e09cc3048083849a50d2035c0011e0a0b5c035407980f2465203fc0011e0a0b5c004809b1aba0264035c05d2b8900de01b800700020b5c0318d10806f001c035803701320004031808480d7000416b804b0012025c02cc00700020b5c680800900fd00de00480368097000416b800700120d2404c92c5066e0004412805900c62bd459d81b72101000e00380010012012c046808f012a026c1a492c505823b8c03588250106000c35f82770061000e0018e028137025402e8de4812b001c0048001012a0266004841e812f01ec58f40958692024e6f086bf1bc9023e16b8000811b000416b8007066e002404693a1201250cc27992b91a1a087c148821d015e360c00f82271ca600c2046c05d01133444042cd4f044608845988f051b0d000e00482c11dc601ac412800280bb001c00086bf1a1a3534111822100623c146c1404b800e0024000805d05ae012c04183371aba236c20f919500ea37dc75e80eb00c62bd2041c00700020b5c0048083010a2c7c680807f9e0a20946ba80af0442379403f8d40810b001c041805900120d24962841f00ea209457d88c9041a02145984083800e016400082d7001201ec1a492c5083e01d4464808319ae083468880858c122432041c22704463e54691407b80f6001a02cc00700020b5c0048ebd00b22c7c03dcd01044e088c6ba8d411bca1824148405980120d24962806a8097000416b8009026e04d402a807b00960d24962805880ab001c02a8c8b15be02bc0738ca30442332464a807f8c12087a03dc00105ae002475e8af100f6107c0358afb01d6455a03dc00912ae4b62034c26115e5019600482dd118d0176032800700ba002400082d71d7a3dc402d8c1917c22b1ca19822704464ae45fe829117d5019602e84d10012000416b805b00ca01a407c812f1f623ca42ce9433163e34041138d7480d300245e98c19158e04e46ae4065800e4e7c782882518322f845fe80af2866088495c821f17d5016e00082d305ae0024573841f1dc62fac5f0805b0442088c05780ad01622ff4a228ac680bf010465d405d80120d2496282c1083e3b8c5f5805b80020b5c4128be104462b1a02cc2c1001204dc09a858100ab209456f404b826e04d458f8ebd197500c6003800116621afc596402f80ca1f0c05c40298c8a233200ec00703d2) (q (ReplayFast.packedGroup 6 0x2fc7948f5d25e1001e00480688007001c0018009013218ec120807115e63d5401e40038006002c26b806e8007000c00380a7002a025404e8009069237a400282848007001409380030012001c00884d9286e005c9e8806f112a190c0294017a09601ba008c005024e418c037400380120d24a1989cd22ee28bc0018cc1008200340528f29025d001e00482af000e02540088d8b1ede300c09a813719523af45864011800a001c04e809500120a2cac1806d09ae1914705938d011e345a003c005055e00240088155024e005c93b806f00d6121c44a80070caa0df200bc009002e00644e740178012005c4ba80199ede4a6c037401783ee112a008c00500de049c26b8487055e0024349801112ea047c00c90c30f561ed43b387b70e523a54265813d12f6153c0308099131602549614011800a01bc09380090c5e006c15480170022430c4eb87b101321bcc83789d100ba02742d785fb01c2273200dc0050c5e01bc349812709ae121c08f80190022430c19a87ab0f6a38743db87290996133409d813d0a9e15642ad805701a2071c39d8423067e192436f4019800a14740aa8089012a0e7461c4017800a0554055800502aa24a4044853f207d004624384d72041003604788b28017049c002c0170016004400d800d0126023c25c8381000a026c04c885d26f5004600d800d0cea005c049400d803212c401b800b003a003408a80050092023c008801b2c0e0f341c083b300120264025937b03e22bcc010401d8032012408a84b107020014573937b021e07c401c4019806e002c002808f01322b9c42e94288023006c04b80370016012400884b90cfa125475e8019011a22a43c383ac803300dc0058011097200140768df70032007c0128050803300dc005801101da37dc25c867d000a00647958328803300145738b1c800b0024002856f017200142b7801b03aa025c00b8019001600745a0802309720dc40378027286e4f44aff86310c8a487441787e50c01009e002856f003a2d047b78bc90a92006c04b8349004e233c46388df05720ce2013c0170016008c25c80431175007600b800b000a0d2401380291bc6007406d854d004500a601380810009009e00283491ede009c6ae8349000a005c7b780272be2136c0148cca804f005c6f18027008a09c2014cc37022a05b2013c0170ade127c6f18de7197e011459180d1003a0f146eb8f6f006a00a4017401d890637a2002c0052866007401580310036009c04986751ede43441e383111ab9009e00295f10036025ca19853b003a00ac018805b004e036c1e98023020a024405f8f29005900760029433006214ecaf8801b00063dc400884b90cea19f40499537022a023c4548fa51f420ee41dd400580de0d24002801d1ede00a600c801700520ee485484a68053005c005801b012619d425c83af039e377a00ec3490a7600c400e805b004e00a41e280311bbe3dbc0e74029806214ec1a4801d00b6009c00d90611ede19d40118093012202fc7e0802907a600b610f808f010d00a600d8096804f00c400d83af015e1254830401d8062000c2c58f71094e114c0144005800a007401880030a76006c2cd8033022a0044b0280e5011900760028349002e3dc4008800b000612e40118787168200a4253400580560d2400b8f6f003a2f2408a8825000a22ec458401d8036025c00b8f6f13e20d24253801d005a04542aa8027274a3512015c01b0a7600c42d2401b80aa00ac00d803b07ba0f5c022c1171ef900ee369810f072202dc02384b1049219fa00dc0550056006c0148453290e0024060812f016200cc04487871ca600ea01ec08f15e9006e0ea800900aa02243698003075601140128077003601cc05480b3016a0454acc90b9040e43a402f803c808b0eac1d480030032075400480550112011c015804f28360164161867f004621642588115220e023c02293a100be2d046678bf30099017e157824d00f901165a082af0006038c8de804500f9016636a802b06a1013e1d480190da604549bd801f03f258e201dc3110076236a003c04f0132191432189d10b6e001a027c05913ae0abc1a486450c86021402f93d1286e0174027809d0d0650cc10196131389017e6bd804f13a10166322864313a2014e31d93b500ba013c9f7819d289a3fca026c54d254100461c0800300220eb41d78fbf01461e1a008cebd00210006031800080970ba4000404980fe0002023c07b000100de0258000805700dc000401180320e040ea84b1009a0044015912101da3ee4067402b800201fc005800d008e0002008c019070207540058011224200ac000807b00be03b4001811505ae3e9436c8fd3169900ae04f928a80230f1408a81d30022028a001c04f0002000c01585951ec600dca5b928a800702b401584d1037602740e980bb009214742a1854503da05f40048059232a014caa992df08de000a029c053024e020c2448a07179e28b2041c99b0a9a4392024c009017602748e881d300924e8404c8219234e007c72a818500b24744747808311650126000802b00ba16dc2ff9499006e02740e986d90bf618448e880bb002e3a3c1d483bf0092042c118823301422bd205dc0010056027401b81d3030e414a05bc2d3000102b60158001001202b2015c001016e017404980890da6074c7cf8185005502de05b805d0126) (ReplayFast.packedGroup 3 0x600140004003800600240038e851fb246546ae800a800f000c004800701324e846ae834900220034033800f04e6004a006c009000e000c04c8d5d06920034008c005001202640018d5d05220274093806f20c6236a003c003001200447a78f2915820abc00a8d5d2012001c9eb8ded051e3b7c0458fc100ea236c5e48b3a802b00440048ac1011e3c14add4013847235ea008c011001200f441292c5011e2afa008c005000600f441280e90026023c75e80e300124b14058803f1e1a357403c807522d6236c2ba8d5500ca30f2005c12f273e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31509 : (runProg 6 (evenMask 217) (s31509,get4 s31509 0) p31509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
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
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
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
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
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
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u10 := (R u74 Z440 74)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z908 90),(R (R Z5598 u32 32) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1928,Z7245,Z1928,Z1928⟩,⟨Z2664,Z7843,Z2664,Z2664⟩⟩,⟨⟨Z268,(R (R Z4439 u32 32) u96 96),Z268,Z268⟩,⟨(R u7 Z1137 7),Z5818,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2074 100),(R Z7390 u52 52),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z4874 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z6818,Z1392,Z1392⟩,⟨(R Z2320 u61 61),Z7534,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3355⟩,⟨⟨(R u74 Z685 74),Z5230,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u100 Z1740 100),Z6976,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2482,Z7717,Z2482,Z2482⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1955,Z7266,Z1955,Z1955⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u7 Z306 7),Z4652,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z6553 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2147,Z7437,Z2147,Z2147⟩,(R u121 Z3059 121)⟩,⟨⟨Z506,Z4931,Z506,Z506⟩,⟨Z1485,Z6852,Z1485,Z1485⟩,⟨(R u62 Z2354 62),Z7581,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3425⟩,⟨⟨(R u7 Z723 7),(R Z5268 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u36 36),Z7004,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2504,(R Z7741 u28 28),Z2504,Z2504⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4015 u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1058 117),Z5715,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1986 7),Z7294,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z331 71),(R Z4778 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6753,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2198,(R Z7459 u52 52),Z2198,Z2198⟩,(R Z3118 u122 122)⟩,⟨⟨Z599,(R (R Z4984 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1574 u32 32),Z6906,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2391 126),Z7600,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3472⟩,⟨⟨Z773,(R (R Z5418 u32 32) u96 96),Z773,Z773⟩,⟨(R u100 Z1854 100),Z7175,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2560,(R Z7759 u28 28),Z2560,Z2560⟩,Z3729⟩⟩,⟨⟨⟨Z141,Z4342,Z141,Z141⟩,⟨Z1103,Z5766,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z7344,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z6789,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2255,Z7508,Z2255,Z2255⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z647,Z5019,Z647,Z647⟩,⟨(R u65 Z1694 65),Z6931,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,(R (R Z7650 u28 28) u52 52),Z2431,Z2431⟩,Z3530⟩,⟨⟨(R u65 Z840 65),(R Z5475 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1870 100),Z7210,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2640,Z7787,Z2640,Z2640⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5602 u32 32) u96 96),Z917,Z917⟩,⟨Z1937,(R Z7250 u28 28),Z1937,Z1937⟩,⟨(R u100 Z2700 100),Z7850,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z287,(R (R Z4446 u32 32) u96 96),Z287,Z287⟩,⟨(R u7 Z1145 7),Z5841,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z7400,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z431 65),(R Z4881 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6834,Z1447,Z1447⟩,⟨Z2330,Z7547,Z2330,Z2330⟩,Z3375⟩,⟨⟨Z693,(R (R Z5239 u32 32) u96 96),Z693,Z693⟩,⟨(R u100 Z1749 100),Z6983,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2488,Z7727,Z2488,Z2488⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5627 u32 32) u96 96),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1963,Z7274,Z1963,Z1963⟩,Z2772⟩,⟨⟨(R u71 Z318 71),(R Z4740 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6653,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2161 u10 10),(R Z7442 u52 52),(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z519,Z4956,Z519,Z519⟩,⟨(R (R Z1496 u94 94) u125 125),Z6866,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2362 62),Z7587,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3439⟩,⟨⟨(R u71 Z739 71),(R Z5277 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1794 100),Z7017,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2509 57),(R (R Z7746 u28 28) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4071 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z5726,Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R Z7305 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨(R u7 Z335 7),(R Z4806 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z6760,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z7481 u52 52),Z2210,Z2210⟩,(R Z3123 u122 122)⟩,⟨⟨Z620,Z5002,Z620,Z620⟩,⟨(R (R Z1601 u96 96) u127 127),Z6911,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2401,Z7615,Z2401,Z2401⟩,Z3503⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5434 u32 32) u96 96) u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1858 100),Z7189,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2586 u52 52),(R Z7763 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨Z194,(R (R Z4372 u32 32) u96 96),Z194,Z194⟩,⟨Z1109,Z5774,Z1109,Z1109⟩,⟨Z2032,(R Z7356 u28 28),Z2032,Z2032⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z367 71),(R Z4853 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,Z6795,Z1373,Z1373⟩,⟨(R Z2266 u36 36),Z7515,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3319⟩,⟨⟨Z652,Z5030,Z652,Z652⟩,⟨(R u65 Z1701 65),Z6942,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2451 u127 127),(R Z7692 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3575⟩,⟨⟨(R u65 Z849 65),(R (R Z5510 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),Z7218,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2646,(R Z7792 u52 52),Z2646,Z2646⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,(R (R Z5609 u32 32) u96 96),Z954,Z954⟩,⟨Z1945,(R (R Z7255 u28 28) u52 52),Z1945,Z1945⟩,(R u117 Z2748 117)⟩,⟨⟨Z291,(R (R Z4451 u32 32) u96 96),Z291,Z291⟩,⟨(R u71 Z1161 71),Z6213,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z7412,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4889 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1459,(R Z6841 u28 28),Z1459,Z1459⟩,⟨Z2339,(R Z7559 u52 52),Z2339,Z2339⟩,Z3384⟩,⟨⟨(R u7 Z707 7),(R (R Z5245 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1753 100),(R Z6990 u52 52),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2495,(R Z7733 u28 28),Z2495,Z2495⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z5636 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1972,Z7283,Z1972,Z1972⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z322 71),(R Z4744 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6717,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u74 Z2171 74),(R Z7448 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3103⟩,⟨⟨(R Z545 u107 107),Z4968,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1509 62),(R Z6876 u52 52),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2368 62),(R Z7591 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3446⟩,⟨⟨(R u71 Z746 71),Z5285,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1846 100),Z7024,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7750 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4203 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5741,Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z7333 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u56 Z2881 56)⟩,⟨⟨(R u7 Z339 7),(R Z4819 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1316 90),(R Z6769 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2242,(R Z7488 u52 52),Z2242,Z2242⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z629,Z5006,Z629,Z629⟩,⟨Z1659,Z6919,Z1659,Z1659⟩,⟨Z2408,Z7627,Z2408,Z2408⟩,Z3512⟩,⟨⟨(R Z806 u76 76),(R (R Z5438 u32 32) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1862 100),Z7195,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2610 u122 122),(R Z7767 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4429 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R Z5791 u107 107),Z1121,Z1121⟩,⟨(R u56 Z2050 56),Z7365,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z387,(R Z4861 u76 76),Z387,Z387⟩,⟨Z1378,Z6801,Z1378,Z1378⟩,⟨(R u100 Z2282 100),(R Z7520 u52 52),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3333⟩,⟨⟨Z667,Z5037,Z667,Z667⟩,⟨Z1712,Z6955,Z1712,Z1712⟩,⟨Z2459,(R Z7696 u28 28),Z2459,Z2459⟩,Z3594⟩,⟨⟨(R u65 Z856 65),(R (R Z5514 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1903 117),Z7226,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2656,Z7822,Z2656,Z2656⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z5615 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,Z7260,Z1951,Z1951⟩,(R u117 Z2758 117)⟩,⟨⟨Z295,(R (R Z4464 u32 32) u96 96),Z295,Z295⟩,⟨(R u71 Z1169 71),Z6337,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R Z7421 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4926,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1471 u61 61),(R (R Z6846 u28 28) u52 52),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2346 u125 125),(R Z7564 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3390⟩,⟨⟨(R u7 Z716 7),Z5261,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z6996 u28 28),Z1757,Z1757⟩,⟨Z2500,(R Z7737 u28 28),Z2500,Z2500⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3990 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,Z5709,Z1051,Z1051⟩,⟨Z1976,(R Z7288 u52 52),Z1976,Z1976⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z327 71),(R Z4773 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z6727,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u122 122),(R Z7452 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3114⟩,⟨⟨Z564,(R (R Z4980 u32 32) u96 96),Z564,Z564⟩,⟨Z1564,Z6880,Z1564,Z1564⟩,⟨(R u126 Z2384 126),(R (R Z7595 u28 28) u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3458⟩,⟨⟨Z754,Z5292,Z754,Z754⟩,⟨(R u100 Z1850 100),(R Z7029 u52 52),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2547 121),(R Z7754 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4318 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1098,(R Z5756 u107 107),Z1098,Z1098⟩,⟨(R u71 Z2016 71),Z7340,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6782,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2248,Z7497,Z2248,Z2248⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z638,Z5013,Z638,Z638⟩,⟨(R u1 Z1672 1),Z6926,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2418 63),Z7634,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3521⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5458,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1866 100),Z7202,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2632,(R Z7774 u52 52),Z2632,Z2632⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5800 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2061 100),(R Z7381 u52 52),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4868 u76 76) u107 107),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1388,Z6811,Z1388,Z1388⟩,⟨Z2310,(R (R Z7529 u28 28) u52 52),Z2310,Z2310⟩,Z3341⟩,⟨⟨(R Z678 u10 10),Z5216,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R Z1734 u36 36),Z6965,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2475 u64 64),Z7702,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3613⟩,⟨⟨(R u90 Z895 90),Z5535,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u117 Z1914 117),Z7240,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2660,(R Z7828 u52 52),Z2660,Z2660⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R (R Z5599 u32 32) u96 96) u107 107),Z909,Z909⟩,⟨Z1930,(R Z7246 u52 52),Z1930,Z1930⟩,⟨Z2665,(R Z7844 u52 52),Z2665,Z2665⟩⟩,⟨⟨Z269,(R (R Z4440 u32 32) u96 96),Z269,Z269⟩,⟨(R u7 Z1139 7),Z5821,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u120 120),(R Z7393 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z427 65),(R Z4876 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z6829 u28 28),Z1393,Z1393⟩,⟨(R Z2321 u61 61),Z7535,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3359⟩,⟨⟨Z687,(R (R Z5236 u32 32) u96 96),Z687,Z687⟩,⟨(R u100 Z1741 100),Z6978,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2485,Z7723,Z2485,Z2485⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1956,Z7267,Z1956,Z1956⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u7 Z308 7),Z4654,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,Z6581,Z1182,Z1182⟩,⟨Z2157,Z7439,Z2157,Z2157⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z514,Z4932,Z514,Z514⟩,⟨Z1487,Z6853,Z1487,Z1487⟩,⟨(R u62 Z2356 62),Z7583,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3427⟩,⟨⟨(R u7 Z725 7),Z5269,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1788 u36 36),Z7005,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2505,(R Z7742 u28 28),Z2505,Z2505⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4022 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1062 117),(R Z5718 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),Z7295,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2825⟩,⟨⟨(R u71 Z332 71),(R Z4779 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6754 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2200,(R Z7466 u52 52),Z2200,Z2200⟩,(R Z3119 u122 122)⟩,⟨⟨Z602,(R (R Z4985 u32 32) u96 96),Z602,Z602⟩,⟨Z1590,(R Z6907 u28 28),Z1590,Z1590⟩,⟨(R u126 Z2393 126),Z7601,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3475⟩,⟨⟨(R Z779 u32 32),Z5424,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1855 100),Z7179,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2581 u52 52),(R Z7760 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3732⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4369 u32 32) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1105,Z5768,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z7350,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z364 71),(R Z4849 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,Z6790,Z1369,Z1369⟩,⟨Z2258,(R Z7510 u52 52),Z2258,Z2258⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z649,(R Z5021 u107 107),Z649,Z649⟩,⟨(R u65 Z1695 65),Z6935,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7656,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3531⟩,⟨⟨(R u65 Z843 65),Z5482,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z7211,Z1871,Z1871⟩,⟨Z2643,Z7788,Z2643,Z2643⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z919 20),(R (R Z5603 u32 32) u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1939,(R Z7252 u28 28),Z1939,Z1939⟩,⟨(R u100 Z2706 100),(R Z7851 u52 52),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z288,(R (R Z4447 u32 32) u96 96),Z288,Z288⟩,⟨(R u7 Z1146 7),Z6017,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z7406,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4883 u76 76),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1448,Z6835,Z1448,Z1448⟩,⟨Z2332,Z7551,Z2332,Z2332⟩,Z3376⟩,⟨⟨(R u74 Z696 74),(R (R Z5240 u32 32) u96 96),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u100 Z1750 100),Z6986,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2489,(R Z7728 u52 52),Z2489,Z2489⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z5630 u32 32) u96 96),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1965,Z7275,Z1965,Z1965⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R u71 Z319 71),(R Z4741 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z6661,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2162 u10 10),(R Z7444 u28 28),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4959,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6868,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),(R Z7588 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3441⟩,⟨⟨(R u71 Z740 71),(R Z5278 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1797 100),Z7019,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2515 57),(R Z7747 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4200,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1076,Z5730,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z7315,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z336 7),(R Z4807 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z6761,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z7483,Z2212,Z2212⟩,(R u62 Z3191 62)⟩,⟨⟨Z621,(R Z5003 u107 107),Z621,Z621⟩,⟨(R (R Z1602 u96 96) u127 127),Z6912,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2402,Z7617,Z2402,Z2402⟩,Z3505⟩,⟨⟨Z788,(R (R Z5435 u32 32) u96 96),Z788,Z788⟩,⟨(R u100 Z1859 100),Z7191,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2602,(R (R Z7764 u28 28) u52 52),Z2602,Z2602⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4380,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5777,Z1114,Z1114⟩,⟨(R u56 Z2033 56),(R Z7357 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z368 71),(R Z4854 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1374,(R Z6796 u28 28),Z1374,Z1374⟩,⟨(R Z2267 u36 36),Z7517,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3321⟩,⟨⟨Z654,Z5031,Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z6944 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7693 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3579⟩,⟨⟨(R u65 Z851 65),(R (R Z5511 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z7222,Z1899,Z1899⟩,⟨Z2651,(R Z7794 u52 52),Z2651,Z2651⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,(R (R Z5610 u32 32) u96 96),Z956,Z956⟩,⟨Z1948,(R Z7256 u28 28),Z1948,Z1948⟩,(R u117 Z2749 117)⟩,⟨⟨Z292,(R (R Z4461 u32 32) u96 96),Z292,Z292⟩,⟨(R u71 Z1163 71),Z6273,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z7413 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u74 Z484 74),(R Z4892 u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1461,(R Z6843 u28 28),Z1461,Z1461⟩,⟨(R Z2342 u125 125),Z7560,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3385⟩,⟨⟨(R u7 Z710 7),Z5258,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1754 100),(R Z6992 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2497,(R Z7734 u28 28),Z2497,Z2497⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u53 53),(R (R Z5638 u32 32) u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1973,Z7284,Z1973,Z1973⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z324 71),(R Z4745 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6719,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u74 Z2175 74),(R Z7449 u28 28),(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3104⟩,⟨⟨Z551,Z4972,Z551,Z551⟩,⟨(R u62 Z1510 62),Z6877,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2377 126),(R Z7592 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3452⟩,⟨⟨(R u71 Z748 71),Z5286,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1847 100),(R Z7025 u52 52),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2541 121),(R Z7751 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4228,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1084,(R Z5753 u107 107),Z1084,Z1084⟩,⟨(R u71 Z2010 71),Z7334,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u56 Z2882 56)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z6776,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2243,(R Z7491 u28 28),Z2243,Z2243⟩,(R u126 Z3201 126)⟩,⟨⟨Z631,Z5007,Z631,Z631⟩,⟨(R u1 Z1663 1),Z6920,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2409 63),(R Z7628 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3515⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5441 u32 32) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1863 100),Z7197,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2611 u122 122),(R (R Z7768 u28 28) u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4430 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5794 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2052 u36 36),Z7366,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),(R Z4862 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,Z6802,Z1379,Z1379⟩,⟨(R u100 Z2285 100),(R Z7522 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3335⟩,⟨⟨(R Z675 u10 10),Z5040,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1720,(R Z6957 u52 52),Z1720,Z1720⟩,⟨Z2461,Z7699,Z2461,Z2461⟩,Z3595⟩,⟨⟨Z859,(R (R Z5515 u32 32) u96 96),Z859,Z859⟩,⟨(R u117 Z1905 117),Z7227,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2657,Z7823,Z2657,Z2657⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5617 u32 32) u96 96) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1952,Z7261,Z1952,Z1952⟩,(R u117 Z2761 117)⟩,⟨⟨Z296,Z4548,Z296,Z296⟩,⟨(R u71 Z1171 71),(R Z6409 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z7425,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z493,Z4927,Z493,Z493⟩,⟨(R Z1472 u61 61),(R Z6847 u28 28),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2347 u125 125),(R Z7568 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3405⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z6997 u28 28),Z1763,Z1763⟩,⟨Z2501,(R Z7738 u28 28),Z2501,Z2501⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3998 u32 32) u76 76) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1053 117),Z5710,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z7289,Z1977,Z1977⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z328 71),(R Z4774 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),Z6749,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2191,Z7456,Z2191,Z2191⟩,Z3115⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4981 u32 32) u96 96),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u63 Z1566 63),(R Z6881 u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2386 126),(R Z7596 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3469⟩,⟨⟨Z758,Z5296,Z758,Z758⟩,⟨(R u100 Z1851 100),(R Z7034 u52 52),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2548 121),(R Z7756 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4319 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1099,(R Z5759 u107 107),Z1099,Z1099⟩,⟨(R u71 Z2018 71),(R Z7341 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z6783 u28 28),Z1341,Z1341⟩,⟨Z2249,(R Z7499 u52 52),Z2249,Z2249⟩,(R u63 Z3231 63)⟩,⟨⟨Z641,Z5014,Z641,Z641⟩,⟨(R u1 Z1675 1),Z6927,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2420 63),Z7639,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3524⟩,⟨⟨Z811,Z5467,Z811,Z811⟩,⟨(R u100 Z1867 100),Z7203,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2634 u52 52),Z7778,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨Z247,(R (R (R Z4435 u32 32) u96 96) u107 107),Z247,Z247⟩,⟨(R Z1128 u94 94),(R Z5805 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2067 100),Z7383,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4869 u76 76) u107 107),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1389,Z6813,Z1389,Z1389⟩,⟨(R Z2316 u61 61),(R Z7530 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3351⟩,⟨⟨(R u74 Z679 74),(R (R Z5222 u32 32) u96 96),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1735 u36 36),Z6968,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2477 u64 64),(R Z7703 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3620⟩,⟨⟨Z897,(R Z5552 u107 107),Z897,Z897⟩,⟨Z1919,Z7241,Z1919,Z1919⟩,⟨Z2661,Z7829,Z2661,Z2661⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R (R Z5600 u32 32) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,Z7247,Z1931,Z1931⟩,⟨Z2694,(R Z7846 u52 52),Z2694,Z2694⟩⟩,⟨⟨Z270,(R (R Z4442 u32 32) u96 96),Z270,Z270⟩,⟨(R u7 Z1141 7),Z5823,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z7396,Z2083,Z2083⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z428 65),(R Z4877 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),Z6830,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2323,Z7536,Z2323,Z2323⟩,Z3372⟩,⟨⟨(R u74 Z689 74),(R (R Z5237 u32 32) u96 96),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1743,Z6979,Z1743,Z1743⟩,⟨Z2486,Z7724,Z2486,Z2486⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),(R (R Z5625 u32 32) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1957,Z7269,Z1957,Z1957⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z4736 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1183 20),Z6633,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2159 u10 10),Z7440,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3071⟩,⟨⟨Z515,(R (R Z4953 u32 32) u96 96),Z515,Z515⟩,⟨Z1490,(R Z6854 u52 52),Z1490,Z1490⟩,⟨(R u62 Z2358 62),Z7584,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3430⟩,⟨⟨(R u71 Z733 71),Z5270,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1790 u36 36),(R Z7007 u52 52),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2506,(R Z7743 u28 28),Z2506,Z2506⟩,Z3691⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4030 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u117 Z1064 117),(R Z5719 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1990 7),Z7298,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨(R u71 Z333 71),(R Z4782 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6755,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2206,(R Z7472 u52 52),Z2206,Z2206⟩,(R Z3120 u122 122)⟩,⟨⟨Z605,(R (R Z4986 u32 32) u96 96),Z605,Z605⟩,⟨Z1591,Z6908,Z1591,Z1591⟩,⟨(R u126 Z2394 126),Z7602,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3500⟩,⟨⟨Z780,(R (R Z5432 u32 32) u96 96),Z780,Z780⟩,⟨(R u100 Z1856 100),Z7183,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2582 u52 52),(R (R Z7761 u28 28) u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3733⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4370 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1106,Z5769,Z1106,Z1106⟩,⟨Z2024,(R Z7353 u28 28),Z2024,Z2024⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4850 u76 76) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1370,(R Z6791 u52 52),Z1370,Z1370⟩,⟨Z2261,(R Z7512 u28 28),Z2261,Z2261⟩,(R u126 Z3302 126)⟩,⟨⟨Z650,(R Z5022 u107 107),Z650,Z650⟩,⟨(R u65 Z1698 65),(R Z6936 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u107 107),(R Z7688 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3534⟩,⟨⟨(R u65 Z845 65),Z5488,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z7216,Z1893,Z1893⟩,⟨Z2644,(R Z7789 u52 52),Z2644,Z2644⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z926 20),(R (R Z5606 u32 32) u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1940,(R Z7253 u28 28),Z1940,Z1940⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7852 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z289,(R (R Z4448 u32 32) u96 96),Z289,Z289⟩,⟨(R u7 Z1148 7),Z6057,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z7407,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u74 Z473 74),(R Z4884 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1449,(R Z6837 u52 52),Z1449,Z1449⟩,⟨Z2334,Z7557,Z2334,Z2334⟩,Z3380⟩,⟨⟨(R Z702 u94 94),(R (R Z5241 u32 32) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1751 100),Z6988,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2490,(R Z7730 u52 52),Z2490,Z2490⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5632 u32 32) u96 96),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1966,Z7277,Z1966,Z1966⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z4742 u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6677,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u74 Z2166 74),(R Z7445 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4961,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6874,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),(R Z7589 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3443⟩,⟨⟨(R u71 Z742 71),(R Z5279 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R Z7020 u52 52),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2516 57),(R Z7748 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4201 u32 32) u96 96),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1077,Z5732,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z7322 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z337 7),(R Z4808 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z6762 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,(R Z7484 u52 52),Z2213,Z2213⟩,(R u62 Z3192 62)⟩,⟨⟨Z625,Z5004,Z625,Z625⟩,⟨(R (R Z1603 u96 96) u127 127),Z6913,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u63 Z2404 63),Z7623,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3509⟩,⟨⟨Z799,(R (R Z5436 u32 32) u96 96),Z799,Z799⟩,⟨(R u100 Z1860 100),(R Z7192 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2607 u122 122),(R Z7765 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4425 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,Z5781,Z1115,Z1115⟩,⟨(R u56 Z2038 56),(R Z7358 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z369 71),(R Z4857 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1375,Z6797,Z1375,Z1375⟩,⟨(R u100 Z2279 100),Z7518,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3326⟩,⟨⟨Z655,Z5034,Z655,Z655⟩,⟨(R u65 Z1704 65),Z6950,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7694 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3589⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1900 117),Z7223,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2652,Z7798,Z2652,Z2652⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R (R Z5611 u32 32) u96 96),Z958,Z958⟩,⟨Z1949,Z7257,Z1949,Z1949⟩,(R u117 Z2752 117)⟩,⟨⟨Z293,(R (R Z4462 u32 32) u96 96),Z293,Z293⟩,⟨(R u71 Z1165 71),Z6313,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z7418,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4896 u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1469 u61 61),(R Z6844 u28 28),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2344 u125 125),Z7561,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3386⟩,⟨⟨(R u7 Z713 7),(R Z5259 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,(R Z6993 u28 28),Z1755,Z1755⟩,⟨Z2498,(R Z7735 u28 28),Z2498,Z2498⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1047 u53 53),(R (R Z5641 u32 32) u96 96),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1974,(R Z7285 u52 52),Z1974,Z1974⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z325 71),(R Z4746 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z6720,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u74 Z2177 74),(R Z7450 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3106⟩,⟨⟨Z553,Z4973,Z553,Z553⟩,⟨(R u62 Z1520 62),Z6878,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2380 126),(R Z7593 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3454⟩,⟨⟨(R u71 Z749 71),Z5287,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1848 100),Z7026,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2542 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4229,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5754 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z7338,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z6779,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2245,Z7494,Z2245,Z2245⟩,(R u126 Z3202 126)⟩,⟨⟨Z632,Z5010,Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z6922 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2413 63),(R Z7630 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3517⟩,⟨⟨(R Z808 u96 96),Z5454,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1864 100),Z7198,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2612 u122 122),Z7772,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4431 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5796 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2057 100),Z7378,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z401 1),(R Z4863 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1381,(R Z6804 u52 52),Z1381,Z1381⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7524 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3337⟩,⟨⟨Z676,(R (R Z5209 u32 32) u96 96),Z676,Z676⟩,⟨Z1729,(R Z6961 u28 28),Z1729,Z1729⟩,⟨Z2463,Z7700,Z2463,Z2463⟩,Z3596⟩,⟨⟨Z864,(R (R Z5516 u32 32) u96 96),Z864,Z864⟩,⟨(R u117 Z1909 117),(R Z7238 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2658,Z7824,Z2658,Z2658⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5618 u32 32) u96 96) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1953,Z7262,Z1953,Z1953⟩,(R u117 Z2764 117)⟩,⟨⟨Z297,(R Z4554 u107 107),Z297,Z297⟩,⟨(R u71 Z1172 71),Z6521,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),(R Z7434 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u121 Z3046 121)⟩,⟨⟨Z500,Z4929,Z500,Z500⟩,⟨(R Z1473 u61 61),Z6849,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2348,Z7569,Z2348,Z2348⟩,Z3422⟩,⟨⟨(R u7 Z720 7),Z5263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R (R Z6999 u28 28) u52 52),Z1765,Z1765⟩,⟨Z2502,(R (R Z7739 u28 28) u52 52),Z2502,Z2502⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,Z5711,Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z7290 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z4775 u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),Z6750,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,Z7457,Z2194,Z2194⟩,Z3116⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R (R Z4982 u32 32) u96 96) u107 107),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u63 Z1569 63),Z6903,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2388 126),Z7597,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3470⟩,⟨⟨Z762,Z5298,Z762,Z762⟩,⟨(R u100 Z1852 100),Z7035,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7757 u28 28) u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4320 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1100,Z5761,Z1100,Z1100⟩,⟨(R u71 Z2019 71),Z7342,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z6784,Z1358,Z1358⟩,⟨Z2252,Z7503,Z2252,Z2252⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z644,Z5015,Z644,Z644⟩,⟨(R u65 Z1689 65),Z6929,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,(R Z7641 u52 52),Z2423,Z2423⟩,Z3525⟩,⟨⟨(R u1 Z817 1),Z5468,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1868 100),Z7204,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2635 u52 52),Z7779,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨Z265,(R (R (R Z4436 u32 32) u96 96) u107 107),Z265,Z265⟩,⟨Z1129,(R Z5809 u107 107),Z1129,Z1129⟩,⟨(R u100 Z2069 100),Z7388,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4870 u76 76) u107 107),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1390,Z6814,Z1390,Z1390⟩,⟨(R Z2318 u61 61),Z7531,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3352⟩,⟨⟨Z682,Z5224,Z682,Z682⟩,⟨(R Z1736 u36 36),(R Z6972 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2478 u64 64),Z7714,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3632⟩,⟨⟨(R u90 Z899 90),(R Z5553 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1924,Z7243,Z1924,Z1924⟩,⟨Z2662,(R Z7830 u52 52),Z2662,Z2662⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R Z5601 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1935,(R Z7248 u28 28),Z1935,Z1935⟩,⟨(R u100 Z2695 100),(R Z7849 u52 52),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z271,(R (R Z4443 u32 32) u96 96),Z271,Z271⟩,⟨(R u7 Z1143 7),Z5826,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z7398,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3018⟩,⟨⟨(R u65 Z430 65),(R Z4878 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6832,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2325,(R Z7537 u52 52),Z2325,Z2325⟩,Z3373⟩,⟨⟨(R u74 Z691 74),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1746,(R Z6980 u52 52),Z1746,Z1746⟩,⟨Z2487,(R Z7725 u52 52),Z2487,Z2487⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),(R (R Z5626 u32 32) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1959,Z7273,Z1959,Z1959⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z6641,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2160 u10 10),Z7441,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z518,Z4955,Z518,Z518⟩,⟨(R (R Z1495 u94 94) u125 125),Z6864,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2360 62),(R Z7586 u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3434⟩,⟨⟨(R u71 Z736 71),Z5271,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1792 100),Z7016,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2507,(R Z7745 u28 28),Z2507,Z2507⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4070 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),Z5725,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),Z7302,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨Z334,(R (R (R Z4800 u32 32) u76 76) u96 96),Z334,Z334⟩,⟨(R u121 Z1274 121),Z6759,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R Z7477 u52 52),Z2207,Z2207⟩,(R Z3121 u122 122)⟩,⟨⟨Z609,(R (R Z4989 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1600 u96 96),Z6909,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2396,(R Z7603 u52 52),Z2396,Z2396⟩,Z3501⟩,⟨⟨(R Z782 u32 32),(R (R Z5433 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1857 100),Z7188,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2584 u52 52),(R Z7762 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4371 u32 32) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,Z5772,Z1108,Z1108⟩,⟨Z2030,(R Z7354 u28 28),Z2030,Z2030⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z366 71),(R Z4852 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,Z6794,Z1372,Z1372⟩,⟨(R Z2264 u36 36),Z7513,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z651,Z5029,Z651,Z651⟩,⟨(R u65 Z1700 65),Z6940,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7690 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3572⟩,⟨⟨(R u65 Z847 65),Z5489,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u53 53),(R Z7217 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2645,Z7791,Z2645,Z2645⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R (R Z5608 u32 32) u96 96) u107 107),Z943,Z943⟩,⟨Z1942,(R Z7254 u28 28),Z1942,Z1942⟩,(R u117 Z2746 117)⟩,⟨⟨Z290,(R (R Z4450 u32 32) u96 96),Z290,Z290⟩,⟨(R u71 Z1158 71),Z6089,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),(R Z7409 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4887 u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1450,(R Z6839 u28 28),Z1450,Z1450⟩,⟨Z2336,Z7558,Z2336,Z2336⟩,Z3382⟩,⟨⟨Z705,(R (R Z5242 u32 32) u96 96),Z705,Z705⟩,⟨(R u100 Z1752 100),Z6989,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2493,(R Z7732 u52 52),Z2493,Z2493⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5633 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1971,Z7278,Z1971,Z1971⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z321 71),(R Z4743 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6714,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u74 Z2169 74),(R Z7446 u28 28),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3102⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4966 u32 32) u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),Z6875,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2367 62),(R Z7590 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3445⟩,⟨⟨(R u71 Z745 71),(R Z5283 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1845 100),Z7023,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2535 121),(R Z7749 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4202 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z5736,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z7332,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z6763,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,(R Z7486 u52 52),Z2215,Z2215⟩,(R u62 Z3193 62)⟩,⟨⟨Z628,Z5005,Z628,Z628⟩,⟨(R (R Z1604 u96 96) u127 127),Z6914,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u63 Z2407 63),(R Z7625 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3510⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5437 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1861 100),Z7193,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2608 u122 122),(R (R Z7766 u28 28) u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4427 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5790 u107 107),Z1118,Z1118⟩,⟨(R u56 Z2044 56),(R (R Z7360 u28 28) u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4859 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1376,Z6799,Z1376,Z1376⟩,⟨Z2280,Z7519,Z2280,Z2280⟩,Z3328⟩,⟨⟨Z666,Z5036,Z666,Z666⟩,⟨Z1706,Z6954,Z1706,Z1706⟩,⟨Z2454,(R (R Z7695 u28 28) u52 52),Z2454,Z2454⟩,Z3591⟩,⟨⟨(R u65 Z854 65),(R (R Z5513 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z7224,Z1902,Z1902⟩,⟨Z2655,Z7818,Z2655,Z2655⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R (R Z5612 u32 32) u96 96),Z961,Z961⟩,⟨Z1950,Z7258,Z1950,Z1950⟩,(R u117 Z2755 117)⟩,⟨⟨Z294,(R (R Z4463 u32 32) u96 96),Z294,Z294⟩,⟨(R u71 Z1167 71),Z6329,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z7419,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4924 u32 32) u96 96),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R Z1470 u61 61),(R Z6845 u28 28),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2345 u125 125),(R Z7562 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3388⟩,⟨⟨(R u7 Z714 7),Z5260,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z6995 u28 28),Z1756,Z1756⟩,⟨Z2499,(R Z7736 u28 28),Z2499,Z2499⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u53 53),(R (R Z5645 u32 32) u96 96),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1975,Z7287,Z1975,Z1975⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z6725,Z1235,Z1235⟩,⟨(R u74 Z2180 74),(R (R Z7451 u28 28) u52 52),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3107⟩,⟨⟨Z555,Z4974,Z555,Z555⟩,⟨Z1553,(R Z6879 u52 52),Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z7594 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3456⟩,⟨⟨(R u71 Z751 71),Z5290,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1849 100),Z7028,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7753 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4316,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1093,(R Z5755 u107 107),Z1093,Z1093⟩,⟨(R u71 Z2013 71),Z7339,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u56 Z2894 56)⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4829 u32 32) u76 76) u96 96) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z6780,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2246,Z7496,Z2246,Z2246⟩,(R u126 Z3207 126)⟩,⟨⟨Z635,(R Z5012 u107 107),Z635,Z635⟩,⟨(R u1 Z1669 1),Z6925,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u63 Z2415 63),(R Z7633 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3519⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5457,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1865 100),(R Z7200 u52 52),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2613,Z7773,Z2613,Z2613⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4432 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5797 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2058,Z7380,Z2058,Z2058⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z410 u10 10),(R Z4866 u76 76),(R Z410 u10 10),(R Z410 u10 10)⟩,⟨Z1387,(R Z6808 u28 28),Z1387,Z1387⟩,⟨Z2295,(R Z7527 u28 28),Z2295,Z2295⟩,Z3339⟩,⟨⟨(R Z677 u10 10),Z5211,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1732,Z6962,Z1732,Z1732⟩,⟨Z2472,Z7701,Z2472,Z2472⟩,Z3611⟩,⟨⟨(R u20 Z877 20),(R (R Z5519 u32 32) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u117 Z1911 117),Z7239,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2659,(R Z7825 u52 52),Z2659,Z2659⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5619 u32 32) u96 96) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1954,(R Z7263 u52 52),Z1954,Z1954⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨Z298,(R Z4594 u107 107),Z298,Z298⟩,⟨(R u71 Z1174 71),(R Z6525 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z7436,Z2136,Z2136⟩,(R u121 Z3048 121)⟩,⟨⟨Z503,Z4930,Z503,Z503⟩,⟨Z1484,Z6851,Z1484,Z1484⟩,⟨(R u62 Z2351 62),(R Z7578 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3424⟩,⟨⟨(R u7 Z722 7),Z5266,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,Z7003,Z1779,Z1779⟩,⟨Z2503,(R Z7740 u28 28),Z2503,Z2503⟩,Z3677⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4013 u76 76) u107 107),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u117 Z1056 117),Z5712,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),(R Z7292 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z330 71),(R Z4777 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6751,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2196,Z7458,Z2196,Z2196⟩,Z3117⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4983 u32 32) u96 96),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u63 Z1571 63),Z6905,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2390 126),Z7598,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3471⟩,⟨⟨Z771,Z5301,Z771,Z771⟩,⟨(R u100 Z1853 100),Z7173,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7758 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4330,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1102,Z5762,Z1102,Z1102⟩,⟨(R u71 Z2021 71),(R Z7343 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z6788,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,Z7507,Z2254,Z2254⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z646,Z5016,Z646,Z646⟩,⟨(R u65 Z1692 65),(R Z6930 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,(R Z7648 u28 28),Z2429,Z2429⟩,Z3528⟩,⟨⟨(R u1 Z827 1),(R Z5474 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1869 100),Z7206,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2637 u52 52),(R Z7780 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨Z267,(R (R Z4437 u32 32) u96 96),Z267,Z267⟩,⟨(R u7 Z1132 7),Z5817,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z7389,Z2071,Z2071⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4871 u76 76) u107 107),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1391,(R Z6816 u52 52),Z1391,Z1391⟩,⟨(R Z2319 u61 61),Z7532,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3353⟩,⟨⟨(R u74 Z683 74),Z5229,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u100 Z1739 100),Z6975,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2480 u64 64),Z7715,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3633⟩,⟨⟨(R u90 Z907 90),Z5559,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1925,Z7244,Z1925,Z1925⟩,⟨Z2663,(R Z7832 u52 52),Z2663,Z2663⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31509 ok31509)
