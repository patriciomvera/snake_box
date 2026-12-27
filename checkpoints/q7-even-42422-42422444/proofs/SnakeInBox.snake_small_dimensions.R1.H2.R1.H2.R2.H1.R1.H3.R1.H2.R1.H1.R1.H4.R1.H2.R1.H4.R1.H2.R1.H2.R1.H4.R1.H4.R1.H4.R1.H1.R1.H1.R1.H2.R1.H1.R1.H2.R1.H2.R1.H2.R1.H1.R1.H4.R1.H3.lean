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
private def s40479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 6644097059) (lf 102260353220632) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874766020804) (lf 999887086058979360) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 13134604257418382180388) (lf 7305766419586253045782) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 8265060165114212745244) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1044939576281907208) (lf 16040730831) (lf 16040730831)) (node (lf 15906480301) (lf 891813892027105312) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 1035913683047514123) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 8486529189186280128556) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769429) (lf 7231889365801174908940) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 101166882308138) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 9150611983537613340730) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 855774093314916372) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 1071971072872398928) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 1026937269984591896) (lf 15369281699) (lf 15369281699)) (node (lf 14698520779) (lf 96766150213640) (lf 14698520779) (lf 14698520779)) (node (lf 135805726957799) (lf 8781623039076013375510) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 8412697168098940895260) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 765688905285664780) (lf 15101206733) (lf 15101206733)) (node (lf 974965) (lf 8781587015776552484896) (lf 974965) (lf 974965))) (node (node (lf 10182981046451145187332) (lf 1026915282369413164) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 8486421108292781178934) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625000986) (lf 909828289194442764) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652350) (lf 891817191635730494) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506840682637) (lf 1035947767908483083) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565911115702276) (lf 9150593979034708475980) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332555800609) (lf 891817184522125332) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309863) (lf 1044949475510583358) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1117018059967332376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 828747002958528520) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076843046387410583718) (lf 101166882177050) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187979) (lf 102263641554968) (lf 1187979) (lf 1187979)) (node (lf 11879694480) (lf 7527109346167288709164) (lf 11879694480) (lf 11879694480)) (node (lf 981901281160872082) (lf 7453160222693544607756) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 135255098540210) (lf 7674701308757696561188) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 100066162565254) (lf 1008906381418037302) (lf 100066162565254) (lf 100066162565254)) (node (lf 4094124077) (lf 8412724203990356328502) (lf 4094124077) (lf 4094124077)) (node (lf 6510321755) (lf 8191264172823892541452) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 999913478297469008) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 1117019160754192486) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 8486529211176512684116) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890896033) (lf 7010456384819777716246) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 8191327260602071187536) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3539301) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 8043600157037493141532) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 936845488643768328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723248810) (lf 828753601639006240) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1140957193) (lf 126450682494987) (lf 1140957193) (lf 1140957193)) (node (lf 12349489316) (lf 8265096202707324796972) (lf 12349489316) (lf 12349489316)) (node (lf 52232775721031) (lf 1044919785340747788) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 972878685722574886) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590831888008332066826) (lf 1116994970222804999) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 8412670162993851039802) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101304989) (lf 127553415331860) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 909834889216999492) (lf 3178773) (lf 3178773))) (node (node (lf 2214797329) (lf 94563771711512) (lf 2214797329) (lf 2214797329)) (node (lf 14564335815) (lf 9150612001129799385178) (lf 14564335815) (lf 14564335815)) (node (lf 13060754226330580041762) (lf 1044926383081701398) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3506497)))) (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 1035930175722176536) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874766020744) (lf 104465416757310) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1062977070778040484) (lf 1044939577221431318) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 954848888681562140) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 7969930263337716285448) (lf 14966972615) (lf 14966972615)) (node (lf 7449927727) (lf 1071957877122252832) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 837764092583575563) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 7822257256844736544822) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565912) (lf 8191120057635816423436) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1121531562716496056) (lf 7453376411968333201450) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888187405) (lf 1117009263874179083) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 8412670172889455689804) (lf 13624729795) (lf 13624729795)) (node (lf 123160269373598) (lf 909820588183601172) (lf 123160269373598) (lf 123160269373598)) (node (lf 3473693) (lf 127558248497246) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 123151745466392) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 972852292208459784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805324288167) (lf 7010483408616565243930) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 8486511165991677591580) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 882782497342128140) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974931) (lf 1044957170078826528) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 1116987273641295883) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455804051482) (lf 8265096208204882935862) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610379350171) (lf 7674701295563557027852) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249009888) (lf 999903582692819006) (lf 17249009888) (lf 17249009888))) (node (node (lf 120956816408716) (lf 1026943867054456843) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289283) (lf 981901273039814740) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600517664) (lf 909834881834975252) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522857) (lf 1071984267414585406) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 19864535076) (lf 7527046286976412385308) (lf 19864535076) (lf 19864535076)) (node (lf 130306155323595) (lf 828750301493461000) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257893) (lf 127555161243674) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695889) (lf 112155286503435) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 8412553061706957799468) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632900) (lf 1044917586317459468) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 1116992772206690358) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 9150611981338590085174) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 1044953870201716748) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 1071975470382039128) (lf 3326217) (lf 3326217))) (node (node (lf 14966595743) (lf 918820090991050776) (lf 14966595743) (lf 14966595743)) (node (lf 12027664488512300269574) (lf 1035947767908483158) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 141302345375905) (lf 792721505414021142) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473719) (lf 8781650092559614853200) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 9150404801462079504412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1071953477465128968) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 7453250305681208459296) (lf 1941613) (lf 1941613))) (node (node (lf 5435957257) (lf 774704900767711243) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 981879282807259180) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 792721504742932492) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583256) (lf 7674701309857208188966) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120407194837147) (lf 954875276826345483) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015575691422) (lf 1008908577555529786) (lf 105015575691422) (lf 105015575691422)) (node (lf 8265136760400524181660) (lf 909811792090447892) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326229) (lf 909835988728627270) (lf 3326229) (lf 3326229))) (node (node (lf 123705863938193) (lf 1035922479140667416) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253833) (lf 9150621011627589025888) (lf 14564253833) (lf 14564253833)) (node (lf 15369789603) (lf 882802294054748182) (lf 15369789603) (lf 15369789603)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 981896874993221656) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 936853183950094398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 1044943975268007958) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3375485) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062946280693907620) (lf 8486457122796149047324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223439) (lf 8781623031379431981064) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 1044939577892519968) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 94563771711499) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 8412553067204515938358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 855780695619387404) (lf 15101272277) (lf 15101272277)) (node (lf 761917) (lf 104465954111550) (lf 761917) (lf 761917))) (node (node (lf 51129505521677) (lf 123151745466379) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 1035940071327055948) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 111062486171668) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 7969876249829001691198) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 1008926169741606936) (lf 6912598055) (lf 6912598055)) (node (lf 59928551710789) (lf 792716006916276232) (lf 59928551710789) (lf 59928551710789)) (node (lf 127008828350631) (lf 1044923084815204378) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 126452897726475) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 9150620974244193681436) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 972854491231715340) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 891809494249029668) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 837769595577647158) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 1008906378532274230) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 8781505939988143390732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 1071964475265761348) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 1117015861950873696) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 1117009263874195540) (lf 15369609413) (lf 15369609413)) (node (lf 123710025212065) (lf 936859778536783892) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260715) (lf 8781560015069509140550) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 8264916049926136627228) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871693) (lf 8191075019440519381000) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960227) (lf 7674701303260138422298) (lf 16040960227) (lf 16040960227))) (node (node (lf 1302663) (lf 119855827861528) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 918828887755554860) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400518164) (lf 792718206208000012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 999895885440335910) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 918836587893719098) (lf 18143619751945) (lf 18143619751945)) (node (lf 516155) (lf 8043699252721969889338) (lf 516155) (lf 516155)) (node (lf 6241820701) (lf 1071984264059142156) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 891817192172601406) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 1008892084880637976) (lf 12819095703) (lf 12819095703)) (node (lf 13893165251) (lf 1117015860944044118) (lf 13893165251) (lf 13893165251)) (node (lf 9445746397715736690848) (lf 7674566193072293806102) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3473723) (lf 1071984269562069086) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538124898317) (lf 8043618171436002656284) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989323) (lf 999900281473581064) (lf 6375989323) (lf 6375989323)) (node (lf 7315693645) (lf 882802294725836832) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 918820090991050763) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 1116987273641639980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038389123694614) (lf 7969714092754625363980) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956300009) (lf 7674728331454972461094) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120407194820755) (lf 1026932871938015243) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926021685280) (lf 8265123232001670463546) (lf 175926021685280) (lf 175926021685280)) (node (lf 6510338135) (lf 96767760924692) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 127556637884486) (lf 3277079) (lf 3277079))) (node (node (lf 1008894837821505680) (lf 954863182198259736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027366537) (lf 111058526748692) (lf 14027366537) (lf 14027366537)) (node (lf 1859779) (lf 999895884366594070) (lf 1859779) (lf 1859779)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1117004865827602456) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 7674476113383164837896) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400238163494748198) (lf 8191291199919214952470) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 1026906483659030556) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 693631310173995020) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 24696963180) (lf 1044943975939096608) (lf 24696963180) (lf 24696963180))) (node (node (lf 46730922074117) (lf 1008900883591462956) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 918834385313693750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007636) (lf 972874285931233292) (lf 136354476007636) (lf 136354476007636)) (node (lf 1941725) (lf 118759605272664) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663780156267462668) (lf 136348502523990) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 8486484170782192386124) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 104465953177620) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 8191246185913173721150) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 1026943867054456856) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140365) (lf 7969669054559328321544) (lf 51132727140365) (lf 51132727140365)) (node (lf 135805189808295) (lf 7231889373497756303386) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 94560952975371) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 8264961094718503436332) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 6272568601973985820684) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 855785095276511268) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 100061329932299) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155389082) (lf 8265123229802647207990) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253801626) (lf 8191246158425383026700) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 127556637818950) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 1117018059967332363) (lf 4228112411) (lf 4228112411)) (node (lf 15369543813) (lf 9150566961834990714964) (lf 15369543813) (lf 15369543813)) (node (lf 141302345490641) (lf 999917870841004052) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 1044953874094030918) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 6863008536317934354460) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 8191102041038283653128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040878251) (lf 1044953871141240858) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695903) (lf 123151744958475) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 8486421102795223040044) (lf 12550824083) (lf 12550824083)) (node (lf 120960776315090) (lf 7453178237092054122508) (lf 120960776315090) (lf 120960776315090)) (node (lf 7986798679) (lf 882806693175001126) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454856) (lf 981886979388424203) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 34638576148527) (lf 9150503897146556252218) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 855766396733407252) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 999903583229689918) (lf 3244303) (lf 3244303))) (node (node (lf 2214846489) (lf 819749693805658136) (lf 2214846489) (lf 2214846489)) (node (lf 14027382981) (lf 8412724223781565628506) (lf 14027382981) (lf 14027382981)) (node (lf 6778806339) (lf 792723704437309462) (lf 6778806339) (lf 6778806339)) (lf 3375425))) (node (node (node (lf 352267) (lf 3359091) (lf 352267) (lf 352267)) (node (lf 11068532865973856059404) (lf 9150422815860589019164) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449862223) (lf 7305766411889671651336) (lf 7449862223) (lf 7449862223)) (node (lf 1941709) (lf 972874287273410592) (lf 1941709) (lf 1941709))) (node (node (lf 14026940553) (lf 85770967367708) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 9150566939844758159404) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 8191102043237306908684) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775325369) (lf 8191291208715307974694) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043492070650799079562) (lf 1117004867103031372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 8412724206189379584058) (lf 4765294659) (lf 4765294659)) (node (lf 6376087631) (lf 936836688792256532) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 127556906319946) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 1026920777309929496) (lf 2617548835) (lf 2617548835)) (node (lf 15638143185) (lf 909811794976522266) (lf 15638143185) (lf 15638143185)) (node (lf 13134604257418382426180) (lf 891813891356016662) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 3422904355) (lf 981886979388424216) (lf 3422904355) (lf 3422904355)) (node (lf 972891882010476680) (lf 96768030056484) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 125909316706469) (lf 7674701301061115166742) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8412634117704157593628) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 7453367386077380771848) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 936849888300892192) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1116978477548142603) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 9150611975841031946284) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 7305676342096147333132) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410315186392) (lf 127555161374762) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 18143888236565) (lf 1008922871206674443) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 9150620990736868098106) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 101166210138132) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375389) (lf 999917876880851032) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1035944469373550616) (lf 11611185285) (lf 11611185285)) (node (lf 13893198019) (lf 101164196724744) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 1044957169407737878) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 8486484144393913319452) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 96766418649100) (lf 14027432081) (lf 14027432081)) (node (lf 958547) (lf 8191327234213792120864) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 1035922481355735084) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 9150503894947532996662) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287955624935450) (lf 936849886958714892) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640521278) (lf 909831590145245246) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87971467575436) (lf 1117012562409111563) (lf 87971467575436) (lf 87971467575436)) (node (lf 13758931139) (lf 8486529206778466173004) (lf 13758931139) (lf 13758931139)) (node (lf 53332555735073) (lf 936853181466918932) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408169) (lf 8191327250706466537534) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 1117019159478976536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939107644646129676) (lf 7453178234893030866952) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 855780696558911514) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187975) (lf 102258473893899) (lf 1187975) (lf 1187975)) (node (lf 11879678096) (lf 7822257251347178405932) (lf 11879678096) (lf 11879678096)) (node (lf 1744981) (lf 7674521151578461880332) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 7969849213937586257956) (lf 991349) (lf 991349))) (node (node (lf 819742003734659206) (lf 1035927976698888199) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094124061) (lf 8486511180285328752694) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 1044946173620207628) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 127557308907600) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 774704900767711256) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345441489) (lf 8191048005539336503318) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 1044953874765119568) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 8264961085922410414108) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898083468) (lf 972874285662797832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857723052202) (lf 7010510433512864399392) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731789) (lf 136348502523928) (lf 2214731789) (lf 2214731789)) (node (lf 1458340) (lf 8412670155297269645356) (lf 1458340) (lf 1458340)) (node (lf 52232775720983) (lf 8781343810401557757964) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 999900283486847014) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897477251082) (lf 1116994971229945914) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844192430) (lf 8486457139288823463994) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832804045) (lf 747682203089190932) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 936856486981271620) (lf 3195157) (lf 3195157))) (node (node (lf 6509830169) (lf 981879282806915096) (lf 6509830169) (lf 6509830169)) (node (lf 15638077639) (lf 9150621008329054142554) (lf 15638077639) (lf 15638077639)) (node (lf 15504023779) (lf 7453250300183650320406) (lf 15504023779) (lf 15504023779)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 1116994970222805016) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766004360) (lf 122057602801758) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1044961022799544484) (lf 7453367393773962166294) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 8043735265026314502172) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1044949471886704648) (lf 16040714439) (lf 16040714439)) (node (lf 909391) (lf 7674701306558673305632) (lf 909391) (lf 909391))) (node (node (lf 12013723795) (lf 918828887084204043) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 837769592020877366) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495457816) (lf 1044928581433901068) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1153058409375531192) (lf 1044943976610185258) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 33537319477269) (lf 1117009265149542484) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161600707) (lf 8486457149184428113996) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708908190) (lf 12349472788) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490077) (lf 1071978769453793374) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 125351037157400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 127552475791368) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 7305631313796454940698) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 139275) (lf 3539327) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 891789696731086860) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899))) (node (node (lf 47830836371475) (lf 1116987274916986924) (lf 47830836371475) (lf 47830836371475)) (node (lf 11584834534455803985946) (lf 8412670160794827784246) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 121510733373595) (lf 7969849200743446724620) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 127556100948030) (lf 3162371) (lf 3162371))) (node (node (lf 120957017759884) (lf 1026943869671735392) (lf 120957017759884) (lf 120957017759884)) (node (lf 125907840311491) (lf 1008922871206690900) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944727638820388896) (lf 936856480001851412) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162411) (lf 8191291225207982391364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 19864535048) (lf 7822194192156302082076) (lf 19864535048) (lf 19864535048)) (node (lf 114912724082829) (lf 7010483398720960593928) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712016103) (lf 855785094605422618) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302667) (lf 116557292929048) (lf 1302667) (lf 1302667)) (node (lf 1532083) (lf 8486340038001930223660) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 8781325796003048243212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991351) (lf 101166882275366) (lf 991351) (lf 991351))) (node (node (lf 18143619768329) (lf 1116992771199516683) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 9150620988537844842550) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 8781623033578455236620) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 127558248431710) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 954848888546885656) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 1117012562409111638) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397716005191888) (lf 828750302432985110) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522871) (lf 1071984268622544976) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1677795333) (lf 3375473) (lf 1677795333) (lf 1677795333)) (node (lf 1417261) (lf 7527109337371195686940) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 855785093397463048) (lf 6376005711) (lf 6376005711)) (node (lf 893029) (lf 8191120068630932701216) (lf 893029) (lf 893029))) (node (node (lf 5436088337) (lf 819740897712504843) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 1008900880974135340) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 7305631306099873546252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161204) (lf 7969849215037097885734) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 102814874558611) (lf 112155958018059) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 1026922976333447226) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 936833390257324052) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 936857586492899398) (lf 3162391) (lf 3162391))) (node (node (lf 88521290514576) (lf 1116987273641295896) (lf 88521290514576) (lf 88521290514576)) (node (lf 15637995657) (lf 9150621013826612281444) (lf 15637995657) (lf 15637995657)) (node (lf 1892579) (lf 891809493309505558) (lf 1892579) (lf 1892579)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1008918473160097816) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 630578715964833800) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029808136231) (lf 7674755344256643710998) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 9150539909450900865052) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223437) (lf 1044957168468213768) (lf 6510223437) (lf 6510223437)) (node (lf 131407076245678) (lf 7674728328156437577760) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 945853788618670227) (lf 981879282806915079) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361651925158) (lf 8486340043499488362550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 882802293383659532) (lf 136904298930389) (lf 136904298930389)) (node (lf 1711431637323710524) (lf 108864000622662) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 33537050976269) (lf 125351037157387) (lf 33537050976269) (lf 33537050976269)) (node (lf 8338874188302428700867) (lf 1117004865827684428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051161) (lf 114361021104148) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244321) (lf 1044942878440718398) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 6912663591) (lf 1026940568519524376) (lf 6912663591) (lf 6912663591)) (node (lf 42336231399437) (lf 828744803935240200) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941383) (lf 828753601236353050) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 90119) (lf 85770966892568) (lf 90119) (lf 90119)) (node (lf 16040452267) (lf 6863008545114027376684) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 999876089398591500) (lf 6107619411) (lf 6107619411)) (node (lf 13651122103079349665842) (lf 972874287541846052) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84023517438318590189256710) (lf 954863185621057590) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1026920777310191670) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 7453367388276404027404) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 936857585956028486) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 1117015860944044043) (lf 4228128799) (lf 4228128799)) (node (lf 13758931077) (lf 8265123246295321624660) (lf 13758931077) (lf 13758931077)) (node (lf 123710025179345) (lf 972891874627551252) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 7969930297422576746566) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 8412490002516081475612) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724033677) (lf 1044923083607244808) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960203) (lf 7453367395972985421850) (lf 16040960203) (lf 16040960203))) (node (node (lf 1433735) (lf 119852807421963) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 8043699245025388494892) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 828747003226963980) (lf 119311307530437) (lf 119311307530437)) (node (lf 974951) (lf 127555161341990) (lf 974951) (lf 974951))) (node (node (lf 48930482233365) (lf 954865381221548043) (lf 48930482233365) (lf 48930482233365)) (node (lf 516151) (lf 8265060181606887161914) (lf 516151) (lf 516151)) (node (lf 6241755165) (lf 720658405899026452) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 909831590682116158) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 1026906483658555416) (lf 14966579351) (lf 14966579351)) (node (lf 15503777987) (lf 1035953265466703958) (lf 15503777987) (lf 15503777987)) (node (lf 9445746396616225063072) (lf 7969714098252183502870) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3506491))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 11068316684945203691532) (lf 8264979100320919928860) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449731147) (lf 127555697967112) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 891809493980594208) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 918820095219302428) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 8265123224305089069100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1044923083875680268) (lf 1777753) (lf 1777753)) (node (lf 141303956299993) (lf 8191237165519779430438) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 120409073901723) (lf 1026932874555457612) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475344416) (lf 8412697184591615311930) (lf 21475344416) (lf 21475344416)) (node (lf 6510338127) (lf 101165807435796) (lf 6510338127) (lf 6510338127)) (node (lf 3293463) (lf 1071965575314260038) (lf 3293463) (lf 3293463))) (node (node (lf 123156108132496) (lf 100061329932312) (lf 123156108132496) (lf 123156108132496)) (node (lf 15638143173) (lf 122053643190292) (lf 15638143173) (lf 15638143173)) (node (lf 1859747) (lf 127555161210902) (lf 1859747) (lf 1859747)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 6778363941) (lf 116554004594712) (lf 6778363941) (lf 6778363941)) (node (lf 13893214411) (lf 8190984947447971807240) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777123) (lf 1044949472826228758) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 1035913683047989276) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 720652908340871180) (lf 14027448525) (lf 14027448525)) (node (lf 202317522370640) (lf 7969930276531855818784) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10182728842672787832836) (lf 1008900880973791243) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 8043699250522946633782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 999895883695505420) (lf 1794139) (lf 1794139)) (node (lf 17181802716) (lf 122058140155998) (lf 17181802716) (lf 17181802716))) (node (node (lf 88521223397517) (lf 136347495612427) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 9150566957436944203852) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018337) (lf 118759604551700) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 1044943977952362558) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1035951066443415576) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 8191029983444245594120) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266394310) (lf 7453250302382673575962) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647199) (lf 100064618266648) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 8412535047308448284716) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 792716007184711692) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 891813892295540772) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 981884780365135883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816283967642) (lf 8412697182392592056374) (lf 102816283967642) (lf 102816283967642)) (node (lf 990912328639266970) (lf 1044943974596919308) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 1071965574777389126) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1117018061242564708) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 8412724220483030745172) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 127557845057556) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440941) (lf 1044957172628963398) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 7527091322972686172188) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 101166882029576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040681643) (lf 1044957169676173338) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 125353386082328) (lf 1695919) (lf 1695919)) (node (lf 12416606373) (lf 9150503889449974857772) (lf 12416606373) (lf 12416606373)) (node (lf 118761551708356) (lf 7674539165976971395084) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986798647) (lf 891813892429758502) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1008908580441292858) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 954865381355978810) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 936831191234035732) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 127556101013566) (lf 3260687) (lf 3260687))) (node (node (lf 2214830105) (lf 837764092583575576) (lf 2214830105) (lf 2214830105)) (node (lf 14564253893) (lf 8486511200076538052698) (lf 14564253893) (lf 14564253893)) (node (lf 6778806307) (lf 792724803948953622) (lf 6778806307) (lf 6778806307)) (lf 3408193))) (node (node (node (lf 614411) (lf 3391859) (lf 614411) (lf 614411)) (node (lf 90673421238057828838834188) (lf 7822338307344378200092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448523) (lf 7674701293364533772296) (lf 14027448523) (lf 14027448523)) (node (lf 1941677) (lf 999895885037682720) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 85767678558219) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 8412724198492798189612) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 1044926382410612748) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185305) (lf 1044949473899970598) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043618172539944263818) (lf 116557292945492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 8486511182484352008250) (lf 5033730115) (lf 5033730115)) (node (lf 6376054863) (lf 972865486348091412) (lf 6376054863) (lf 6376054863)) (node (lf 3195163) (lf 972891881070067792) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 1035927976698888216) (lf 2885984291) (lf 2885984291)) (node (lf 14564335753) (lf 936833392740794394) (lf 14564335753) (lf 14564335753)) (node (lf 13134604257418382426148) (lf 972878684648833046) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1008908577555300376) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476048404616) (lf 101166210785318) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 128108474179749) (lf 7969849206241004863510) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 8486421093999130017820) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 7674728314962298044424) (lf 14966972619) (lf 14966972619)) (node (lf 909415) (lf 999900283084193824) (lf 909415) (lf 909415))) (node (node (lf 1812111379) (lf 819749693805658123) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 9150620983040286703660) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 7453250294686092181516) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315186360) (lf 7453340383171314171946) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143888236557) (lf 1026937269984591883) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 8043735291414593568844) (lf 14161584323) (lf 14161584323)) (node (lf 123160269373646) (lf 855775192826560532) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391773) (lf 127557845844056) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 1117009263874179096) (lf 15369347237) (lf 15369347237)) (node (lf 14698537163) (lf 855758700151996424) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777063) (lf 8781650060673777647638) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 9150566931048665137180) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 101164465160204) (lf 123709085556881) (lf 123709085556881)) (node (lf 958515) (lf 1044953871543894048) (lf 958515) (lf 958515))) (node (node (lf 30238247673875) (lf 1035922479140667403) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576050203) (lf 954863182332723254) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765561280206010400794) (lf 7305766414088694906892) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210014103650366) (lf 936853187909517374) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 120957017759898) (lf 1117012563684425818) (lf 120957017759898) (lf 120957017759898)) (node (lf 14295802051) (lf 9150611993433217990732) (lf 14295802051) (lf 14295802051)) (node (lf 53332287299617) (lf 972881979022753812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424553) (lf 1044953873557159998) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 6715389547731715719196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 6125039683181291503624) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 936845489851727898) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 102263909990424) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 8043618180232095678508) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 7969669056758351577100) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 1044939578160955428) (lf 958565) (lf 958565))) (node (node (lf 18143619768341) (lf 1035927978913873974) (lf 18143619768341) (lf 18143619768341)) (node (lf 499757) (lf 9150593966940080570422) (lf 499757) (lf 499757)) (node (lf 6241869901) (lf 8781559983183671934988) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 999917876343980120) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 819740897712504856) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 9150621005030519259220) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 1044919786011836438) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408183) (lf 8781623070961850581072) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 8412535038512355262492) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 999895883427069960) (lf 1695823) (lf 1695823)) (node (lf 129757540335786) (lf 7674593220167616217120) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5435957261) (lf 136347495104523) (lf 5435957261) (lf 5435957261)) (node (lf 1507492) (lf 8486457131592242069548) (lf 1507492) (lf 1507492)) (node (lf 48934106488855) (lf 6125039685380314759180) (lf 48934106488855) (lf 48934106488855)) (node (lf 136356019617974) (lf 127555698212902) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 85232590957989897410068490) (lf 1116994970222805003) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192414) (lf 9150539925943575281722) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832803997) (lf 765696601867108372) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 999906881764573252) (lf 3227925) (lf 3227925))) (node (node (lf 87046200935750735069642768) (lf 1008900880973791256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027382921) (lf 8486529217773582450784) (lf 14027382921) (lf 14027382921)) (node (lf 1876195) (lf 101166882144278) (lf 1876195) (lf 1876195)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 954875276826345496) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 15570698357) (lf 1663051) (lf 1663051)) (node (lf 1062975421309026468) (lf 7674728322658879438870) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 8191327221019652587528) (lf 16040845519) (lf 16040845519)) (node (lf 909359) (lf 7969849211738563002400) (lf 909359) (lf 909359))) (node (node (lf 14161207443) (lf 918828891312324652) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 8043618185729653817398) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900407449987498008) (lf 8781415867995595816972) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 893021) (lf 7674755355251759988778) (lf 893021) (lf 893021))) (node (node (lf 51129505521685) (lf 119852807929867) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235342531) (lf 9150539935839179931724) (lf 15235342531) (lf 15235342531)) (node (lf 123160269275294) (lf 104465416306708) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522845) (lf 130857454469230) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 126450683002904) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 5903633718300100444168) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 7674566195271317061658) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 9059893259) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 8486529180390187106332) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 909804095509004300) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 101166882258980) (lf 811091) (lf 811091))) (node (node (lf 47832446984211) (lf 837769595309211702) (lf 47832446984211) (lf 47832446984211)) (node (lf 11584825526706189451290) (lf 8486457137089800208438) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245066955) (lf 8191210129628363997196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 891820490170613828) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1035951068658057312) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1026937269984608340) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212121) (lf 999907975236206612) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195179) (lf 8191327254005001420868) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 19864518664) (lf 774704903586414620) (lf 19864518664) (lf 19864518664)) (node (lf 112713566560397) (lf 7674566185375712411656) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016101) (lf 882806692369694746) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433739) (lf 116553869885451) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 9150422824656682041388) (lf 1466531) (lf 1466531)) (node (lf 102762974708232082422267924) (lf 6125012663782550487052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147495) (lf 891809494383247398) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233367) (lf 1116992772475125814) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228341815) (lf 7822338323837052616762) (lf 4228341815) (lf 4228341815)) (node (lf 6510321693) (lf 1044957168736649228) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 130857454403694) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 85767678558232) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504854511622) (lf 1026943867054456918) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8302034753247350751392) (lf 7010483406417541988374) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3359035) (lf 1044957173836922968) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1677860873) (lf 3408241) (lf 1677860873) (lf 1677860873)) (node (lf 24741897609229) (lf 7822257242551085383708) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 891813890416492552) (lf 7449747535) (lf 7449747535)) (node (lf 893005) (lf 101166882226208) (lf 893005) (lf 893005))) (node (node (lf 9731940489) (lf 837755296490422283) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 1026915279752052780) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 7453205258689818394636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 8191210143922015158310) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120407060603027) (lf 981896874993221643) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228358177) (lf 1035930175722405946) (lf 4228358177) (lf 4228358177)) (node (lf 53332690034775) (lf 972862187813158932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 972886383511928902) (lf 3211543) (lf 3211543))) (node (node (lf 1008894837821505680) (lf 837769590141796376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564335813) (lf 96766419443724) (lf 14564335813) (lf 14564335813)) (node (lf 15504007363) (lf 936845489583292438) (lf 15504007363) (lf 15504007363)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1026932871938015256) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500821782538) (lf 7231754255613330292744) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13208400242012121219142) (lf 1044946174291296278) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 981870486714236956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448785) (lf 8781650052977196253192) (lf 5436448785) (lf 5436448785)) (node (lf 7449976913) (lf 7969876233336327274528) (lf 7449976913) (lf 7449976913))) (node (node (lf 46730922074131) (lf 981879282806915083) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 9150422830154240180278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 909823891147931660) (lf 16711885013) (lf 16711885013)) (node (lf 2105581) (lf 111063023878218) (lf 2105581) (lf 2105581))) (node (node (lf 51129237020685) (lf 126452897726550) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 8265123241897275113548) (lf 1613893) (lf 1613893)) (node (lf 53332690051153) (lf 118759067680788) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277089) (lf 7674737351848366751806) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1035947767908483096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140421) (lf 7010438362724686807048) (lf 51132727140421) (lf 51132727140421)) (node (lf 135805726941351) (lf 792727003240677402) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253963) (lf 85763786211339) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 7822239236948668891180) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 127552744226828) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 999895885306118180) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 954863182198259723) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155454634) (lf 1035927976699150390) (lf 104466155454634) (lf 104466155454634)) (node (lf 999920078253867210) (lf 7453376395475658784780) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 972886382975057990) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 1035953265466703883) (lf 6375612447) (lf 6375612447)) (node (lf 15369674949) (lf 8412697198885266473044) (lf 15369674949) (lf 15369674949)) (node (lf 141302345490649) (lf 999913472794427412) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326251) (lf 8191291226307494019142) (lf 3326251) (lf 3326251)))) (node (node (node (lf 882795696314450053) (lf 3195235) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 10994520702000933650442) (lf 8486276978811053899804) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323533) (lf 828753600028393480) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960171) (lf 7969903251635556663322) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695879) (lf 123151744958471) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 8265060173910305767468) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 7010456379322219577356) (lf 121510330785989) (lf 121510330785989)) (node (lf 974935) (lf 1071953479478394918) (lf 974935) (lf 974935))) (node (node (lf 48929945329673) (lf 954865384912748602) (lf 48929945329673) (lf 48929945329673)) (node (lf 516143) (lf 8412634134196832010298) (lf 516143) (lf 516143)) (node (lf 15101305051) (lf 96767089754132) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 936853188446388286) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 1035913683047514136) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 1117018059967332438) (lf 15503843527) (lf 15503843527)) (node (lf 1859683) (lf 8191075027137100775446) (lf 1859683) (lf 1859683)) (lf 3522875))) (node (node (node (lf 106507) (lf 3506545) (lf 106507) (lf 106507)) (node (lf 11068532865973856059428) (lf 8412553052910864777244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6375989319) (lf 1071957875511640072) (lf 6375989319) (lf 6375989319)) (node (lf 7315497005) (lf 909823892490108960) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715081) (lf 954848888546885643) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503480342) (lf 8412697176895033917484) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287348821) (lf 8781370831999322030092) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956299961) (lf 7674737338654227218470) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120409073868947) (lf 1035940071326973963) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475328032) (lf 8486484160886587736122) (lf 21475328032) (lf 21475328032)) (node (lf 6510338079) (lf 855771894291628052) (lf 6510338079) (lf 6510338079)) (node (lf 3326231) (lf 936859785516154954) (lf 3326231) (lf 3326231))) (node (node (lf 123156108116112) (lf 981884780365135896) (lf 123156108116112) (lf 123156108116112)) (node (lf 14564237449) (lf 909809595953266710) (lf 14564237449) (lf 14564237449)) (node (lf 1876069) (lf 1071953478404653078) (lf 1876069) (lf 1876069)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 981901273039798296) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 675614712372822024) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608643271) (lf 8191327228716233981974) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 1116978477548617756) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 738667307118788620) (lf 123709085573325) (lf 123709085573325)) (node (lf 24696963152) (lf 8191291205416773091360) (lf 24696963152) (lf 24696963152))) (node (node (lf 83418980732527781374738436) (lf 1008900883859898412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622839) (lf 8265060179407863906358) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 127555161128972) (lf 52232909840411) (lf 52232909840411)) (node (lf 7449862207) (lf 15570763952) (lf 7449862207) (lf 7449862207))) (node (node (lf 121506840682651) (lf 1008926169741606923) (lf 121506840682651) (lf 121506840682651)) (node (lf 11953868503918561476612) (lf 8412724216084984234060) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332689952801) (lf 15570763796) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 7969930293024530235454) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 1117015860944044056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458639373) (lf 1044917586049024008) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266394278) (lf 7674611231267590848538) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647215) (lf 100059182202891) (lf 647215) (lf 647215)) (node (lf 11879694508) (lf 8486322023603420708908) (lf 11879694508) (lf 11879694508)) (node (lf 14698569923) (lf 7010438364923710062604) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 127555698196516) (lf 1859763) (lf 1859763))) (node (node (lf 86871553228934) (lf 1008906381149601846) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 8486484158687564480566) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 8781541968785162420236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 127556906254410) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 1117019160485757030) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 8486511196778003169364) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345490593) (lf 1071978764487606292) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457325) (lf 1044953874362466378) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 7822239228152575868956) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 855780695350951944) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15235375275) (lf 792723705108398112) (lf 15235375275) (lf 15235375275))) (node (node (lf 7600842271574581133446) (lf 125351036649483) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349489316) (lf 954857684774584364) (lf 12349489316) (lf 12349489316)) (node (lf 120960574963908) (lf 7969687071156861091852) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986667575) (lf 909828290939273254) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 1026922976333217803) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 8043735281518988918842) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305045) (lf 972859988789870612) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 1071961177267748926) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777241) (lf 918828887084204056) (lf 53328528777241) (lf 53328528777241)) (node (lf 15637995717) (lf 9150593986731289870426) (lf 15637995717) (lf 15637995717)) (node (lf 6913024067) (lf 828753600967917590) (lf 6913024067) (lf 6913024067)) (lf 3440961))) (node (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 11068532865973856010252) (lf 918820091662532636) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027448519) (lf 7969849198544423469064) (lf 14027448519) (lf 14027448519)) (node (lf 15906676941) (lf 127555161292832) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 981870486713761803) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 8486511174787770613804) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 828755799320117260) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956185273) (lf 8191327237512327004198) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618171440365453450) (lf 116554004594699) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 9150593969139103825978) (lf 5033746499) (lf 5033746499)) (node (lf 6376054815) (lf 999887084514967572) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 999913478834339920) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 918836583665713176) (lf 2886000675) (lf 2886000675)) (node (lf 15638077577) (lf 96767761621024) (lf 15638077577) (lf 15638077577)) (node (lf 13134604253569890156580) (lf 127555698081814) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162443))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 1026922976333217816) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874094915720) (lf 12349472885) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1062977070778040516) (lf 8191210135125922136086) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 9150503880653881835548) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 7674755336560062316552) (lf 16040714443) (lf 16040714443)) (node (lf 7449927759) (lf 127555698163744) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 837764092583575559) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 7527109351664846848054) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769369) (lf 7969759128750899150860) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315055288) (lf 1044939578563608618) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 15944730714125) (lf 1035944469373550603) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 8265096220299510841420) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 936839987327189012) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 1071975470918910040) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 119852807929880) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698504387) (lf 936823494652624904) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288199) (lf 6125039693076896153626) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046286980976582794) (lf 3473791) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 8412724189696705167388) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 855760899175251980) (lf 15101206673) (lf 15101206673)) (node (lf 974947) (lf 8781623044573571514400) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 1116987274648551468) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455804051498) (lf 8043735279319965663286) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287405265141786) (lf 7453340366678639755276) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 972881984928546878) (lf 17249018081) (lf 17249018081))) (node (node (lf 990879889489084556) (lf 1026943869403299936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369543875) (lf 9150621000632472748108) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738600517712) (lf 127556100014100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457321) (lf 1044957172092092478) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 2617548809) (lf 6862963500321660567580) (lf 2617548809) (lf 2617548809)) (node (lf 121510062301387) (lf 792721504474497032) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835916005) (lf 999895884635029530) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 112159246352408) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 8264979109117012951084) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 8191029985643268849676) (lf 51132995510293) (lf 51132995510293)) (node (lf 958549) (lf 7969930278730879074340) (lf 958549) (lf 958549))) (node (node (lf 13745439023113) (lf 1035927976698888203) (lf 13745439023113) (lf 13745439023113)) (node (lf 499741) (lf 8486529194683838267446) (lf 499741) (lf 499741)) (node (lf 6241869853) (lf 8781587004781436207116) (lf 6241869853) (lf 6241869853)) (node (lf 3260681) (lf 127557845778520) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 837755296490422296) (lf 12819112095) (lf 12819112095)) (node (lf 56630687883331) (lf 1026940568519524438) (lf 56630687883331) (lf 56630687883331)) (node (lf 141302345441441) (lf 6125039690877872898070) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424567) (lf 1044957173300052048) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 8486322014807327686684) (lf 12550758563) (lf 12550758563)) (node (lf 5436465227) (lf 127555161096200) (lf 5436465227) (lf 5436465227)) (node (lf 130857051963562) (lf 8191102054232423186464) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 2214731785) (lf 136348770959384) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 9150539918246993887276) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 6272613637970259607564) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 1071957877524906022) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1116994971498381370) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844126878) (lf 981886979388653626) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832738461) (lf 891797393312530452) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 127556503666756) (lf 3277077) (lf 3277077))) (node (node (lf 123705863954589) (lf 1026915279751708696) (lf 123705863954589) (lf 123705863954589)) (node (lf 15638143175) (lf 9150612004428334268512) (lf 15638143175) (lf 15638143175)) (node (lf 15369789635) (lf 855780696290476054) (lf 15369789635) (lf 15369789635)) (lf 3178821)))) (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 112155958018072) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 104465953628222) (lf 50033081294923) (lf 50033081294923)) (node (lf 1062977070777794724) (lf 7969885235038023893014) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 81000834017453136398098442) (lf 3219847) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 8412670146501176623132) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1044953869933281288) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 8191210140623480274976) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 954857684640038923) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 8264979114614571089974) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900407449987481624) (lf 101166882062348) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 892989) (lf 7969903260431649685546) (lf 892989) (lf 892989))) (node (node (lf 33537319477261) (lf 123154362794070) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161633475) (lf 1008918473160179788) (lf 14161633475) (lf 14161633475)) (node (lf 122610177917086) (lf 107763951239188) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178785) (lf 7674728344649111994430) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 6912532515) (lf 136347495612440) (lf 6912532515) (lf 6912532515)) (node (lf 44535388921869) (lf 6124994647185017716744) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526567) (lf 7969714100451206758426) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 123154362793995) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 9150611967044938924060) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 936825693675880460) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 855780697230000164) (lf 811059) (lf 811059))) (node (node (lf 47832447049751) (lf 837769590141796363) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834533905444192282) (lf 9150539923744552026166) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066907) (lf 1044939576550342668) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 127556503601220) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 1035951066443415563) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 1035944469373567060) (lf 14295867589) (lf 14295867589)) (node (lf 123710025212113) (lf 127556636950548) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244331) (lf 1044946177512521798) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 8043555121041219354652) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 7969714090555602108424) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355080093924) (lf 936849887898239002) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695883) (lf 9060401176) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 7822338316140471222316) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 6272586616372495335436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 972874287676063782) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346057) (lf 918836583665713163) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341807) (lf 918836584336949306) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 8781650055176219508748) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 882809992917844030) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 981870486713761816) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1035951066443415638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9445746397716005191840) (lf 7305631311597431685142) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391803) (lf 1071984269159415896) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964965) (lf 837755298369716252) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 972878683709308936) (lf 5302214727) (lf 5302214727)) (node (lf 892973) (lf 855780696961564704) (lf 892973) (lf 892973))) (node (node (lf 10805715085) (lf 837755301926486044) (lf 10805715085) (lf 10805715085)) (node (lf 11437260579116744491030) (lf 1035922479141011500) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511405016791359471638) (lf 7674566187574735667212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307144792) (lf 1044939578295173158) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 120409073885339) (lf 1008918473160097803) (lf 120409073885339) (lf 120409073885339)) (node (lf 21475344444) (lf 1116994970223034426) (lf 21475344444) (lf 21475344444)) (node (lf 6510338139) (lf 747685501624123412) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 999907981276201030) (lf 3227927) (lf 3227927))) (node (node (lf 123156108132508) (lf 918834384642424856) (lf 123156108132508) (lf 123156108132508)) (node (lf 15638077637) (lf 1071933684980760588) (lf 15638077637) (lf 15638077637)) (node (lf 15504007331) (lf 972874286602321942) (lf 15504007331) (lf 15504007331)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1035940071326973976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 7453115184498247565320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13208400242012121219110) (lf 7969930271034297679894) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 1008892084881113116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223377) (lf 675616911396077580) (lf 6510223377) (lf 6510223377)) (node (lf 202317522370640) (lf 8191237162221244547104) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 46731190542357) (lf 981879286095626284) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 7822338321638029361206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 936845488912203788) (lf 16711950553) (lf 16711950553)) (node (lf 2105565) (lf 114361558761552) (lf 2105565) (lf 2105565))) (node (node (lf 85837127663781805736280076) (lf 126450683002891) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042021443) (lf 8412697194487219961932) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690051105) (lf 15570698260) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326241) (lf 7969885257028256448574) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 1117012562409111576) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 7674521149379438624776) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 7010528444612839030810) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385035) (lf 94567060045848) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1071933684510261260) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 127555161325604) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 100064618528822) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155454618) (lf 1116992771199778870) (lf 104466155454618) (lf 104466155454618)) (node (lf 999920078253867162) (lf 7674737324360576057356) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 999907980739330118) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 1117018060974129252) (lf 2080595991) (lf 2080595991)) (node (lf 14295801989) (lf 8486484175180238897236) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179297) (lf 127557308121108) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375405) (lf 1044949476047454278) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 9150359765465805717532) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 7969741112153366380552) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906463915) (lf 1044949473094664218) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433759) (lf 123154362794008) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 8412634126500250615852) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573217476) (lf 7305604284502109274124) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974903) (lf 855785095410728998) (lf 974903) (lf 974903))) (node (node (lf 48930482233353) (lf 102260353220619) (lf 48930482233353) (lf 48930482233353)) (node (lf 516127) (lf 8486421110491804434490) (lf 516127) (lf 516127)) (node (lf 14832853205) (lf 101165136265236) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 972881985465417790) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1116978477548142616) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 1117019159478976598) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6913040483) (lf 1044923084546768918) (lf 6913040483) (lf 6913040483)) (lf 3350935))) (node (node (node (lf 221195) (lf 3539313) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 8486340029205837201436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 7231979435594699227144) (lf 7449731143) (lf 7449731143)) (node (lf 1941733) (lf 936845490254381088) (lf 1941733) (lf 1941733))) (node (node (lf 11879456905) (lf 954848892238331932) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091763) (lf 8486484153190006341676) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882133) (lf 828753600296828940) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 7969930279830390702118) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6862900449933387776138) (lf 1117004865827602443) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 9150566947541339553850) (lf 1597507) (lf 1597507)) (node (lf 6376087639) (lf 891800691847462932) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 999910180299456586) (lf 3424537) (lf 3424537))) (node (node (lf 1335331) (lf 1008906378532012056) (lf 1335331) (lf 1335331)) (node (lf 15637979273) (lf 765696606900404250) (lf 15637979273) (lf 15637979273)) (node (lf 59930162274341) (lf 855785094336987158) (lf 59930162274341) (lf 59930162274341)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 1008922871206674456) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980291) (lf 720650709317615624) (lf 13758980291) (lf 13758980291)) (node (lf 128108608643239) (lf 1044953870872805398) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 8265123215508996046876) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 747674506507747340) (lf 15101206735) (lf 15101206735)) (node (lf 24696946768) (lf 1044949473497317408) (lf 24696946768) (lf 24696946768))) (node (node (lf 10182981044251920580612) (lf 1026915279751708683) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16644513974) (lf 8412634131997808754742) (lf 16644513974) (lf 16644513974)) (node (lf 12765570287955625001034) (lf 882806691430170636) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 210014640652382) (lf 130854233178222) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506572230797) (lf 1026940568519524363) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940561512599404548) (lf 8486511192379956658252) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332555800657) (lf 882809985133166612) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260711) (lf 8191291221909447508030) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1035953265466703896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 6272586614173472079880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8781695141208057757862) (lf 7969759136447480545306) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723245044590002182) (lf 102258473893895) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 9150404810258172526636) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 7231799293808627335180) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1071957877390688292) (lf 1728691) (lf 1728691))) (node (node (lf 100065692762246) (lf 1008906378532012043) (lf 100065692762246) (lf 100065692762246)) (node (lf 499771) (lf 9150566945342316298294) (lf 499771) (lf 499771)) (node (lf 1810525) (lf 7969903243938975268876) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 972891880533196880) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 1117019159478976523) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 9150593983432754987092) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961569) (lf 5903651740395191353366) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506477) (lf 8781650089261079969866) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 819740899860201500) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 891809492369981448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857723248842) (lf 792724804620042272) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187857) (lf 126452897726488) (lf 1187857) (lf 1187857)) (node (lf 1507506) (lf 8043735273822407524396) (lf 1507506) (lf 1507506)) (node (lf 120960776315076) (lf 8191048000041778364428) (lf 120960776315076) (lf 120960776315076)) (node (lf 16712130791) (lf 936849888703545382) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 1035930175722176523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 8265096210403906191418) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 999881586956746772) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 891820490707484740) (lf 3326223) (lf 3326223))) (node (node (lf 6509830173) (lf 954857684640038936) (lf 6509830173) (lf 6509830173)) (node (lf 13356277897) (lf 8486529214475047567450) (lf 13356277897) (lf 13356277897)) (node (lf 6913024035) (lf 7969741119849947774998) (lf 6913024035) (lf 6913024035)) (lf 3473729))) (node (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8043699236229295472668) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 8191210127429340741640) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 855785095008075808) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 1008892084880637963) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 7010528436916257636364) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956054201) (lf 1044957170481479718) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8043618172539877081226) (lf 981901273039798283) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644359235) (lf 8486529196882861523002) (lf 6644359235) (lf 6644359235)) (node (lf 105784551419033653416149022) (lf 127554086502420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 127557308973136) (lf 3277083) (lf 3277083))) (node (node (lf 3422871587) (lf 954865381221548056) (lf 3422871587) (lf 3422871587)) (node (lf 15638143113) (lf 909815093511405600) (lf 15638143113) (lf 15638143113)) (node (lf 107598678076771388835266596) (lf 1071957876451164182) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p40479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xab4160515b82361d9e4348766a2b301e486e51578192455606d82c0a2a71fc43a0473580b201ec39a913ca2a31dec3f9514f86fa105a8a6c6c306c9452e07f91488fff223c3ff514981020a9c06e50bd81f607b23fac0c903e51d6605f90bd02651d5605f87550eb2223443e87410fea01bc00383c8a28f03c48a2c065055203728a1c0c901b60afa8a0c8a30e3d44fe06482c0a27b119c02c837d079544ee02c83caa2730ae41b3475f8ebe02fa89bc42b093144d602c814b026544ce062913181ae0aea897c745102121ee3aa80be8f43225443d86b28ea31d443d0512d86a62c2a895c5910b0944a606280d70581449e13582baa15f1dbc3be4843802e02fc857872c8f67210c3d9512580c6074c09e47eb90fa1faa3fdc7d70ff5448e07882c0a1a3434405f47578eae02fa858c325017e42c40af512180760164073818300de447e3b1811aa23b44041ba50b7840a42da88dc7450e9d44662a084b30ada148284dc0652135445e0e690aca22b43e412487a7110d444e07d9102a1f31b0c87c5111868a0dd2887c33f221b0d441b7510b91461f3e44a87cea2131dbc3c947b190d21ec2883c8130fae1d4a882c7b30ea3210c3a8510385520b0286ac07d01e20a2486a510191061f7287fc21905c543f637590fb8e26220444a88928f4f21cc3d3509f817e427c03746ed8d8612bc28285430dd91cee39d881ca1370aa484d50f98d961baa87bc8a3106322544185087a1de1f363e688a1210d220e44288828ebb1d7405f50f5904621444544817912a205a83bc36f20ee1f32879c6d50ae21c8a878c1cd06d543be163835b065143b611582e28ec71d8c4478742a1d7120406e50e9891a162a873c1cd06cd433e07690cea14b018c0e890a4a1cb03d40f547ad84a602fc85787ac8f5722343d550e383fa184c11a479d90fa1e72870c1d105fe050286fc7930e8b21f43a2414180c60502038c0ed00e1437602d80bf217a04e286dc8a10f99436607e85c503e51d36447874ca00f1c8c44fc713200e227a86bcfeb10ad435602780a0a1a7223c3d650d18eaa22343a550cf80fa012405047358ff602fc39a875ea19b1d6405f50cb86f202fc1e58759219321f43fa50c78f42210c3fc50c586fa13a41e750c3820e42ea860c083217f11ec06e50bba17602fa3b7c87d0edd42f63b7887d0eb142ee3ad903b02611dae446876aa17302fc84fd09f0e8142de15a806505fa08f285ac1b702611e6644687988ef7223c3bd5095818a4252859c4850b1d1fc644687f0a1631dec857c88f0ead42b61558366a1571e3c0f2417b80fe05ea3cfc1c706cd1dc63b888690f3d42a63c890a7911e1d8a399c7330f41429617f813aa14703c415f50a18f4202fc399875c82ff01fc084817ea13f22343aa509d80ca0ad484dc2050479426645388718d321ce639c8870a12f0d2c8495095818e0d9a849c6cb0e423fb4374509181ea01c27f7c07f02fd0d963658fee86c70d9406b83628f970ebc2b184d68e7b1cf43e54211841e0844360508f845a0bc2846c5152117192c38146ed89962074376873b8e762222844c54d03ba16a2843c7d906e1421604a84628e7f21fc39f889f21071b2c391473791061cdc3ee836ea1030b2416f507f83aa41ac1b3507d8dc20c74383507b83c6279a83cd02f006941de39f87d8a0eb1f6439f889f20e141ce103804f045541c636b8722a0df0dc438885a8a0db1f643e1c8a10f8541ae06d858ca0d3205c44a8848a0cf156438d506582520bca3c3c7871033221440c482f905e22843c15063821e1b02830c83710a21f4a82fc8a1105d417607d82baa0b71cdc3e382f2903f228440f50598ace02540f481a6a0af1b7427e9055825213b2829c2b104d107860f08374a0a3158c33e83bb08b1413e28987270e05413633c855908421162825c71f0d2e412644f88a110d5411e37485a71106221442550458c0e1c6426b50438dae0d4c17842098412081c19d504180c203dc03845c98712172281fc0c50192162a000c007000a000423484e5079204cc81ec7f7207721a43b850398c3a189c360503785960b7281ac0cf01aa00d2819c6c50c0240c6389885b110a225a817c20904161b02816c0670e061b7c1eb502b81ea07140f54db9891a03726d6c55f08bd357e6dc8d5f09ca36b2814c1c90b0d409e36f8708a04b03d40e281eca04703d4810c06100e120ee446883aa03f157c23141f5818603440f841ef83ea03140f7501d8a2e1c2a80dc6810e35406607d82c0a02f12643f8888d1019405615686928b93020c24184288b8317242e0871a8b5f16e42d7871a8b1307240f5444581060e0c22245858b1203642c25013839216ec23f858a888b111423d8428a0231c4c1b78893112a1f6a807c229044200d2806c6812017159c38d50098a3e1c4c417900791422242802c20d04d1400e36186eb0bf640064408859912a21627ffc5450cea3ff613a8ffb8e261ef443988989ff31a042af871a9fef026c38b81e903553fd608881a49fe7127c25380dc9fe31b0c36586450d063fbe37587211fdb21fc7f5c8a1113d3fa636186cf09fe1bb27f3c11102f13f9636186d10dd93f8e25c84bb00693f86337869e9fbf0b1c1a68fdd867e0c9a7edc20d055e09127ecc5410ada3f5e259851e887f19b42a5843e9fab19bc13a4fd384660922374c6c30dd1) (ReplayFast.packedGroup 6 0x497603b807b0a7e15542ae89a12482261a92dc34b06e1496612f8660a4af10844d052558ab2491c4ba5253906e149287dd0fb0dd1494612f8334a49f097c926c2cb0669491e03d8075248d492e33c8974a493086c13d524789261102922c07700ea0d1c0ef8196a487446441988830dd149062578524a1e30ac419990f0a47f01ec23987fca47b01f407780dca477156429d523980a2028a91bc0e901c2345a91ac05b09d2223481e8138a467010402d80e3246221f43b5874aa4630624044522f8bd6197a916c561035548ae01f83cb2453454c03752278092028a912c1cb021205da911c68108c117462978fe68b9b174438b85cca38f02248e381e4a44306f41768130a43f08ac16682dea1a30a6c0fe90d0a43b039402184370119470633b91c0a43705dc0bd81110a6948660e381f2a42f07542c6521581fe0afa8c4c5f3231118ce23f858c8c5b18b431986c0a427146c2c7521181ae4802907c07d035148362b2871aa41701c40d1438d871a0e2c36050b180f20a74858520985564802903c5c105820b0c06d809f095111561468454a40b12bc28f520385920b72900c0ff058147fe24483d6a3fb11ac3fe51fb8b7607ca8fcc039086e01bc88dd11b011547de0e98142a3eb19e433251f3a0da0dba8f8d0a523df007481050ab8ed642aa8f6c01b204147ae2f28606a3d3150439851e7855a0afa8b8c06322e1479606b81eaa3c70aac80c51e1853e43328efc0fb03d6477606b9018a3b70c9414e87790f56476c0088254a3b70c940dc815ea3b30d9c1b491d785a20cea8eac2190529474e15582c0a3a30aac0ea91649b7307546dc51cf8d2647362f58664a397169424c51c986f20f228e3c74d0f2147162a78712a38712348d04db9857236e28e0c5e50cc946fe2f58640a37b437c0f251bb8ef205828d4d1a9023546e63a2806ea36f10dc04551b58b4a07928d9c2db0d8146c60998017a076005a8d7c28f0e3546b686d8878a35740bc11551098b36138c0f29109026546a63b58760a34f13a409c51a58ffa42aa8d1c4c50239468615c8692a15f04cc857816087030e041eb519f85960cea8cec61107ad466e0259020a3330de41e551978b8207ca8cac47d07ad115622a80a4a32719ec14851918fc61c4a8c7c1c703d545d63358850a2cf19e438d514fa06217fa89dc1d1028144d61908360a2430224882c74f0eca046a871c0f308a60292868c089220a094a863c713218b1f8c1b84385870e0e1436048a1809e0a3c22b80a4913b0ae41b4489b9126213c2d343198cde09ea188c3110d720c6244cd0c70795225e03a90d08e6b11bc39a489581d21262448c07b229d223e02f90e2911b11c48624885820a448243ec1b122e921ee033916690e706c489a486988d244ea037c05900dd17f636285fc8bff1b142ff415f80ee057a046c0750119024603a809084a701e4129416180ee05820b2c07702c90f2e02f83ca811301d4044441380f6104a1e4c05f07910f3e02f83ce879b017c1e6416380ee058a11ac05d046904e602d81388267016c099413580b604d209bc05b026d04c602d8130882301ec208441580f61052045c0750115023e03a808e887f124c21f44cd8d8e1332268c6c709a1133e36384ce89971b1c265425580f2095220bc07b082d1bae36186ea8ddf1b0c37744c98d8e1322433c3451fa9180636286008bf31b142fc45fb8d8a17ea432c88510c9208644288208f8f22143e347a5910a1e923bbc8850eed216e442885a90a322544484807912a201a3dcc8950f711e1644a87848e5f21f4397482990fa20a23b2c87d0ec91ff6446887a8e57223439547e5911a1ff23f1c7e50fc51f563f287d48f831f943e047a98fca1ea23c6c7e50f19213e428884e906f214441b482390a2208a40ec8511039202e428880a8f1721443c5486390e6219a404c87310112176439885c8d67228435948459142218a3ebc7d7108920b63eb882c90271f5c40947ef8fae1fba420c869108120ae434882a8f2b21a43ca45e1911e1782396c88f0e591fa644787e88e272274389489391361c4a448c8930e2521e6448871290ab22643894731912e1c4a359c8790d65178642a85e0802f1cc400b472f8e5e005a396c72d002d1cae3958016a16b041c02d90b4a31706bc8c550e5838e4392846c6df2119414e04090528853020c21440a980fa02a2052c07d014908f6032823c848b0194122424180ca090211fc065047d090e032824284d302041345005810240120a1c0630285028e03e80a2814301f405040a780fa029a09ec06302793f9e03f8fe682f301fc0bc417780fe05da0bec07f02f93f6e0328fdaa123018c848518d82ae079209fc063027d462e03b81050306057a8c4c5f10069461e394871a8f7b21cc3de51858d020a4209dc063038a04ea848c0492121460e3408458a30317140f745bf8b7e171c38d517f839216dc0f643d780ce0f5a8bec1c90b1d1ec633d82928eff1ec43bf517b86a22c328bccaf322ef15c457448038fae200a3bcc88d0ef145d60818145026145ce03f81cf22c945c60e280dca2df0814115475b818a03242c740bf8eb602fa038c04900c201c28b6c04b204545ae0259040a2d30124820516781fe11f406e516581fe11fc06e50d1a1a202328b0c35314b104ee8b0813aa2c7018c09e9161803a42428afc0fb22bb)) (q (ReplayFast.packedGroup 6 0x1dc03d8075101620dc920898724da1f2c26b8975072a151422152db865a26fc21f89af24e71584957495f887e26bc2b0832d137e1c9c939443f97f6268419689bf00ee01ec2a08523106a2024961895f136a19342f28607072a0ec421f8974a58719a4961495f8cd64b6c4c386c700f601dc5fd89a10a82148c41a880920be251c03a807910f20cfc1a2924712be24944ba825f013e23842818d06a5b701ec03b8bfb1342150429188351012251c2b292daa5bf0cb44df8677076a193496ec4d70d76181a96dc07b00ea137c95c8395075e26d44ba86710885251e5fd89a109e60cb44df807700f64b6c4d7851311c2265c4c386d5095a15dc9208833106e208445484ed0e46048c094834b06a2251c4af86e105a20c7418a52db89e601dc03d85410ade148c41888490b52078c47052d9896e1f2a953c25f199d492e15883689c7712dc26b4bfb865a26fc5fd8e3b135e15244c3851524d538ee5fd855b065a26fc393929b0e36261c2a7924a97f7156c03b80791c761c6c5fd81a9035605bc0eb895f0f9b0cfc1a887cd065538ee3348e3b254e26bc961d24724954a9e71d8669065a26fc03d80750cee19e44da897508860e644c3929b8a2e49aa71dc669101219dc4da867b0d8a4b0c4924bfb8ab60cb44df807700f21c9c4d78e3b124a027c4ba866d248e201486d8bfb02de257c94cc33f253138ee19689bf0e4e26bc03a80790cde0d1413c87b70f82417c38986c50d8e26d4953898697f701dc03d807917f6108433c853b0a7238ec35d865f056612343494bfb8b2201dc03d807512ea19b4249844110164a6c4498bfb17f211ec96bc0f309514a6e94d833f254a257a96ac67f0e354b4e33d871aa5a32154967c7390d3d4b3607980a4a5971bf438d52c98e061ad430452c78d7a1832962c81d11254b0e1a28854a55f1c9c38d529d8cf6224c94dc34512494a4608b88e0a50b15bc2a085a8a4d7155c25b84d8865b0cb492ac88121f122c60b7919e865b20c440388b1136a01dc03d866b065a14fc92e89af24aa4a12196c831100e01ec19689af24d6261c93684dd072a10fc1d78974a4d722c44da866b1062201c36586c300ee01ec2a485012482214492386e913420d144ba88890842249433c884f25060e54826926b091e24042d385ab0ad6062c9488534a507205c42c85f90d5a1322196c8b1136a19ac403807b00ea0cb44ba9283130e4a262a7839908854a0e418926d0a221362196c8b1136a19ac418885900ee01ec33c832d130e49b426e83950bf2265c2ea86ad24c6268421086650cbe14d415985810d2549b603b807b095612dc4d0899724c715dc293432d8cf220c403b807b2482268421092af116226d4365807b106201dc92089a1132e13dc374887f1fd612b433588170f9e216403c84c90bf21c442a885d50d5e240432f832d0d06257c94e87209163498c440887f0f721f3c40b88311fd649b44d7925d0cee4a6c4ba88b12586268494189870bca4ad421084ab2382197c4cb82b30d2613dc24084c9072a4132941d28325114b0e03b807b248214944c384ab251149ce33b871a916319dc92e88b10e35495e25b84dc91631c4403b807925862494458929912bd22c6458807300ee01d403c927304be24048e0854724ad4b0e386871100ea01e413c529ba4c6220433b883124da26bc92e87cf25861c442a285530a9e26844808987096e4a6c26c895f02de1c6c2e381a4a587498c44186c30cda1cc41a2833f2586249295dc22505c549b693188811062201c953898724da25d43368549248d49b695d839500f6498c440883100ee4a9c4c392411342152433b85011112213c2ac926d068a2494935890106864b0e4af92c1844a4af616582e2a4d7027c935526da4c6220441892a7130e1524361885124da19bc492526d80f6498c440883100ee4a9c4c39241134215642a486771112213c40b87cf0f0a01e49608901013e4af4936895f0d620cb2960c549257f01dc03a928d032d4aee03d9263110220c403b92a7130e49044d085490cee140443f8feb102e132425592bb256a25d295ec559013e05bc0d452b58ab21b2c2f284210a6a4ad432f52bba4c62204403807b087d4ade1128608a54f01dc03d92a72506148c4d08557076a1372953c53f0a82152c4d08975096e4a261dd84dca4c7498c4d786cb25121ba2931d2b724c64a9c95cc3b509bd498e3659262a56f1574953c987254e1bba95ac683256715ac38f52b191021bba957c39509424132956c3bb0c194aae44190f8a5530d1c48052a78a0a2382952c2cb2547097c19d52a18ad614da94fc5e50cbd4a761a5816f066e0b441a98946a53701dc03c929986a20caa94bc34b066d4a562ac84210a694a2e2ad928aa5271e2c44952918956132c4cb88170ae24a3e42485a6a51b0774470528b82de14da944c50711c141161da9044a50f17a401a52859342148e2b78522a50701dc03d84ab096e14944d0528191121ba293fc819099549f61588366a4f71fa4407527991021ba293bc1e30b5549d6249866d088149ce2f2809f0e2a097c3328295199e107c113821f02d600d2938c5e90bce00d2922c54d248949be24785a6a4db1404264839524d706ac23181d7091e16aa934c4b70a6949062a19240a4cf44041b8526583d2079c06e526389e61ba2930c54522ce25d292fc6690e35) (q (ReplayFast.packedGroup 6 0x30ca9e5c0631ae601846244d739ae6052c0a88d569ae735cc0a38dcaa78f08d43b881389fa330dc0a28c269f770354068858c9c47034406181f29927034406a858d2796018c71180d101aa16349e393cb00c2324c06880c3029607cc7544eff9dfe3eec3098fd0a7971c041fc8f7c9edf3dbc3098f8aa793261c42353c7a78e4f2445d80d501a603441b483530b1a3d629e4c0d301a2019403183110dc20c5c1688366a78f235c27993c7063a22ea9e3c35320e222a442785a70e224f161a9907127870dbc9e0c7e311554efe2ad816f03494ef60f1893ca777052c0a88d5aa773078c4c753b78466237a9dac0d301860b029d9c27f05754ec62ad871a9303232c0f18980a75f091c75652c78cfe089496382dca75b019403182c9062d4eae2f18640a753408400f823ca74f1d1c3fb83c9000e01ba9d2c65b0cba18ea9d1c6bb0d7e085a9d0c2d1066d4e7e0e5813ca73b156c0d5539b8042009c01680331fc6136a9ccc467085a10441ce93978fd620029cac5eb0ccd1fd606c87f4a7271a3c9c8c5eb0c754e3e226938d870610a2297c52f1fdd4e2e108823ca713028480580a4a70f14740b25385836e041c09c538387221b029c0c5310b914dfe14d8234a15f06dc0838183028a42ba9bed2670ddd206640c87dca6f7019411f802b01b94de6440937790b217e2417c82f032d4656203919508154dd60e392daa6e7108423053598bc64d629b8c80b10bd4dbe38b87150836117a9b6c2cf05c54dae2a0856f0a3d4da6340809f05254d9e1d383b900694d963398345043609f29b1c05101514736041808123994d8634186990bf64d7e42d886e902b20549aec81f09d94d6e2a8811726554d663248606a6af182435e82dca6ab086c30051cf8106020433180cf019a020c04091ce9987020c03f855b0a7132fe9aa8cc3085a32fa9aac42f086638329a9c6bf05bd4b7e96f85a8802f005c43e53518942174a9a2c08300fa19e49a2534f903a13229a6c56708bd25ce33a8972a6971a4c33353498d061c829a3c54721f94d16250845ea687020c0408671238224829a0c6cb21f94cfe03e8081263f19fc98f533d8a22135a99dc8810dd54ce603e807f0aca06a287dc4f721f547b606091ec86cb1b0c1ad8364a66f033c065808300fe163429c53358da243f636190fca6671cc4998c8830ddd25ce04180810ce625ca997c4af09954cb6041807f0aae4ca2832c6dd20c94cae25684f909954ca625b853a85e7048c17953278c361b02438c87110a94c9642a885d0bf14c8e1499321819a0304160531f844a0a5239ec2f30e7a1baa98ed1cf0cc5227e44f87208d37215439c869a92e747044b9531b8d7a0b8a98cc6d12631416e82d88a4a6330bcc374873d8e7a222a98bc56f0a414c5639d84caa62700a40658142a62306240c18cdaa4ff49fc39852c5a58a1322678c18719e14c3e157820d047d4c361549308842b0144052421384260854360530b906221242d45309840a08fa983c5b70b194c1607f84a8a60701740fc872a9f5b041c3ac4e9780f611c43fe4e959d2a16642d28e969d2b3eb42ce8e94a60303c414080a4a5ff1b4c39052fd81f6071c06e52fb81f64be60e480dca5ef0a9c13f92f5840e09a2979c66b12bd400630090010dd54bc6217842d19514bbe1a29010a5db1a64975c739110d48a691483c8a5d332c40a78c96a5cf45b417152e5a1ee148217ac6670cf210a2177c2ef0d560bd2971c51d0821057e0db810702bd4b861558368a5bf213c44951a3808a468a96dc08105620372961c5c9257f19e433052a98ab606a294ec4c50a111d8e262806f0ec60472948c10f1fdd1d6602d8758a51b014c01a526d8bda497637186c09fdb072c084814297f70ccc82949bf8696093c19a428d851a0b0e07880a4857b0b0c06382bc851f0a3c17149b586b63f947f68722935f159c04f81aa9343123480a49978d0a1a624c3cfeb0e3d25d61a38a6c92bf175c2fd4857895a13d426548458c2e211442b49478ae243cc492c5a91203213c45448e182a231f2220c7270aba1c6a21fc55d09ad0cb619689bf11c2257c21f8727124a26ba21fc8e108822fec3c58075087e240403b819703ae20dc4a38925135e49742e984a12551251e5fd878b00ea10fc4808077032e06644a3928d135d1106470883710161e2c5fd843f120201dc03d8075032e075c4c38925135e49742e9848f094211044ba49258f1624924c3cbfb11c21e2c03a843f120201dc0cc807b106e202c4a389af2586148c92389a120ce25d24a3c43f12020cb44df85132522261a470cbfb11c2261c363894712be224a4a3c947132e19ac33689b512ea17941d88606932f0cb44df864d24d924965fd843f257e2402470cbfb087e240419689bf00ee01d4492870f253a13cc28989af132e23842b881dd2112065c3c28848a53b249494e8563255319b44ba529da5be49b633589b4a4c30ebc26f492597f6257c44989470f7e24925fdc43f12020cb44df85510aa615342a3898712ea26bc4d0851325b124964af807500f21b144da85e517f60864112827b12492fee19689bf0c9a18224afc43f2551251e21f89010cd219dc33c89b512ea1b142a988930cf60d24492443f928e4b6c334895f136a1b1421f89af0ac20cb44df872717f62684930929c928f4b6c334843f135e15844a38bfb1342) (ReplayFast.packedGroup 6 0x38be3678e2ea81b19eca0653dd80ba4f729d4c2a927514e1e0dd9386a6e715649b951b781ca46da97ec2ab25f94c1e0e49306a463010491852638966498a291c5410a45491e3369246a3f303948fc546188e6105aa2fc46f1121223e14f888e911b017c446488582a2221299ec55d267951562ad9454a88f155ca235437841e50daa0dc0532835504e2339412985f073c61753f1839e4fc29edc04127b526562b38994a68b157c9a2545d838a04f29cfc109273d516e1a99070a8b3075444e48578a92215a22ac0f308a947c607b91f090fb016c43e501d8e4e407294fc677253d14be0e7852ea813187ca0453438cea4d0a2e8c1cf0ba140161579004a8af15042a5896ca8ab05bc29c545382de514629b86bf0675513e246944d85660372a25c4930b4d512639d8fe8a88f05bca0b5445840a08f2a21cffb04f151062898706a87f144425b843ea87b1ee413c543b843619cc4af54398552090a08fc4c5023d1d563aa8003001e48a2a1bc2f9048150d61028240a86719ac2fc54318bca19dc30442f585ea1982a17c69f25d61bbaa16c683283d50ae1658336a85303cc053537f83fa4dfa4bac33f12e933c62a18cf09c5f13dc25684ee99e315442a78a7e99bb33746788e2ea84f157426c4a1d943a151c4e554258dc6178c31d542381ee0b02a10cbc507322e9aa0fc66b0c0250769af86988a5f0444297522781da489aa0dc27f0c0a5066103822aa82f12dc29b54158bde00d2359c6cb0d65504e1bd842d0821504619d836aa7c304442998feea14b4f847664c2f890a30ba1c8c10921490c3e33c85f1083e197a108c08300c60c3c18482110d820e4401a540f83a20da2a06c25f0521502e3428721114a1f1c43282f10d5e185a422c5d725e61a1442254098d6a1aec10882a9047d501e02880a0a4f710dc02180e508d20de493d91c90fe643243f48811073a140c24c527b886e010c07284f909fa0e7493d8498a80b13e427e84ff177d500e33885f8a6f31b342eb93790dd54dde2eb9377109150063389002a7ff159c0d553fd8ac613729fdc19b01454fe62a184af09914fde3358600a7eb16cc9f9c51b0b0d4fc62988178a7df13043604cdd8312060c66e53ed909e1f829f5c67d20154fa635b86bf06354f9e2db81f2a7cb0b9c1b453e3837e13a4099522182064882940c55908bd208e36784eb10464a029f0c2471d614f6e0c493daa7bf0a0c05053dd80f207f439653db81c6022a9ecc6bb09b94f4e06a80d30d254f462f18606a79f1ce43f186990e1e0dba9e5c68506a64bfa9dec6cf0dd14e86274898e990f1cfc87c4c19990e10cc60c532f82de4e824c3c543265d1ace374898710fd080610081ff0d654ee627288cea47f1fdc864903b219a002c0994fbb8bc618227d6d23f0e8138ae3ff879a8c87175c2fc463f8c861ad431f4ceb9f5a38ac0c38cea9f5b06240c18cd69bab1a0c649c6cb0e3d30ee210865e985f14c42c549958d02027c231498186a2420a499c56509b920560db8fac8dbb155c38d44cd985e1b749d684cd0e02034c06180650c960b049db8eca8dbb4eb406880c303e630bc266870101a6192c16086dd277a39b236ec0d1018607cc03280630dba4ee40f1812927a2377236ec06500c639846e581291329133661785150dba4f2c40a81291876051c0a58c2f09e6324c247806700c210141ca8981099a4eb449944cd895a1334628c817109225ea4c0d3ad127925ee2a485a8902b30ec9e586dd028e052c61784f31926123c0338061131e1454202897b072a15242d4906909a11b7661d80d101864f2c0f98c2f09e6324c247806700c2375462881510a2a10144c0839527721b7425688150999314606a80d100c631426eac0d101864f2c0f980d500c64f3c628c58d1ba930ee628806300c2034406a858d187531469e58c510252263c7dd93d298a3034406181f301aa01849ec858d18a14f669e593cfa75a4ef29e5cc2f09e6324c247806700c2235c28a8405119e232c1ca84ad0a92132440d885d00ce01842478405072a034c061806527960ec446d82c10cd63b4c63382470c014f2e24988c6a6ab00fc037839f0fd21d0a6e3c67326a932360318061279530be7dd93ad01a2030c0f98c8d185e01940318e1d1dfa3a8c0a58fcd0c964eda646cc2f00c23eec6464c45895a1322617cc2f188a324c9d6848f00ce01849e793d9029e371c9db53ad8dc20c749d653d981a2030c0f980d300c60b046e453cf8b4a055c46b4c45985e324c24780d10186019c0318061279e0c740f98c45185a16949e88dc78c961022622cc9301a2030c03081f3188a235c2d28fbb18a1311606880c303e6034c030814d0582311a617cc9301a2030c032806300c207cc9ec8dc7185e05346224dc780ca018c0a781571b8d4f6606180d3058203440f9806511ae169472f522b86f248aa9eac24718c5324e7dd8c929f6b30c40a48c209927324c7da8fc101a648047a24fb580c63ed49ea8e18a7af1fa41ce53d580c6034c9008df0a7a324f411989aca76f4edc45d4fb580ce4f442728fb500ce034c9008f36a7a3263c9e888cf27a70344061806103c607cc62853d1931e4f4446780d10186018c0f181f31ba94f46649898f01a2030c0f988cf03c6053c7514995932a08cc49b53cf81aa0344030858d18e14f2e6b993cb1846018c03093cd828a)))) (q (q (ReplayFast.packedGroup 6 0x1cfa998d0f3266222929aed35d10fd57d61a293c4a48713ec92155f389f6141c51355f180a646aaaf7c34515f156feadf836eabdb1ee43ed55eba20e1262af4c7e50e954c5698a86eeabcf141427b8a28abcb207c43f55e3863e0b7a7e9c31f206d1ea643087a91fa557861a9836e908302fc420857ea04f0c743259026ab4f21543de821b2b4e4bbaaefc6d5096615dc9728722abbb086c13a55db82b60692492c9250e455766879836d86da16a2834d06927f1575e10c82dcabab051c6f755d3872a17fa9e4d3c90b5157462a494fca2ef15bc8bb55cf8ade15c451355cd8f822182ae5c5490a822ed2ae4d5b50d3d571e7f095c5ab6a0dbaae1d35f0d3d57061198616ab7f1f6c3dc8274ab7b12142c355bb868a2bd2a4ec49b293956e601984c0a65315940b79328871b0e341eb55b7856e4e2aadac7390fbd490e3679242ab671c4c80887c12b4f0d2cad38274ab63078c4f155af821a04faad6c6c72b3956ae07e81f32b53036425455a7849e4932ad2c7db2221568e33795a18d0a54eaacfc1450b511a6e1a2869aa9471504a51559d868a078ca6fd4df0e251c2618e8708ab3715c45e5559984320932acbc15b069650aaacac8832a0d564e85387f2ab230c74840558f83c64b7aac6c22905c5562e2b88f1a90eb213c43a5589aaea561e02881a8ab0b0e549fc5583a6ce181aac0c2fd0669492e19d924b066d55fe1dc860aa28321448a0557d891e15ac2d3557b8e2a183a395c72b0fce0e7aabcc5e30c1543ee36790faaaef078c1ba5573a9d655caa51d4a326d555d60d281a901de0292ab9d5730a9615045c25573970e15145d955718bc6497298bc4af262d51b62b3867d013651b2ab7c6d70e41502e36b940aaadb11fc20c8458aad712142c655699f863a942ce8fccaacf553419a556581fa4212ab0c5412ac1558e09e8310aac344642b694a2aabf551c19b955d838e0692aadc2a72145556619b833901025532aabc9eb09fa2bc2aaac07f01020ce2aa9ca3709fa2f2aaa8d5511f3e169474755518b361664745554f9d1a3e742ce8fa2aa9b0b5c16c8034a41f01fc907554b8bd2085aaa4c1f3034d551e0d281a901de07caaa2c11d21520792aa1c56d29463f62861c05b2185550635b84d30e0554fe9e18720aa7b15dc649553ba5da43e2a49c67d292554e6a4c8353278554de2b884fb0d6554d60ad8524aa672144a98c7db06e9314627a8c50aa5f0d2c80850898ae24222a55c56f295554b62a58541172d54ae1a990f2aa5354a42a28541174154a65ee854b1735549e37185ef0d8154962bb856f17a1548ea918bdd0a8e2aaaa91c5410a9a2a92a8ec6bb0d6e5472a90c56301360ef4231551f973a15145ec551d84721912a8dc5771799546635e8334aa2f0e5426e55158d864ccaa89c25b05295446168835d0669543ea878a870a962aaaa87c5530a9a2e8283ad07506e15436a86854b0a9a2a0aa86cb9d0aa62a9aa85c557096e542602984dcaa0f15bc41988a50a465416841929782b64a5aa81c353202154065db8545171553fe5938541165153f656f854115c153ee2598adca9f353e42a08547151953e65d9854d151553de39b86eaa9eb19cc428534fa69e217aa77c55129dd42162b39084a9e7067c14a54b9a9721ba2a78c5430a9e2e5aa77c5430a922a7a962c4af258953b61cc9282a9d7150c2a7854917294ea607b93a8a997532c42f54e98ae21c7aa73c54f10a953962a48a62a4b7075c92d54e38bae1b3480152878c1e18241df9286a9c30b443718316a9bf1f8c88854dd8a661b02962c6c725894dc622193710bfd536e36686eaa8a7156ca295383871e4e0aa6cc4f70a022f32a6bd4d729b229ec2a58a8ca9b315342a98b86a9af153c2a485511501535602780a2a9a72a4c2a98b8ca9a3077c86354cf86a60dc2a66c7e303be0d1c92d8334a997207426854c986960dbaa63c4bf02ea14da9bcc67126f131462b88c5110ad53165f384f517a9530e200804d0811431686288aaa9830d4c59354bf895e12b45e354bd85a20d7c19a54bb866a07340bc5031a06217eaa5cc88110623f62a5bc1df03b628e2a5acfd9146552ce2bb851ea9631b542bb9006a95f24042d354ad81b20da2a55c571178d52a62b183bd09b9529e15890e6a94b4fb41ba54a390624a3aa50c66b2665527e1d88994a93b128c06e511da23a1ba2a4dc1d7135d526636b83530e41525e0b381a6a92b3c6c955d2ab1149524e1d89358a923072c08481789e2f191c2f18f16a64b175c3359324a7a3191c9e84f1b8da61a1438f4f178dbe18ea736cf171cda167478d548f8ade15c45d4548d83164f12a45c577179d52262b78c86a90f40842025485822e1bb2a41c0d703e51cfe39f86e8a9030d445c0547f891e118aa3ec4a10a2e172aa3dc64b0c7951e61d8860ca8ef014c23154758766118aa39c3bf044e18327d5c6d706a63eaaa38c68525fd51be0e180dca8db0efc231546b8cd61c4aa34c2a70581519e1fc83e10c7d51961199114a8c71b4c7d5c2332815286e27d8a1a9d2b070c0f84e93a2161c826bec4f31d2616642d28e95098a35f2749d4631f56166c7495463898a36d42cd8d78936b1b5c4da51c781c6471a95ac679256944260da9108a16306e4858411f808a047a9d3c0e9274d4e661bd9398a31b039c8c65235837e48d239ac0e90e69) (q (ReplayFast.packedGroup 6 0x8c648c89a7135a08c4341864b1362235cb7884ff131d3b5648c89a70cd608c434186d11c474bb43754de78696493a48cc9ad0c9226b463489b10bc608c4341869d0cee4adc48c4c698bc6019c0329650935b4f4c11848af8cd642623aac68704be546234ec66f2a751a1e33d92588463034c06182c104620194033863f0c9626c487c887f1fd6379c2f5893d0dc61912118c0c301a60b0445789ad1e42388c1188ed51362193c36685f50dd6221c43f888b0e723fac3f1868700ce018c0308f1b0d0a51c479d8df518d21a740de84e908ea053c3aa4ed580ce018c26686851e764e846fa4e23935a030c06982c100ca1a1476a46879e42019c031806100ae08c47988f3518be37ac79d83f91c460fcc3438f331ce63cb407481b1029600fc84f4f319e42018c03086130d323d2434e8df518d21c3c33683f301d20dd4798814b06f24d52790c06700ca3d3479c86131da5379e17380d301a2019c031898f06d20d4ca2d8f2109d2379ab79c33f06dd5bc633592ed0ddd5bbe1da9358ad4f18dcb37547d8abe51f2422c6d310894e9e0a293a6ac5f156cb535223813e488a9a8c55f26a153e62ad962ea9df53bca7c54738d0251ca956c67d25594dce33c9372a463038c91852478a96491ab1fc55b2c7d5b4633f96d09c77155c71d51b9829246e291fc2d7066942ee02d90baa40f03cc903445d80b648fa22dc45d0e32116a9d3c1b12d3948a601f806e90e7052c9d3903b10e6004c0029228a0f3012c83c54f58d8a53d2480c5a712021c8ab76c6c510a15bae2a28730add308643005267a4ce1baa6fdc2ad25f5366e0ef854d0b5131be6cd8c6f028e37eab73c56f20e1552603f807d2a915b961a8953eadc701f40418460adc301fc041853aac9701fc03e80c10196592ab6fc0ed01494b162a192c4adbb05440a28c30adb71dec3a156298d9658a2b6cc6350d815b5e1a889ecadab07541b356858dc61902b39d54d2d090f061e09672ada749f40e381cd034d5a162b2968500695b462f4821f0c115b3e0639482ad9b070c7f756cb85aa3fbaacdd5252b362f72b64c1c703455b1e76b824718d55b1601a816b2ab15a0e1149682ad8750ac0e3924aad830b2493656bf82b65ac29e6c3070d8135ceaab8afe989335cc62493cd1845550e2a09542ad7b0eb425c84dcad773fac3508722ad7301fc040833aad6f5adc5df854b17195ade2a4854f1741552606080cb2a9135760418d5cad6b075419b56b382d606a2b58c24f25315abe1a88328ad5b18cc29c56ab8182033415d56a981f607cab53c16d035158fe0b6963ead4b0a9c1568660ad470d2c8a651b7808646dab50c2cb05bd374e0e68fee9abb0e0c01a4c299ba635ec614814b1ab95a7e1198bbcad3b040c0994dd3989e30e40a88dd2989f05140a38c4ead370e3c214563d8bca58f2139c34504e55a66341914cad2f0d141b756298daa58a2b4ac2b5047d5a4eab5853a902b13a440a5691867e0d441b8568f867e43bab46c34121dd5a2e20e8458ad133d5c7c1871d1f0d5a1e0b48536ad0b05acaaf565dacba3692b41d67505bd5a0637196710d8159fe5be857116dd59f633a827cacf7078c888567986a22d92b3bc10d0d8159d616682cf006959ce1d69666ace30b4cb38564380ca034cb2150e380a2438ab1ed63d0cc159c616a80349d9b3b342748ddaacdf0adc11f566da6da00d2b2fcf550b4a39faa47d48f2cbd59ae1a8833f0e46442c1955669856207441b35667a6da0b8c1668034accb15947f184d8a55715ac955566385ca0b8c164831eacc3027c9a64e9386a20cfc749832aa25b0d448965657a932595c390565dacba38127eec3511fb9597e5d58577176559760a38c7cab9f573c518857714514ebe76593af18b51d56074805f0ea9596e0d0871aacb30d4cb2bc351162959565ad857716b9594e3e388a4ac371b2cb0d56518c8e1b7c320564f83921632911c567244559362ad8534ac9707cc0d15649858e08cc82156479fd61c92b1ec67b044a58f2a51c56f294559161a89470ac87018c06883670621590604981a6ac7f12fc29b563d852a0a44049915cac7719b4b1cc54f2021514633690fca3b3179433d825f0cc258e40b7855b28a20ce415c81d523b158e6b1c85e50cf6097c33280830cc2027c2b3947326d2107c14a82ad043e0b0406180fb006a05ac0d356398bca19ec12f86610cca121c2148383044a1832955d2ab1925009e00c802700c2019c1e18402ac6f013c052563589121022b19d63309ee14144f0563395ba13fc4ef444988921c6ab18cfeb2931530e20494c3204158be0b7853aac5b1adc26b562b946e151450c56298da62f5ab13c0c7018a0da282ac57720a958961b7834b066a588e1279620a9431b14a50505589664152b10c21b10cd587e36a90f50e3d5736ae6827cac3b0c7c16e561b8daa1b5c59b5619a7821c82b0bc7ff101d585636f87270a2e422a972c6d50aee12cc972871ea6a31c9c28b9350ac27584c2a185451719584e5dc854f173553ee25794faac2312bc2598bb0ac1f129424e80dcac1b159426c560b947213fc5e6560989f6141c5155607937e0dbab02cb292c07150c59c54158bda5052b00d527006957fe0b78336abfb13fc50f55fb8a8612bcafcc5772a0957de36a812928b643d687a84ecaa0b220443f88311fd65414290473f8d96) (ReplayFast.packedGroup 6 0x3292c05c2fd194960261738ca121e232628f8d30f194134de0d68140913332d41fb8ca907d60ff46558d370c260de444c83f7195201e4151805d0c26223c23b837905ce04ec64d8ca523e2329c1fe83cb233e32bac03c71d19654c9e3109326b00b024c0d558039396274428089d6b00314142838bbaafff0d445b057fd86a60d44588571d86a60d445894d53829e05540ab8d52ae375c6cb8e56878ab65a1abfdc56708b136ae9788daa9b635fec6d88433195d5fee21b842d19595fe624596a70c6e00cc1eb41378362139409b57cf80f25f3abfbc05307855fd640797f38ffe104abf8c2e7111d5fbe987930d05295fb63ac845d2fd7004c1e44ebd9d7a3b941238c72afd30cec0e68334afcf073c294817aafcb19d442857e386a20d4c58757e1821e05da13dc67504f55f7e0c89364a94b078ca5285a8afbb15442a98b8aafb70d44bc152a980fa01fc95445ab892616aa6b6c4ad09ee132a66eccdd1ad94ae62ae851125715f662889426afaf1c4cbeac7e32d215f4e03e80810f615f4638b9548af9f0a7485d57cd8aaa1c6abe5c67b23995f268308524a72b020c0409394af8f1ae435e863aaf8b19acbd689baaf8719bc97757c19cfe052c6fb57bf828e3662498c3511261475e0ef95329acf020403f91d699cb061c6724ceb99d6359abdec58d0aaa14ea498c35312614d2e06780cd010602049a557bb830a0792bdcd0c90795467e3fd9762a2a3020403f919e911b22348a89386a50f19f494352618a2a4982ae9c4ab0d5a574c49953d98cfa181a956c56307764f6495656dd806212f491d96dd0a695ede14082ab0676073406e4a6daf6e151c2a18a6caf6f29c42a88b5cad175a2c5b8854d14e15a2e2a3854114e510fe25b83a9087e170cb4557b5806a05d4aac57b38832160429a57b18a96154c53957af8bca00c412f82d90d0e470419d848702ea10a2bd6c08101064702bd5c25f281a5ea614a80f1014558661a896192d215e9e3358698af4b121c8d057a3947a124c50c57a181d248aabcfc531205140063359000af3b1fc44125153a2a65bdabcdc59109515e663f887e681db101c20480ed2f2f114c91c579581f60a5abc9c0e924515e463689266af1f141451540ed81e603b420456f1808a5bc2bc6c6e306355e2e33d97898bd61982bc3c25f04ce08aaae0c6db2b815e161a69783867e4042bc0c40d245d4a0e9419278aeff096c19d577d857a5dee33f82251f75182633f86089bf712346fd55c3ab861802a2ac42128a95de62468485245d5ad60e796b4aeef319c76982471d6d5dd607480e71ced5dce2b78c92aa8b1b3c2b69046a1eb1b5487a8722a72f040c0d89544873f0dec2099397073d5b7e02496deaee3193c7a5576f86b60b1c19354dda9ba0ceabb6c6d10dd55dae33e860ea0971a14369904aaed306240c18cccaecf2f5c52184f917895d9627293a6aec706cc075875ea0ef3f7c1a69076aec3158c26f51bf8b9603f42e74d778d8e15444284d679ace32aa6b1cd63193d35be8df86929adb32c46b681851af5359e6bb81851acd358e6b181851add3cb6796869eaebf00f4037575daeba055c0a58deeaebb30c40a68c62aeb7041c09942638d22098c3304213842609a2bacc4850a624e32babc1cd0666486abaac48527195d4e2ae85b303a6136425d813caea3146c0bc4dc183663702ba7c03900dd5d360868142ae97021c4f55749858e0ca2b6ec1cf02ed54ee0e98140984354ecb6e8c20ae8f01e403b8cce9a6f11b423b8d36ae8b3b6c1768f50ae871fbc3a957418cf649cab9fcaa903c62752b9ec7270ba546d607591b4aa9f5544aa7573b94c608cc55457398bc6191c30442af841a0abc11e5737a88a5cd60259733818e4082b98c0f722055cbeaa3972d838a0692b95c0f503e55ca6241838907ad4f3e3429471114e4f3c45557278ae25c960f181df139944fe156913f2029512e33b944aae471c541485721884248ea39dc73b27794b7e2a692dea66313ec9985315895a13dc98a571f890a10a2a67c347299d5c6eb8d89e50a02277ab8ecae715fe140c4f5571b8a0e141457057198afe05843bd883cae2f1a141b2571596f20d6c5a057138bd618f2b88c34b045a0c4ab87c863114d5c362138534a1af51c486b92f2ae1708944c9570986862142999c6c30aa60d1c999570780a6357296bc44b25ad5c1639385170e055c0e8308520923313dc48c86eeae0319a432f50bf838601fc07e90beadb700ec082818301ce0584b6d806eadff06fc271969cadfb11d48e456fb88d213948e456f987124b0c2f583d6adef11bc1be83c8a31b166c0da918cadeb04249f8476380761d8a8d3c1bf234d5bc61bc9685898a0e72b28c0f308f6112c0518021085154ee0a8814b1aa9546673d8e7309d23722a25c5e50cc1505e2ab9416a7a717ac343505b8daa416c87953a19e6213329aac73304694bb69e09690a5d737dc2748f50a56f152c42844b5820612d427652599eba184c7a850df881a197a84fc54b28953d3686f806e9e6315c446749378ae224da796d2eb0dd53c8603380651db613a47714ed5828e051462949b198aa184c63649ad81ce0dca4d3c2c7069a0bc24c7c2d124a124f62a78c449233220446bc817188908c611889ad00ce019446b89b10dbe46fa46bc8d71daa24f246bc231135a019c03285eb2d09))) (q (ReplayFast.packedGroup 6 0x60fc06f984901ba12046575409804600a4c1f8cb72812037cc2480dd195e11fcc035409996e5024c0396d9006247fc6558ca52a76452c64f861300ba042464c8077082a06e43ae8733021a042c00e82e7060e4dfc11a86c1194207e464e8ca30bca5e1c97b56d988ee11ccc145409b07e50243718140a813043408593e78bd61b028a5d80d22954e1e31886390d814bc6017823ea29700bc11e4415882a0a64017823d082a452c65b82a5308d452e20a8299005e60b411f47818c5e5b6220acc9f053632841508ca728120ccc9f382a3196e60fc20a8cb32f7a12fc2c74415993e0a6c65082a3196e196c65682a1194e50241998c990642328cc1f802905324f9cc0f8c1300464bf464d914b195e02f4080851d270e1df43c087451006105c20a800706fa4bc465583db30b632c2a04cc9f307e0a84653829b24fa32829f3cc9f0542329c14c983f06ce0a8c65b8487195a122c655837d091a32cc14d8ca10542329c05e810106420ccc64c851d270e1e044018416a2970a8c65b983f0902452a69bc1c11a6e0bfc65353dd88da123c6568db130c20decbfa538580660f5cb948465091232b46598cb507ce0fac1ee8cb1182632a4978859906f65fd444a51f1854613a4309938490f711b423b8473195e32ac656808310f518de0de805b3092052c31b930d0e821d143f8876b0262002c00993dd196e5fe4655846910d2607430891f0a61b61240374637837a016cc248003000e001401e8131193a1dd43b7930d0ff618444348cab0c6e32dc9eec46d054a4332865cca7037a325c0dc98168c3760fc09e430b88ee184c1e542118d0a16740eb856b195611a42478cb507fe32c42e684e10d1a26448654055995232ac1bc846900be020cc24983f090a186c65b93dd1936015403080f7303e45148a482ab193e3284653861303665ee4c0e40558106121430d8cb727ba326c6558ca9091e60fc6098405061618443098c9f261a0aa48a29409193a01549879439047e32840178033305661041088c9686170de4234805f309248ac1e5814b0ff6329464b830b2a764e7c64f82ff19320a8c65380772ec54f76247983f222603ec9f384028c3712146558ca9091e60fc156981f080a186c80c8c9a8c3760fc24282ad303e304c234984927ba1844915814b192e018c892953b003a00c4086861b2d014f7601f837908d2017cc24865b23863284653807903660a7486687570e8a48a40a58c973036449464f810127b94f3616a810d27996186c24848f195a36c42338498b0bf0ae4c2ed83f06d143ae15690eab0b7039cc2cc15700dd60668898c1301fe60fc64f9197848e327415e828b232d5fc6bf881c1036a329c8f18c9aafe3612423b805f053e01e405f875f20761fecc0c97f10c26327ca1c82e73036325c27497eb234d5fc603c829f08ee606402f98490eba1ccc3af87fb307e083c64b981b193e5fc40a0581980be61243ae87330ebe1fecc1f861110d2083c00a8c9702820b9c11a9818a197612402f911307ee326c65481b52195615e14f825293432684881d103193d26863088613134232da22ec45d07916156399937eb0a748a46545851829a32c2c24c0e901d66122c27c3e71969613660983ff196941de19f9076b09717ac32d863cb093326c8898c12b08f602c65358458c5608fac21c7750ff60f32c1fc0c501ae60ee1608ca2841f13a41e6420da40232ba0fbc2e7047904ae1068ca100f2081464e8c9730760ad42748cb303aa07dc308983f041e32b40959411995e03fc651420f8472083410782b503aa1d6c2989410b08314b417a583f993a325c2748cb303ee00ac012801f01ba11fc2428caf195a04ac8108c1282570df402f803d227a1cd43f9812b0e5960ee1068ca1040a3274019802b004a0a7c65b983b1b7232cc2748cab0c6e60f624583d6b0770a7c65b8ca3305a60aac1cc2a5194632dc07f848122890c2e074846900be0aa49cf8c9900ee606c3088625079632dc86498390616329c15281b9219960e611e802f027d606e154930d0486606c64e583781f645c2c1ac46706f6104ac19c37d0795457e38e8cb6a22732d41f58cab222632dc8af8ca2b0630aa465153c7837a016c176800d219a43743ce801104690036005800d278d60be14c82a90556327c65381fd05da4e1611a8771270960b63128cb4acef042cb3b582b81fe32bcc1580f71826091c64f80c7305e32acc16823eb05f03ec64d80f71826052c0d8807900b203fc65780df10e613a4baf8cb30e821d143fe981d053e329c8e18cb6b05b00cc06483d6b057119c2349829995a5ca4655582787c632d2bdec1d50cb65ef42c7582587d632d2c11c083195a32d41fe8caf07d6604465558218c221a4ac0fc06101ee0372c0ec079053a43328a5c29b1946452c650581b848e60666528303193d4a361c2928cb023328cc088cb307ee4bc465480f701d6119c1ff9021196200748e5881121925bec8928c96b0230fdc97880eb08ce167424c881121925bdc2709810b02f4e7c64c5815818e032434958138286325a889c683302a325c65183f7195211dcc0991c90ff21ccc8b58c9d2226327c151861303f208d417691e3194d605665b80f5038a328c811801b302a036c80c581580c245148a48c9f11323282c09d813192e07148b1581389ca60461ff8cb0b01f0134811580d8606) (q (ReplayFast.packedGroup 6 0x119423a846f08d232cc6568caf0a6210a42508c2e801b0034659813903ee01ac0b28c99100632ac0368c97003a008c6519173195e08bc64d88732082304a117c1392032328a09cc06b061a327c4018cab00da325c20a8139045e32dc30993c72296329a09cc0db00d60c3464f800d1966200c655806d192e04040569849195e328c81c82ad054e04e465b8ca10ee6184cc2a422f80d60c3464f806d192e105408082b90566329c65081bd05da4562035c30d193e00346598803195601b464b983f09ca32c4035984903ee32bc65180db0b6640e415682a70b0e32dc650861326fe38ac1e7406b900632ac0368c9709ca32c40068cb3004600a403581b1193616dc1178ca30fea4bea117c0db260d01ae0358ca7229608bc173806b30ba329a117c00d19661dc43ad8cb70e661234c10881480d7200c655806d192e1394658830d193e016c20a810105da1d6c65b87330eae42ec40a83c7061a327c0368c9700b60404117872d00d6613240ac06d192e105402d90cd0f3a43241868c9f10064bc4655475b8ee20c3464f8803195601b464b805b082a184ca04800d1966059464c8023005260fc03d8cad090a14c43ad80dc8f3714c42c7477199460c3464f8803195601b464b805b082a0ab41538cb71942184c03c90a126fd0c36c18830c879f059464c88031956146c298945f19590c360b28c99022200c400e8023005200bc11e823f2d02187c65a4245890a5e7a0fbc023005260fc06f984901ba11fc657400d805e003464f8771056a07dc0068c9f0ee20ad40368c97037e200c65584e902ca3264088810f082a040401791a70eea1fec3cd90dd00f201ec0078ca1195a0f3c30882450cba0c34360479b805e20523b8c00d193e00bc3b8879b19460aa440ad2350c2208fa3cdcca7100632ac080806d192e1dc40df84e9082a4374399915e8ee300344488c9e801b01b464b800d05da2054653400d9946200c655879b196e184c3b8806d192e06fc2748415020248d400690dc902b328c4018cab0f3632dc3098771307e4f923b8c803195601b464b8101054e0aac6508ca705da1dc48d3479b8e66328c15697bd00da325c0df8803195613a420a810121ba0b9c176985f194d1cce03c807b1942196c65641659946059465b92e9193e01b464b81b700ee200c65584150202008c014983f055a5ef439980dd303e03ec07f8c13193632bc0a58469102a42ec65982e705da5164653473382ca32dc0368c97036e01dc4018cab00b610542328487091a1d7c6568cb30ff60df427483c882cb328c44680db100632ac9748c9f0c2601b464b81b7020260fc15382ab1942329c0fe982f064a0bb48f884e5111e1ccc6598cb10f3661243bd8caf27ea0592446c80319564ba464f861300da325c0808023005260fcb6c97f501be612491a80dd195e0bb423f847b194e32cc656913511195fd60368c9725d2327c39982ed194e5b64c2e4733900632ac23b806d192e06dc20a807700b61d7c3fd875d0e664ba464f861325e15b664018cab08ee4ba464f861300da325c0db807700b61054173923528131d743af87330ff64bc611a8015079548d64018cab00da325c0808023005260fc06f984901ba32bc23f847b196648d465652e9b0624bc49749849195e328c1549200a5d3184465a86251122200c6558cb708ee01b464b81b700ee016c20a8101004600a4c1f875f21ba1fec27484e5196632c4c188ca322ca0ffc6578c13227a32b41f980549123224465151d18a360bd28cec47d195d22660878111270d200e0368c971006226464f82ed194e0b9cc1f836922970aac6514899913218ac65a503980da325c0118029307e40e244cc03111320f5a81cd1d101fe329c8a282ed193d22660368c97082a04042328489090611f46598cad195e06fc03d984920721d6444c8c96a07311f4657984900da325c02d8465091232cc0df8415090632b403d87fd0e82200c09484e319620f6c1f48ca92452304a401c06d192e1054080880308ca1224241847d196632b465781bf00f6612486e84e3309e32c2401d825182640e481d87472296328c0588802a29701b465a83e707ba4ba4c295039a07202ec4018ca2a07301b464b81010262226644c8c13309e4ba244cd11307d2614464d480380da325c02d84150062226415482ab054e327c6538ca1037a01e440190cd3092609c65747718ee24dfa44cc06d192e10540808023005260fc06e981f01be03ec6098c9b029606c409890bb2076000c3a3806e91230aa401781f690071e748ce937e80db200c0368cb7055a328a19ec1f3193501b644888030212326403b810d0216105465182a70552328464f914b00da22646098cb5067a40e4655433d993e017423b87573092039c6579819193501b68a5880319460aa464f805d021232641558ca7054e3284192810b067a224403b84152db21d5ca048cab0c262264609806d1411502640180db00620f5a8a5c1091932200c65182ab194e0a9c65083250552327c0fe841521a60952448c80301b6042464c8023005206bc0dc8c9b194e4bf465148038052008cc1f889101ba200c6538ca505fe589a448c0c93075200e8a58c9f00ba042464c8077082a06e4a0497bd2fea1194245848d090e1d7c6558cb3195a200c28e8890afeb5024086810b2fea4c9c65a57f58d265022bdec0230052) (ReplayFast.packedGroup 6 0x223c1ad82c703021b24af38a290dde4c6439f909310fe049c09284790afe1f0cb8c883d05e20cbc86981fd83fa0a6c1294cb386b60b1c40b8543095e579c51486ef09964c6444581452fa932c64478ca71766205c35c86b7196232cc44886b90d6e22344d08b52996722345b44cb1abce1ae46588aeb19422da2658d5e70dde223c35c8cb10aee2bcc6508b70996312b443f881f0d921ae42768129146228142a1950497671b245d58cb11766287c27f8fe92bca4152658cbab0d721adc4468caf96be287c656c35b058e04a427f931899572eac5d995fd0d921bbc43f881f20aa287a654d68d06b6056c950873e994f223c64bd0f911161f8c4a0c3532d2d223e3718b3121f2220442c8817192e2d044478ab90ce632945948941112313dc4484ca58d721adc4998ca385c632661ca96e892831b8c58e8c971682223c55c90f911022684b02887a911f1b8c64b8b4121f2220441888171662250459484f711222c743718b290cf6223c64c95851671326633d86e316622ca4256888f1932488a4a0c6b712820e5449949418dc61adc64b8b4121f2221c39c888110b225044994ca1a7a6097c34190970669250637183b7075e0e9458e86710c0208644a08c9faf163276341869892832504118825d2cd9326e394900a992f43e444088170dc62cc435a86b72926192458e8c9716520ed44994c999672581420694b2992f12b427b854f09920e541cc8b41182719dc30349a18cf2223e35b9721252a05a44474891895a0e642a784c8911b4a2c44694f8911f5de42c6488dad6a55aa43dc34529e921a600e9574902b19ec12f866490070c041b447b3884247d23b9c21d2a251dc611182e28c570284079904c8c3700d47f183a912651056061956501fa5c1c22f43cf8d02598219ed59b0e3d0aa635e86b5062509b623581c10ff908be1a996d684233c0c1368eb682571c5c0d540bd839a5b22035c0eb23f9015634984870cc900f603e809b2d89003620d80078cf248ba002c00500aa304c0038c9f0536091c6518ca1041a3272003c06b1936001405e800d01820154609983f000e329cc1c8ca3195e0f3c01e4007800a02f4003406b84220032002cca3000a01ac655800d0192031cc1f887b196e32d4311901480d711a423b8475195e32dc0358cb2800b08bc0028c9f000f602c30d8c97001a037c0638055182608f41218ca3196a03fc07d862b195e326c655812b10e50016117861b192e003406f8055182601641238ca3196a327407f80fb195e326c0a581b105521ff48668741219248a419e8ca9000e001485d823310d20f7465542a98c36325c00680fb193606c402a8c13029601e403b980905510cf600680df00aa01bc609422f8c36325c00680df00aa304c02c8ca7037a328c07d8c9b029608bc64f82ed048e32d420a8c9c845f328c1178ca7007b0154609909b193a00f4006861b192e03ec64d814b01fe32bc0de80df00b20abc650981d0e8a4c32117c22f067a327a39ac5b704890cf619e941100190cf619e8ca28e5b0814946433d801a015460980fb067908be173861b192e329c0de800d01be01546098059045e091c64e8cb51946105615487fd21761d04002806e8553003430d8c9701be0154609807900163284098941b207632a43a39228845f186c64b800d00aa304c0a58c9b042303ec651420d84fe0af20fbc2db251900366518cb5001a07dc657820d193e0aa43158414841b07dc6578ca3001a019cc1f872d041a11b42338cb7195a0ab404180dc841b328c106915d196d0836651820d045e328414d81f7195e612402a8c1300b21cd403c90cd0f3a4dfc3ae87b303fa0844155825506b6329a39acca323a6432a396c22f194207f414d8055182632940fb8caf3092328c006805901b61194244848b196632dc1088d37037e325a108c0790eba1ecc108422f80aa304c123872c83ef328c65a83e3001b440c6558cb5001a0fbc654837903ee32dc23b820d00aa304c02c83cb2192482439a82c1194e326c15380e7045d1cd60068055182660fc8cb400da2aa00343b88ca0801b00346568cab195e440c1068055182644f43f990d303fa0a6c39a915d196e432cc2b82ab224d00366558caf08d20154609984922aa0164006983f0106451464f877119420b048ae82ab196e329c865981d0f3a223c17382ed30251dc6c1f875ba76a452219ec3cf193508361068c9f22ba32dc3098cab196a457465b83e307ce0f746548cb10c225ca4657983f27ba16442d2833c841b0aa41068611261e3284c1f8771196e0aa49bd875b1956015460997f1134232ca3b8d1e70cf65fba3adc2a9082a4672399c04d2041015602a8cb48e5b328c64e845d854e4eca108c2bf04d6615a02ac0551945003e23481b1029a1394108800f2fd908460a6845c80ab444c64d98230422015465b421187fa32bc8898c9b307e60943968cab302232b202ac3f707fa32bc8898c9b07d632ac108981119660154656472d890e0ab4c0f461b801a186a22ec1b109ca117231bc4692331105665a938530890f3e65282e706060bf464b8637194d0c362f2860c845f32840d9981c83ef328c156920082cb19ec14b4139836a3a5a036c0ff21d501ae03593b5194501ae035983f19460ab48b2406b810632b465a846f07c632aa011c7930e8a616a006c031100632ac0b28c99001a))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc39853c7868e40429d9c3470e61206640c96909adb154408b94491ad94e168809690a6ff516c9e094cea6fb12dca8591aaa6f75f04635533b836a06cc39f4ffb8692021c2a98ffb04f94c662ad816f2ae94c361129662a617199432f92f985661a4a3d6c0790f594bc6b2f8f56a5d31a14a38970f0c2d415e2b89056a5c739846ee814b18a94a8676483251dad48d6157924d06760ad40e68368a4070c749015229825237da904c6b90e0d47f635f84b90976403c17151f18bae377a8f2c67920150c3633b830ca3670b1c3d051a780860e74ba1808aa33b175435393490cc146663d986bb2e41056602d805902b1465e1a895150dde1cfc44585972fa9463628386eea2e713ec9de516586a243ca439c46910e5457e0d881e4a2b3054c8da515582a6468a8a5c1512db518ae2f287b30cfa0c349b9804f050618aa705c3b12ed532161a2833f148d05de0bb817d039e14d2641cc85085e320a414ccbf1c1502ee06391e48163142441288290fe21e4c1e480bb016207928a4c4750b3613841e4979d0a1145162e4889b080504862628120913711ec2144431885a10c444d402380464632854c153236a42a48d1513d820a1d8a89ac47125c5449e02781a883e3030406581f0a2270b24b609600a20749c4112812ca1d70b3c09f50dda3661c12865c4bf097a403a85dd6750d8142862b793c8a12f2e6c33a8af8a11f15042b7930b0a4140e63328295090e4e3a7f4c5832d0d30ee33c8c3a9e0700cc13482b3061d397e2f987b29cbb397462382471cbd3bf6017801d04553be63378685283a50ea779d5cd0bf53a5e33d825f052938be24986969c5708a495e4e25a636182a6efc399280536f62f186492afd355e38b84629a6f154c3894cb783b64df265ac157049932ceae286989963088c95e4caf868e0cfc5384cab8aa2045c93f4ca195fe124c56d4baba80a32842828507175532a6041848525f108461088d1c994350146508bd0994f128480f4ca1a80a140c5d84bc9979215c45ed4c6f943628f451284f5145d308e16896ca943f31bc50f8d5702aa30ca50fc14f0292308a50dca1b2bce287a50dc501143531665068a130a0228625d9d66f0cc126867128c95028e36f2396c0650e591ace2449216865f0b3c95d42e985a22232097c3af2ec104b633f860c824b1b2435c86b70c220494096888d05d204bc19784ff14610cbe30886b70d721b24092812d05d20cbc097888d0dde220442c86b317b2223e33b96ee900305ac43446b38ce63292209c683289504be2598577025e1bbc39f86b3110221fc2f0834b1062207c2a2833709d6056c23b926306fa104cbdc8800825f159409745e1896657e2197c2e90d6e1ae4096888d024a159444784d909e60cbc6508af2865f159435b84d909e61bbc43f8feb12661ae417180532d7208c435a84b30aee41c4a82834b0a8a50ac19a816b040e186cb83881515a90ba635b86b9025a04942b284d9126613cc1748ca115d50ba627986ef110221641ca83b51b8e2f32096c125111e04b45b482c706b6159436486b709b224cc27983db07e61bbc849887f0d061f0c847863e825b04b435b8125111e281427f86c91fd2220449983b516f221fc40f905516e226845a9867110b23292100c6790cbd04b6092888f0d6e32b4096835b0aca573c39f812f89e61362096c88f06b60494096812f0e7d04b6092812d025f13cc935412d824a15aca0b815b111e04b465686ef110221643e790ef0e1e329451c412d86b60b1c35b812d0dde424c39f88810d0615ac3e7941702b60cba096c56509e60ed426b4125911e1ae435b812d1766223465786b70d72223c0968bb3111a1b2427b84ad0dde21fc7f5881f024a41c4276835b1955049609684f70dde21fc40f8881095a1adc35c86e3111e04945d9888d0d861b7c36486110ad615ecb1f9687028604bc1ad8c590c6a329c17682e9040238bc3d0837f079617843f94ca78a3228140948dde98b315ac097871d111e0d6c5d9963f0dc61adcb438143025a13dc35c888d0dbe146450281291c4104be5d9855b0d6e14dc0ad812d0d72223c092888d194e04bc35a8ca918b132ae0948a0498b3524c5a9854f18b132a627b90930d061bbc44087cf058e0cbe197824f2895329e5bc8cad14712ece09681250dc61ae46538bbb17b253642bb86ef0e7e2eccb8a4ca7911e32ac097812d0dbe329c65894ea994f1ad462cc919072a304a097c88f025a04946538c5921f222043e786b90d6e04bc659855b111a19245bc8ca915f5316628d858518b1329e27b86491775316687c887f1fd615dc8418c930966207c35c86b7264e18a4364861120aa329c27584ed28ce0ffc23b82ed07e63bcc62c97a11df132ce092864917b132c633e8c9a994f12cc2bb873f09da0bb477e4bb3977657ec5ec412fa1f221fc7f5812d024a223c36f945b0aee04bc41e8b7916e219fc2ad9186907b222c14dc7e3221d04be35c86b7264e4f4a096c125111e2f341a990f911161f8c1b7910f068a2da48ec8aea824f19dc133936723d50496364933b111e060436186c90f9e205c6538bb319620b1c1ad812509ee12b465686ef26321cfc84987a110fe04bc09685770bb61f0c17882a3024e1c446b689190736046c3b087ab0ef2094c0b0832e824f5dbc87782530efe0582092c88f1962329c5d987cf1966) (q (ReplayFast.packedGroup 6 0x21f65d58c5887971d3c3a990c910260f2c24c8e0f0b4a373a31ac681194d04d61fb8134856f2eacc01413183620534098423f8082225a11dca7b150e29f467890fa841f11a423684671f6104de025820e826b0fc409a81371c360fc4bf68f7e826f04d41fa804b040a01848b581372cde0adc31a9445047645bc13597f105060b248b6902101024204946878101be5fb40888d611c3e37146648dd70082054c890423b8476012c060902084770e9c09b82b7288a0814b37862f22d604d4025806126ce37cc0869680826f012c102823f22d608ec1ef8135026e50d443e83df2f8e0b7a43ed4350c22081411e8299213a11a402f916d2fda375c70a8e0900f6467cc19423b809608ec43e82af286a512cbc5916e90fb0814025823fa722083a11dc383009601841028d5d01060f7cb3782b70c6a5114b3897bd07624e94bf8916e826f3844bf68f70826b5cdc09b83f1026a45b474f4135840a012c09a820fae6608fa09ac13707ea0184308823b10fa11a409a87750ff6396410783cd09ca3a947e680f5195104d6173813707ea45b46bf8ea502060524272813490fb04dc1ef916d1d3104de1fa83df07e206c4bf78f3905ce3c2c9878611272204dc43e87750ede1fec3c98daf1f7245640c081891a760a0c8674daf8c22196c72c41379b7636bc234813709ca610a785d16b2e6a4c241f883df07ea5fbc79c93910dc61844173804b040a01847d795e707620b2481080c1251a0404bde8f0b216e4202785c0eb0362365c0a2887d207a3c2a7d7c3f107be0fd479c973526124e44bbd97f09e1739647858f9b1f5e119cbe74e5988d23962bf8d3090dc6012c10280610592408403880c105260e143c086811fc60f0a79cc205213608f414c8f38afdf0fc48b58f429cb30f34c1984e51f7923ce03e807f1a923ef472c842f030a23ca79ccf391e86003c7a3539187be1b8c9c857ed86065cdab81c64d2e055f862e981c90b955f562f296dd2615456e40a84870d0d38a6064915a9b8319ec2f9825d0cc136fe6df81b7036206f47144dbf9b7e06bc0dc8dcc9b7f37046df57bfaf7e31aabe0c25f0f615ef6243966f271a12fc3c057bb8c925092bdcc175289f12fc0894dc38102513a6afc4e109ca357c6e18187198d55f6826957d25295ecebd997b91d3d378602d805d1bc15ee62cc9568af67166cab44a0d8aa62832a69d4d30aa2153c543579f884a5e7abd0c3632a9a492abcfc5550b0214e2890c105030e4482a65d0d505c946a608191a921694e769ce81a282fb5f840be80d10ab25804b3a539da73a05fa681c07900ea340a6bdcbd1145e07745d88519175635ea6efc54f0732532c6ef50c5a18a51c2bcbc4e109c63802a03c45f280e1162bbcd779174a19d458157798ce619c456d576b8cda21e2badc421000d5d3e362866b2e115d361a691f32c915d1e0e7817aa0c3418429157438cd62caab8ac66b2765421e1a69086ae1f124c34f5703876247aab7fc501130d3eee3248fbaa2030d448804fe5869a1cdc7f256fd890e10a2b7cc1db06e15bbe612814f1ab15ba66a98153183b053460e510186e2440487c56dd8d2248bab6dc55102ba12bcb819748a0eb0d4c83a516186a2458244bc42f08ce225a8dfd1bf03d6173aa68c54d29a150560899414adb30d4443c900721b61aacab656d796a6153453556cb83c65a42ac1cd7f1daa375a96fc1df25bd0b5635e82d52b055b261a893cea70b4e1437756b99b3239fc0a28df6ad5f19ac50a568d8cba1b02150c2a1053a3b2217bc2f706c559b61a8873e82ef05dc29d417d821e05f2b30c4b30aee13aab2fc35b20e1542e0d7950aac0b19bc34c53e58ce24f928c6c1e32319452e0d7914a804700fc011420f88ea083a007c0eb001d04de0a68136a9d31b54a745601883a5b72825c66b209547ee0e491faabfb120cb7c55fb885a60d2afcc469239157ce3409066a0e70a0c83955e7809645baaf2c489260d479e07f91e6aba31554bd952618ac649828a3c07d228d098e2f78262ab9b0384ba752d788f64b5aae3c1492dfd571627096fca8fb1c9ca3e52698aae49a28f5c67723d5570603a974682ff072c0bf558581e65e5a83cc06120f143ee36390faaaff0d14ae3469b8cde1a6a9b8c67126e151ee36f947aa0ab1b5482a5553abe6554a627c149189d55b619f96aea4eb152c93a556b8b225742ab2c5592ad94c5e2a19316aa4f0b4ca9355138b323d52a26c65f0cca122ca2640ef81de48e29fdc0ef27f5542e07197baa9db06dcbad54eb88e210b42ce94132c2e2252a6cc55f0ba61c5422c54b3839a4b6a884c14d2211519e2af867d09420ec422c545f87fa0fdc4ca42b5856a090a962d0ff0c014a0e2a583990a024a0a218c893258a20dc218851ea31b5a44880918ca8b3169c28f848f28931034bfd45ab8a9616aa480c5711201504636292d0a6ff0d34a084d7b822e35ea395c57126fd177e2eb85df0e554eae2b789009e2f1b7c78b93ab1f760adca22541d88160e04204515b818a1632741ce9f0e023a0a05fd15b017d4dfe0ef937e9c5f19b4717497b83c6140c4bd42178472085a967d45b259e229aa0dc685115e3c6aa08c2c720c949fe363927ea7831b541a8910f27821c8aa04d74d09b14d769ae86e8a80b1a148a653f583b65a429f2c54f29d932ae3638caaa7bb175cae053c98692) (ReplayFast.packedGroup 6 0x15ec4d691a50546287a646c56b0e7d31b627b93bd11161f8c1b8833f2d422302619c92d186623e6031806506220d2c99888ce83eb019c0fa8e8100c6372c27488f9068e4472619c501125a22ecb5088c1067e3f9250fcf211bb92666033806300c230cc2748c6c92c716dc9df494581a60344173835306d225124a4c2cb2bfd24b664680d103ae1334069806300c2287cb50908109e60d844a48963270a24b24b1c0d101a60d84030896306a65efa4b1c06306a637da4a4c0631332258c4a48351245137d69a98932928b018c4a28df709ca3d5a266d3ad0999373e6e78eba928b019c03280631c011336266864b01a6035434980c3058237d44a286851e3d37d606980d106d2030c16083531e2124de6fa8f3b09ca3d22266c0d301a2030c032806300c20da480e8231099a24dc79881f303c64b8c9bd82ed1b953806ba28e009c1f5e1c9264dcf8c263afa6e2c5472e1136fe61d86bb2529177e2ee85de9b6f13dc6224daf80ca018c18f82c92f19363e2248e049aff12dc6bdc3af27f9357e133833a9a93097c95183390d7a0b440ea8d19913a1a1a689c6c5264933ce25b8fe699df1af435c86bf0c8256dcbe34cd980a6487a109c65f0cca0acc109436b81b60daa668cead0e023aca637c3b127b1308e32683b50a2a1c0c38a871725b9182e326957b0c9a1c0c35a860a953b159426f48f38d6a1adc28a9044913322640c381851af12266002818319dd225e54f8577152d20a603f946e8c732f842b78be68c5f3aa42d28fc68c4b47acbc3461f836206f474543cb8a620f2a297c07500f63362296c077218511de29684852d350f2e611823f866a3fba09bcaa50aee2a7209ac15d2bbd03e623b83cc811f19dc9ac408d840a04dc1e58205026a187c07c848f05b642dc8b6804b00c20234aaa924d066e0abc44b831d0802408403880c5011e5094bc3408f8dc618bc3c08a1b1fc63f9c9168518811b5cdc025861f0dc60f2c1028135047e0b6c2f586c100c240840608a1b018a03244148071063a03e424784010a5e146406f82e7011a47acaf3408d811e45b42c881350c3e45ac07c848f04d61894b4d808c8c631b143638bc28a5f0f2c10282db0096018444c423f80960f2c102902101920314060831d0dc645ac11f82db00c20fa431883d30a5e286c01a96810b1e12ec5d5959b1e8908fe11f861f01f2123c0258d1922de18941f4852f026a09ac373863900e2116a31cc2052d4e0fa4097806100960f2c318863905b645b40478083143657f403882af05ce31ba312c681026a45acb9b807105261b8c9d2845a847f012c68c916f04d61b9c07c83cb040a04d430f82db22da023c0918061047e45acb9b902100e20b9c37180c10192037c479862514361b04b4d8fe30a321644046ccd1000a363c6c88043011933466a48cf3028a344c6688045030646a26a4c041246639d4046c467085e1264883808c91e70184025820507960b6cb9b90210182031437185eb1053286c414423f9abe012c68c916f026a187c07c848f080201840258205079645b416d90b7270e23cc2e48d7b2d4e09ac047920b024636fc02d92271a923f3c7d28dbb1f7a0394152823e91e70c2404192a911e63a926afd16d00c2012c10281350c3e03e424784f3080235ec9058d5e9af701fc44b4d5f8796081409a861f05b603e424784f30802012c9c38d1922de01849138d5f09be3f8c38c8081019a508c1494d5f89e614bc3738baa9a3304d430f91ea8a5f03e424783cb040a04d430f82db22da012c03084010b9a5a9c31c863107a60f549c3852f1abe1c642b0855f26b2489c8b797311a31357e09a861f01f2123c20083d507a618c431c82052d4e0f2c16d916d009601842e981a52e621c549ac916f1a3201f4141922714364b0ca6c4d198526329c0408a1b085248ba675c5111993157426f4cc59fc61372314c66d2f0503e6025902101f2032406280c10796081409a861f2e6e0c74371807122d60b6c8b6808f00c218a427983e9198a226428c4cc58dc60b9c102922d199218bc3c08a1b1fce39dc6db8cc5262205144eb866f285d332617397bb22de09ac74f8db7198b48cc68b4629880218c41e98a1b2176163c7f185cd17563f0a30fc3cb22da023c025820500c20ff41ff86290c96192430f916f04d60b6cb9b82e722d6408403880c1018a032450d86c11fc6163c2e68c6f9756346473c92331b292eae5d58c6e997f13942718f36905320a47f74449889213a42718f9688933e642728fa2888f111c2244c59898a452253dc4e11bf1286e3608309897e12f401a408f811e5cdc18497ed05bd023eb9b804b2042031c98486e300e245ac09a808f0c960b2418e83150e0a425438a93592f8245ba44ccfe327cd0e3e1c796c0811f023c8b58df2912f0f4c44c80348c4b1aeca0a408fae6e0f2c17c90b70096408406393090dc603e406f80c9018a0304038916d026a081403083ff07d6192430f862522de09ac04786c11fc6286c38a87190ba6068c2c6889694371b8c3608fe3034648bc1c78035289e5a6c80f8587112f225c15b8bab19d6357c50d8d7a912f388470e871d1c09023e371808f105300c408890ba811f184401a83772d8212f425c838f02f2116c0c0922d041e21f40478cc4841f32fc414820f19810f2e8409736841f10dc709408f811e21f470b820f0795))) (q (ReplayFast.packedGroup 6 0x6a40b5920f19624af410e861aa4e308747855265891e4a0292bc5412a89490e90d9546a2470a448918294a47b4e7cb9752339fda5cba914c2bd1e39486e0e6955ca4171afcaf151fd82f23bf495e4cc584361ea4a1d4019803233126e1c0191b8520a600c88289437006450d430980320c228d4c0192f41467e00c944c85ab006416a5189803247f28b9c0192965049e00c8126a2430064b3350cb8032432a881c019220532a600c8ca8a177006485d51138032444a01ec0190079430600c90c0a20f006494641f7803207da87dc0192e0d01b600c806c8c37006430d50c380325eda85fc0192d0142de00c97b4a0cf006493850458032559a80ec019217d37ee00c8dfaa01f0064b624ff3803259ca6aec0191ab93fc600c96829fcb0064b324fe3803259d21e0c01907813f3e00c960e9f7b0064a4e4fb9803255327d8c0192ab13ebe00c92869f3300649b34f7180324dd27b6c01925f53d2600c92da9e77006497e4f39803248f279bc01924c936e600c8db89e63006480740dd80320372790c0191fe500d600c80349e1700647f14ecd868e3afe0ed83749d7730cc343485f863e5a8240ec85f103a009a758d21b0a713aa600c809f135e265491190bf035113362a78399099a1a9c354934f28053a669f292789c2314147084e75813e488c0d4840d2a69396612786609c4319e470ec7bd10ba19ac43385fb049e17543304e178d02027c14a4e15813e06a2709c02f2b7138469f292b09a270cfc689433982de4ca47088657067102a60549363009e0c32708c55502de4ec4700c5bd0349376e0548dcb809e4af26dbd6a5214536be6aa83332e41366e246858c9aab19e421087b30cc617ac8e14cd1a52a515435d8cd098db156c636496392c649aa668c55908421eccbab8538991b086495e4c8380320c24b86803498db4af4165816f28aa449c951957498d31b04619c019231126de65889b6982b4444ada9604943f093c20949bd8cf2419a43ac8751c5d26de00c94532516096c1844927ad9a06aa491c0190cf65f0412f88150cc61af4bf4806c91f303eca3448e3acee04f246fcc831829236e1bc839c91a312b493f48cf844a19fc9ab48b79eda3b843098f8681a719c4b7540c3885a147a033c8f905c5019617186bf1265018e17186bf09b101861a196da80af19ec3304025804a0b8a013c4f91889009635f94268033009c02b88b70e02233c0128649136e19ac18f86e300ce019400c87df0e721a6434185eb0c8900660138057116e1c0401280d301860b046d7834b0032018c0308c2106e5233e01285eb116e009401380570e0236bc1a5831f0dc6019c0328ff081ab155c92b402580ae009c45b870107e6193c01280d51246232e112830c81ab009c0128057116e13cc38089bd0dde222c3f180d301860b0400c806300c230848884025a79e009c02b88b707e61c04327806301a6030c160801900c2232c6108219004a0c7c16480d500ca0d2c18d86932896093c4678927222257b443348cf916e1b24279911d0e1e1a1471148cb804e015c45b83f30e020c34327402580ae009c45b8701063e0b240328063044a04b435a8025063522de00c80d300c6018445b8c292032018c0308c63118357546ca48b7916e00640698063203223040aa814f1aa9230603180611f6922de00c806300c25ba446542bb848e376a118d04f0a261adca1340d19cfa062468e402781a6030c1608d970032018c0308c67028e37ca012c34b279d0066013867b0462034446d80d30186019c032806300c2006401288b7057608ac10d977719a237649dc8eb0804f08c450f80570462233c033806500c6585401393b51d9a0c749db40278462145c467806700c64ed401388b39e8a32fc6f840278462034428b92af0b5e157c2ae8026846308c402b88e301a2236c87c888110b20d2c1a88daf1182237c926943b04be22da118c8e321f2222c3f1914d2d2e1a0c45b93cf221e237c9e988c081a30344118805700ca018c50f88e3063e0b244678f3122e613ec998966d11120d2c460884f063650ac6cd86b702b622cc92182e911a1287e9d0823081a3034c0618a1f0582034402b806711c60c7c98688b70d3a1a0c34297bb11bd034663488df01a2233a50fc51711c613cc46786cf0dd2222c3f188810f724c3445b96970696443c46092bd249a08644d6c24f10cd2666165924a928b11a41e449378a3610a2496c51b02c123e635f84dc9197018c0308d53185a052460f44498892381a463c6bf05c522ee04f8681052d22b62748dee8e774fb41b9457b815a01ba266c671250507d627b873b0aa236da068c0d501a6019c03186850d2624da02bc4cd00ce0184496805711c6232c36180d10a22233c36781f5080638ec25088d1118e1bac336854511064ecc6fa88b283eb133449688e300ae232c1ca83b5075e236c463937911be24b402b88cb01a2233c288806500c6251445d94e12c85034606880c303e608c449680571196133447188cf22e6220447c87cf117607d42b281a52d42056cb4788c083eb133449688e30462233c8b98889109e13ec36788b303be07d46cd4057925a1334471892d00ca018c619805706960c441a988ba80af233c27b93bd11161f8c02b88b3068e0dba02bc8cf09ee4ef444587e310fe3fac63688ad00ca018c02b8181191a420c84989990afa) (q (ReplayFast.packedGroup 6 0x3362c12c1510499608e11292ac83b307641b9582184425872c0fc8bb11f2385a1d6cdf526720eb47f851a982d6486c8d44cb7868e32da84ed09d055e4932c0ec9951aba0f3a66cc2e519b237d2c0dc54d2a29606619f83451581605e05d8f38ae7f1544b9f5813868e0d14525581181d64c92b96c1411fda5cb2c06c347067e2962bddc347068a2912a6cd4d914fd5eae9b69103025a1af43b854b7a96e6032b98c6bf2f754c368a8930c936f330c4db44cd8a021332b30c6d52cc110fe2aa843ea4af13ec92b51cb81d6472a439c0e710e53ebe2f38fae87830f04b41d3392d055a0699c9730ac034ce4b4046438cd6190a031c56500c523ce32688f2a7b31564b0051fb81fa47ea2f3c5e727b114be03b852e8c631b0c31854598a82516281cd0390cc1105604a84149de719cc77950a18a824282861c07d21855c660dd9718a37300ec8dc4f178c8e3c5a093c081024d04860228120a27b055489e406b836a01aa21fc715087d42deaaa90b6aecf19ecbd55567aace5d9a8e5c46923951d8e0aa8762ac7b19ecb1e5189af5a4622881d33f22054116aaa90449fe33fc4172580d93a6078c5534a6f867e29bac05c345067e276ac04c345067e2b0ac03c347067e271a1e0d3390781600e1a2834714916006c0084f70a0a2802c00c9ff09fe2d6abfcc347067e29aaa96c3a3194d547ea96951eafeb3cdc0d257f186a63d6abf7d7b526795fb668f917cafbb4ce4032972f05c55f3e0a38e1eaa2f0864a8b860095132a242a38ba8af8f15042a68aa0af7b2cac2a48b40af7752a47f157b99fc2168c888560396ba15045af54ffa9fe1524b0157b7ab962eeabdac3b72f433c2cbec4e75872a39d2b05c33f068e29d2b04d6092c155a0e032893304525a0ab39c16f2495482e288920a85870a241614dbd845236f25cbd6730aa62e5ab9fc54f139108ee678823b0aa6151c5c254d98a822a02203d73f2fba101a11dc71119e2536411d578f963e154c532578d8d9e1b44599576986a627e2babc1cd11395d261d78462aa374934bf48368a95752aca8d57458dce0c7ab74c16b00695516a15924d1c4f059c13280dc8787102420583d3078505ce0b98e270a721afcb5a4e2782e614ea6b1d6b524952b2e1a2833f159533966b1976919ca389aa78d4f1171215145da553596c2153c5aa548badd255125e4cbc90ade522a9c3d3872a6a2e72aa2d545151d5cfebee8a90ae6f5cdc52a834315955cde1a4834114ed5cd61a3834514a95cce5a1850116590b6616c97b8aa9b6004aa657319bea0b7cb97c3b7074a3f8ab86d70d163a153c594570d8a96152458b57079fc60b7a559c345067e2acab66d6cd0a9a154c58e54e5a9ca2ca42a68a5cadd315442a78a82adb70b3417156cd94b6152c53156c5ad8a2c5c2a98a5cad8b15442a78a5aa5b3144496c56c183be4442b53caad0aa62e8aadbd5b705215a8e3419772ad07088478556818aca5af403184d909763cc2b3bc8791fd6516c1a9859b218d59d62a98547163559ce550854515052e5e2a38b96ab731b2c390556b8aaa05daa72c55129c948ee18481712475168619f83451591164e2c985a120e9183e33f82250c1d180e30195b8a9fb55aca7e854315e54f661d593d8ace3025c22f5667809e06aab32c66f0cda2b62b21c3090a694ee638a93b8aab355645cf854f1779583e1a59696abff036c1eb55fd818e036c25455e78a8e154c5cc4bb3a61e2ecaa36d46d210a4082aead73f03b6077c51d55b989a61b0289cc1cd227156dea6a8292ab6b55942c653a1a7425e3c5d6557b868a0d1c5295567aace2ebc27f8a22aacf141427b8a2c880f153c542408d811a101aaaec5410a922edaaacc5490a962e2a92dd25b265d553651c850114414ade33892b6aa8f00cc010822aa6134c3c9848290aa8b154c5c4551baa362f62a9ac54f177553860198268a9b3151454554b3afb213742ab8584a4e31dc49384a6f868e29baa4ec4b70d8151be78590bea8d30edc26f48d791ae228aa27c35d06be0372a26c345158d509e9cf942aa84b0b2417f82dea82b1aec26c53ed94de15dc5384aed8ae22bb2642c34719094f9e2a1854916e14ee638c85d2a08f1b2c2a0856f208d4b7e1a392dea76f075406e44f1878a048c27853b58aee260292dd25b277d4ece1d184589ff719d47fd53ad8a8e1782655c4ad19554e962a38134a74313fc27b8a20a72f15442a18aa0a7270b4419b939f06354e462f590bea70f152c2a48b88a6eb0c2488953678cde5f6a9b1c3471aed4d5e0ad95dea6a70d2c8ce534f886a371a994c6832d453aa62b38ea8a64b05149cb530d859632c4951816b1d754bf639491e492c712dca2382cb12c6223297dc16f059625244db81d524954b8e2b58980a5bb157c2e952db868253d2961c4270cbd482e9059426a563027c2b381a6a5530d6c7f590db255241c282dc12920b54aa62b5974902b6505a946c66b268139d62b38e74a5170c7c7ad52878d1e1a4406e52838d1e4e4c241922ea4ff381463e814b1d193dd6339959c905f20bc2924f639e161362691c4dd00ce12ec25c8223043a00d2690c1c50281347e06480d903d530662b2926b09b212ec4934c179a46305c217842d1a3d305e7b084371a41237e46f8c19085a10dc60b4d239a463dd42198f62924f249c0d45279a20e0b8a30dc565013e) (ReplayFast.packedGroup 6 0x449caba59218ab605b44345821859a6082c8fc21d04460b6c50d591da672348c1db83a51f5f3ebc01a591b8a96152456742c3809e0b0ac8cc1150e5d645e3368b9cac0319bc3368ace8c070f041d696012d060b6c3015087867e421ac8ac6c72f855cceb9995149beb0c7c6fa5733ae6643f2c89d48513f16446bfb82e28e7b1b44163873c950f64445528545150d64462a985471735643e324977ab20f2da41a18a96939b086c81843d587a60f52283c9cd0a0e641ac86cf210ba55316a628bc2b2171aec32f590987620c32c83c4ff152d6416b948400ad7b1574b5e5903b206141c27d89e0b207279427f8aeab2032f9c0ef8aaeb0d73bf4c3558358cde19b456d57c78cda277243ad7c7306916ae43a85aab1ff2efc1cc8ba083fb249c0fe95888eff19ac3bf58bd8cde62f2c7ecfcf1b59084e17186790ace1afc35c86bd059e61dc109809b0842249ac7dcaaf0a9a2f9a3cfd0e70f3e069ab1ad635283963e65588553174d453e362914ea77705147524fd1a7763f42bd4c25d2f5163de1ca933cb1eb0d1c19f8a78b1e70edc06a58f18cc2198c2f884289ae330846b88c47028e3722c77cfdf308963b61c293ee86230c4419b52c3a7aa020461992c3006963ae3398a48908b435cb888844b1b3078cc6c5501aa02150c2a78b988d4f1a9c81858e98bae185ac73c48d261563963378b00b1bb63742a8854715bd638e28f8fd7095e2eb2c6fc66b31bd6386b4798d31fbd637e3378ac8ae671b3436897328eff19bc57d41fd80a2625a083c1af020e05843bf81fcb1bb292c2a18a4eb1b7153c5af555daaba2f6e5ed8543177963660ed8a50adf31f8cb7c58d78ce21c4ac6ac6710ce62b52c69c24f02b64662c68c1db03c62aaac67cc4b028e3732c66c34515cd632e4eb854d147963261a29605221e57843428b12b18f35dc3ed5049a0925812c62c54f313d630e3428406b18315acc5fc6831b7d358e0b78d6318d907467f6924b03a20cdac5ec34510e162ee2a98087288536a66d48157029a30d26d4cc4b029e37320b2c09902c9237e1ca81f4841f36a446f8147041d62e65c9854f176107d68b08973225a07d4b2c462d8c5a48bac5bcda7316b38240a28e90b16715ac636517ba2c2151c1a9917ab163027401a587d8cde19ac5814ed5b0fa275a6b0cd611daa30aac57cc811d2205446d358ad8ac6459ac55c1511b49623e1a2988eb1530714a0458a7afc207ac2e946518be61942c52c5430aa22a52c51c66f0cd6279ac50c5eb2dba4bd4332589f86a60d4458344dda6961372328cc330ca202049ea4cc3998662761848536b12f625c493589b829237dac4cc6851485625e05280c51fdd62561d18679083e1284bfd5893867e282ac48c16f0ab612f4213853aa95b036ca56588f867e2b32c46c6b70d6a0e4a81acd2f1f4210dc7c94f038be23c0cc3946519866196432880cd2069622e2eb85fcb0ab0d141a38a5697132e243388673159d0f461c483d126155ea6bd4829097132b8c33a8b88aad761545dc854715254d0e018956a92e70d441a98b08921b25cc9a1890c8e0f1c5c38354c78aaa531ac44ca4321ae2902c43c4a10cf2407ac42c6c50d8e2882c41c66d0cd62e929a5c6bb26963c2ac40c3532d9961fe06380a0b0fb077c51e587b86a62c62c3cc7270e0d5abe33696aead8b0d4cb624b958a9a2e52c3bc2cb1fc63c0cc3b50318d8a40c2c3bc6bd30e63f8a134c26900a955ae213956ab0eb120c3334a1d943a15442a189cea06b17c49ea90350d2561ce20f91f4b05f12143315693ad2614da046c3d3070a023432057cf98e63a1c0a58dfc87ab0f542f582f4af7f19bc336866b15ad59f627f8507171d560e17282232e0d4aeebdf8df69b63107c8e04c8f9b765f3c6474609a576089435e86089b57021cb3e4d61ab0605440a58d6081a303446cb4da99b6236ac6d44df5a67260bc6fa4ed59daa30f2c38c21b1ff561be7628eef048e3202188d39f062146268c49570b0db28bc2bb8a36a42b0aac90a586ba8324f5202ac0550cc1509e8709426b0d34f5480a80550be240d29eac6610cc6020c6194ce584663392767cea5191e052c70f4eb39d9e4f54759586785060cea898d1510596286a0f6d13103d9619601d80390009618e23f85ceb0c32f542bb8be0b05f0ea4c17585f85c61afc26d585d89d23dcac2ac5510a862a921b5c1d506d6485ac29c0fd09513e363428f8cb0a31e8c126584fabce2a12c26c54b0a8a154c54f58499496154c5675847b08e154c2a28a4eb08f29242a38ad2b08b61142a9854514e161165a8854714d5610e5aa855314e94e5e9cb8bb50a8e2a3ac20c5470a8a2a02c1fcaa90a8e2f6aa4fc4a1293d59d6b3a8a5b0a8a2982c1dcab50a922ae2bdbca630a8e2ce2991c08100fa4c8a74cc1750675133e42c88170bf21ab426744f789ee3a6273ace7527f1513619f944c84771c3411d55cbaf6e572c2a18bd8a353403c8d48034b073158c1dd822104520062c1acbd90a8e2a9a99fc54f15a94b1e2a58b4c85bb089499f92c705ba0e9c1dc8fe29f5f087489045e78bce3cc47d750b38a62073c859402599d65ed410e8024b0674cfc112832f25761af416698319f3204b2c17d73105bd60b61a38345138560ae1a28a50939b274427d89ccaf5708941da97aab053222c3f195e0b04f0d341b74cd9875a)))) (q (q (ReplayFast.packedGroup 6 0x21fc7f588870e724a348bd98c928e22af2b66c31f2fe14f769ee9734a16f141c2af86e70cf264e435d85f10be64a542b58c87069612846bf904d072a0ecc85b81f49a7760341a3833f195e0d4cb738a7299f733ec3098d3aad8b3e6c3098eeea187097ca068e97184601f404e8fb9208a52b48615347961a19ac3659346acfb5264c60945aaceb097ca8d567184ce411291dc5eb0cf21564668931708424f64b6e80070f66097401a923b250e3ef4b3855b584ae03729b5c5512e9d4c5e04e83b326e54aae34193d2a50b5dccca4936aa0af5edc2a690569aab108433c84b7075e49a4b9081cf2b69334612f924f1aaa33428c3d1870a82151c528518795e6153452750578a822982823d6ff262e060c9424d1998764a54656c68325550d9687c88810f9e0d94bb787b58d06093c95f45078f6a19ec2fa8d1900ce086428386cb2d8a43e4440887f0f9e3fac33590030d5e46749a9824f2ff20c9cb6b86a694270e54c4547b58bea019c10c85071a325efc36590030dd61ab443f8889103e213c3da904714260d24ca889dc942727245098a5a8f6b019c10c85f52f7e346436586eb10fe207c80185db0d5a141c35396cd0f6a15344e48a13a0ae29f23dacad514262e3cb3e8cad0f69411ec9f8a8096e3097c9e986912a35141e68c8b71208e461c03382190ce21b2c87c9401110221fc42c8feb0c024d4c1ca83470a0d461e33d86e700ce086433886a70a7e461a823cd1900ce086433890f9110e222c39c87e3208e1a9cb8783473055411e2a5855331025a5c5284b719a3219c4033821929ae1a9cc2486cb0ce25004375888110fe21647f5860107324d4c4ba4507a1f22224427887f103e1b2c28380d5208e61345b89450a08f124c84f9047152b15c454a4b718a0e5cfcc838b71195a27429a9c67b0596494412f93529a33346403382192cea19ec36590f92d8a655c440887f229a1f3c7f586830cd65be4a719003309e46749e9824f31dd655e0339675043a088c68c867b0dce5b148a6868325860b3caf156f980ce0864365934120065fe42ea995ead8b088c1a58e0f313d59d603382192f7e3464c0186a70d9643e444088592d8a5be4c149674adf30864cab8600ad8b5b14a7b4d19b2c2019c11180cd043a5e8403382230ce2086436590f9280222042ea88590c020e64b7c86a712ea0b2c12f8e0f2fd23462b7cc06704325be2cb0c067309219c410c90f911022164300839519d56126338806704321b2c87c888110b218041cc9813309210d4796595f8596097c95199552fd200c40bc4067b25e019cc218a83068e43e444587e31d7e2852c21d843325e019c95e960ab08764bc033995d21f24af4445829b308565763369340b2b72ccc9988b40b2b31b3c27b4067b26a019acabc395287d5be63388f2d086a400252cc83d21f123be341978a80cf296403392bd2ff1019e52c86e72df23f4c1a3833f0da23214477916121f2453443f86831fd63704cab8975118e019cbf78a7280cf4db46428dc10cf65b9c0338caea7bb1a149ee595789ee29bab7cd2bd3019296652c99570dce296c87c8fd31116627cb7c89ee94b361242a98a5932af1b44c14d8290dd5296637390f91fa6222c14d8a58b0e7093c7ee58498ce24d02b9fca6306862c3a5cecb9d0cea2bea506d73f141a272abd9d8490a9e154452443398672511a707c2251c1d330e2ad8cc2a9b36134a6c523b803a48ea2f7c6772f6505f6165817c842f17bc10b58418a826102611c5f130e523ce4798c2292ab01fc040833b12a95b6619f96d8afab1584bfa52fba2a24bea655c4f9195520be2a3882ea32f0cfc8cb44158ace105291dc0cb2475164e3888592a84b509489d4c83b29e320a6d7cdaf19a114b60db852caf67036cbea417d80fe05f2480c6d512010b562b597b285a70b4c16a50c381e2430abb3c25f2ece64f400e802101aa655435e94bb2545655640a915b0851654eb5a858ca0ab00c48904b7196e2641c58790551409019e2ab92c3076e019a353c6a721f965468448ad08f6b43e444387a711021ee434e942f1faa0934345868d04aa225440987b4ae2f0e6430042b5856a4932564cabb2e2e2b22ca7c07f010614e2b21cd5d2c85653647c812ab297158406281e702ce08540d35863b0c6174aca4c68321bd651e23b865e863708e418d590d8a226432ca2c565003a249a10bc2d3042d08de11b805487730ee41d3900eb2870fbc1f985caaaf31924abc59418cda19bc56a593f86922b52758c4211876156440a930b091a0364758503984be40e2c9ed76700a23a5ac9dc553088563bec779674b273108461d930b302a1204a03412da63604b41978f9904ba58f2c9bc649286164bec97993585920b8aac0d30f2b0146261649188b25f1b9cbd6992eb267155429b508989fa4222c98cb8d010e2b9ac97d61d059e0b347cc830caf635efc9a056d7af625b5ab63c66f0cda2b0275cd6c71d7156a606295a88c070b8c301937cb25b3bf4c4bd923124e013cc4b535d8d9e4d72be9d0671435433e8679776819b030406682c12fa564ae7de8408b2075eb4798830c805b00a401684c0a8f319f4a3c4d73b20635cac94c07122d60a4a1c2c38532214296afe92008f031e04b374c5fa14a317aa68c34729a1649e0279372ab7f0d14adf5925ae5260f433151fd85960cecbf491fcb247) (q (ReplayFast.packedGroup 6 0x371c21e827ca3330d041a896970fb61f643dc87cf1fd646647ee961706560b143558b4902b658743919821045215ac661519986a25a5c3ec8feb0fb61f3c3dc8859064209ac12797312c3a08648cc815b2ada1abc35596570e461a0c2b5944b1b7e2d24bbc8b2326ca4b6c21e85fea3335cc4b0e824f0ab609ac8cc9922ae63093c1a896970fb23fac3ed87cf0682156c4a686bf058a1ae435e83290f66056c59185370a7619d42b584270e4642ec35095872f06153c5975617843619cc1a082749fa70894b0b8fd31629585e1a893cf29262d2aa41c2252dfd4a162b5961b0e3d10fe8d7866b087e2cbc34c886d10d64d8c7f58a692c361c7cc599656a35f1a0c342975b169510fe4a6843f2e62578a80bcb230a9e482c5974df58a86151c5978df514d137c6288812e9bd73764b0b94129bd310dc80b86369767220443f88311fd64a1211bd30f046e2eca6ecc467085a22526a9c331252132fe3b587f109d211d4bf593e2989f46bcc914c2d827e050400e80c5204130a665f8df109c237aa60fc7f5302a520c3494c1d9852354c60e8c4f02a630b260ecd53183a307a65dcdd91bd637b465d927b1bd1665e1a989f69bb30534ccb4c5face6163a15dcc5f09ca376415d8c30a4ff36a493f579789f244b2224d7970891377eb8e97fd12e6175c6ef59979cee33a4738927b1ce5627eb928a289bbf377cc4f599584b20a52145c28b0579664e107989eb32319ac65542b5855e0ad2cc7c23314a95976b2e96efadde05540a48c34b2e306accb881a8a3bb4774b5459859b2e323ecc28c8eb31b1c9c7fc598ba70610a2cc4c3350556546acc3c3631e5566160a481551879660e26d84df0d6e1c5c381598182b64b92cbfd69b261565f66bc8c4d028e3742c3cc6e130f165ee38b812b32f306a40e1972ab2ef1204349507ba0f62beacbacedb08ea3b8a856d27d215a0a4acb9c2b9289504d6a408135170138b62b599449ad73e6412d954a913322647168899262235aab4ad30f2d2a0cd254ac56f152917a633f85e9043e1832cb8c1c32d514ba636992e8a8930e54a24590d8aba6432526ca4f0aee2932382c6e10e4e1c12a20c6e1288165be33e85e5327165b62f28054b2d715642108176b2d3303496859678d0665962f28c3a90e319bc3428870b2c719bc438519f8906467acb0c2051765655e0ed8a96b2a35a94c34558f867e563a95bc6c5256d63be1d789952446123cc7754418e4e510245dce1711760e5415392011329570e24795c2b293175495f58758bd64a1c06e98750c896516b148722ab0f1594ac38932b27f106cbfd591b876e24ca24ec6790192106c24e9406b20f2fa42a58ba6944f28a42a08a26b20b1084c7e43bd9fca0ef426f48d791ae53a2c77c40d2a854cfec8d933f15c161062ab9840a11f12cc847584da52a30ec3d997211c52073c6e14b95b09a2e52c20c4b72d255366943863c972b5364c208b94b1cf4dcc83987b28c6719e4210904d09364c2c35d9721252a073c31958c9a50e4afac60d79911b5620612e96cca47f096c91f5849b20a460ac15c0993289607e33d838f245d603604e83b30c695cfebc586650d1e5a6a1d4c56318460ea420f828308c15b862af96e12ba20372372c679083e0e8cbfd462183ea1b9cb9f86e50c4151de18f95828c435cfc25086e7063e19e40fa82e50c4232b62b3809b28ed188637381f5063e5cfc9a282e50c4207a40f385f5057a19e4c3592870c9e3c72310c5f50dce07d418f973f05ca188427986790ace1734b338cad30d551d62b3809b28e91886b9f81f50dce1884372c0cd063e6254ac1462183ea1b9c6fa86e7063e0af478c973f0cf207d431085c720151886b9f93450dce0c7c15e867903ea159c2fa989505ca3bf4b33986b186661dca0c87b3098231a437286211e39025633c8dad0cbe47d404a8dc2afe3624478157bb8d7630cc0b69720af6f639c32f573f8cf207d43738c9aae67107c01a56ffb03e26bab7cc16b27a9366e8bd86bb1b355b362ad963f190559c62519084a9f319141f3863ca7bb19e420d84812ff50f461e983d0a68f3c2c634528b861e4afc1338034a2f71084a7c4d9b8ace108461d945502e6366a85bc2190696424e8ce85fa9a7759c480749cd8ce6273268cd09331821cfa50ec2cb16e107d6373885f03e9237e10d8ffc86cb1b9c42f41f58dce141c33c90f910fe3fac0fa83650e521c6c29f8d3a86cb07d487c887f1fd60d94c068347067e4fb4a2d436583ea43e443f8feb11be17ac2838d1906ca0d4ca2d97910ad6075c25093ed0b9a076c2798511143a528268cc1f521f2222c3f1917b06dd07d687c887f1fd6237c2f586e70a0e30ec68c8683096e45340fa912d072a53a482684a12fc5237e37385070cf242dc46f872920364a2c165924f04be59d4a5691a10cc60aac22797c0a51742dc28386e711be1ca480d853f2be61b2c375887f1fd634ee9458d3b0cd64cd2945d80d2519237e373885f11be1b9c1b185f50c9e5b3246fc507216e237c37383630bea193c945917bb01a45841a8934691bf3fe437386791d621aec94a856b0b5e16d4643904d24d6237a85bc6e70d961bac44388630a0e42dc39491670a7e45ec9ee85070dce42dc39491670a7e62b43359732a2f75eec94650b78dce217c37385f50c9e0d8cb668c85216e1b2c375888b0fc6) (ReplayFast.packedGroup 6 0x2f149b6866b1b8a2f8c25b996a864f1f6c137936b17d509be13794b9160909bea4f821906a20cfc887821b0fb61f645f587cf1fd64ab45e28d7704de4a64193815d0d562f8ccb38720a93f52bca4f8ab106a20cfc1b787db0fb221643e78feb29722fac335974f0bf663e433c83bea9730d4419f836f0fb60894bd58bc51aee19b4c848ba6a93f0d4419f94af297255949e497ab178a527cb1d8ba6aacb0d4419f94af06de1f647f587db0f9e21645f5866b0bf619ec1df54b9a95e0d4419f8be90e520dbc3ed983317d61b1433592b720222e9c29f9166a95f2c1488787db0f720d4419f8867049e52bca2586832c5254faa57d10f0fb61ee4433824f0cde1f7c39c8859067e2fac6fa843d0bf61a0cca48ba6a8e71a047de94753039515633f825f32d94f2636397ab17894eae2a093aaa76f1b14c3845e782ea179a3dac66f06922fac10d90310baa1ed2976cecd14854ae6b3a925105724c32847c4fd211d4a1607391a4a4f33e2cc2e8dfea4df596431097fca3c3473494351d39eb23d442708f569d670b2ca8d4d8f8596662215dc2bb1d6511262248d8e985700e40208c2aa35f1c3caf0519d8ae252bca7451998a625c7a89ac37b086644d4af4808aa2f711fc9db50718a2e51f42509634a09f01e48f050398a361612294c5290b0940d67e7981c8a4f12cca9e86830e3a4a7c2068526a02f0abca254db18bca51cc668825f0d0e20546d890451f725e9495197e916e23f9c9c8430d8cfe17948ec825f061a40e43d9993c85e31b5c178965320e13f4e976916490334d6c0ed88189f370894c974f93848e63a279ac2d12b024e4a775c34b131d3b0e43686989beb19cc34c4c19ac4e474a0f8c64b03e10c6e35f86b7063507c60f884b9097612dc35f86bb0d6e413c3fa81ef0a2a1c0ccc1871518324984214866504ce49e20f8d615267207c26d0d755088a172a6cfc56b32653636113821f00693616c32806e9b0315c49e04d5998523cd2688c6c1205e043c87d4c5382965e4a181c0e901ce3a2a023c05f00f611bc8664037806e01341fb902101ee3caa01bc0471b1a03dc8b59021006e0c0c1fe8d5886073e740a98da2806f367c7618d1118a60c0c6c28d8103f2017401b80711ab20fac6fa80051b4249ec6d24df582a634ac03a84371bea1d3c9ed4d9f9f22054c6cf4d8d808e3c9c0a98d8c808f0ffc023916b1e55011e1ff8ec507f60ffc7d083e907fe0fd476183fb1a2201c407581d71f263e6c6979035008e0de403a8da7316e06249ed8303234e1d2c77781152605355e38a8d569a233b0c688831e9d873b0c7e94d119a223bac7e9cf5702a63662775cd111d870ffc7ad4d859dd6054c6c24d819d86054c6c04e058e320a5414b82a7284537d63f58f911f2e236c1bc99189ab33e940a98da69a23075c18e88e10e0230b4c5b48e1863a314c6168c7111c23692638c15302ae3092629cc53028a05346d24c539ab2054c7024c418e2a0af4894875b05292e760ef8afa968b3dc40d341fd8aca49acb068a9d097607f259bc07d0106117a534c053076a506250ecc710a3a31024a6cbe304662cfa21fc14d029e314a1a1d8d517390c66893941882e713eca5c40a9863202a45348343012a05ca1a1c319015229a46cd8172863310849ef40f3812a366a054cb4901522d146fa8181235e0c641a180f3072a190c5a585eb30990d0e33586c51bea217442d885527920d0c55f8cd1162903ceb909295039e15ac2108679129a5594315904d26e62d2424780f301ba5b748258b4a863312dc5978b370ae213d4a7488d711520e54427926f209902a62108559129a10fc2f587b30152081c18c85350d6e1afc25f8309220e649a18cc43f084202a410c85eb0f66093c00386830cf25b744a68583250a4a1cc7e88a3010a025c3dc8abf06920c6221fc1810ba21aec2f29295087e2d222e8c5590cf23ac4c9c443f8cd61b148d7961b1bea15ac1a39140815337d405485d116921b1433583470e261f5442a873921862c547fc843f167e327c0ae96b081532afc33783490cf217ac0548b490d8a086c7fe824f0cc21a0cc5e40a9830217442af849d157e0d2405482bd167e151c50e82cb2c3a0b2c59f85470bd6086459b85770f6a302cb5a858e8f6b19bc1a4959f0f6a3ff250ec2bd157e19bcb2c8363181252c459b45d18ba23f4c59145d1943a1742357d2a30d7a20522e8c66d162a0d4419f85d125722cbc3639010877f1abc1df45d18aa615145348173167d0efec39919c82e72c5480b9199157d02562ad8679084245eca2a81730d7616bc04a40a984d60af4b0b8a69077e0d8cb2c85d1164602a40438d108ba31084a3343bf8bca09ac15e961714d215544a685d1298e595c59187b30c56099c1df9642acaf19bc135842b0aa6021c0548bed1a36658c38e93c68ba30b2c33b85e52c2e160c925853102ea17448e0929f2f6e4c9c0935617a3322c5416596730b0631b296cd1c10bde4bd26facdf5167e15442a68b2f25b22d12acfc34932c54f7e1d8830d0bca524c33e930b23824a7c064849b27ba116c02793dea65713d42b88549095a53a4b0f88a31152205c427959f2655539e36394e6a5b70ed4b415017929a405c5a498210cfe0894197931b1f32183280bd2fb162a0cfcb2c855b0d8a19ac9698729087e405c808443d8d8a19d442c87b910a2))) (q (ReplayFast.packedGroup 6 0x326c46f4a43a1f20d4439b48bb8f3e22ec46f94fd267e366c5588351148615acc5f914c94871e7c45d88df29fa4cfc6cd8ab106a2321a45dcae70a922bfa3cfc8bb2b2260ec38888df0f3e4cfc6cd8ab1069a0dbc3ed87cf31c126560b684bf2e4122ee3cf853f11be265499b948311764bec5f48bdb17d615245218b6097d7520c5bc8a43813e58bc34096ff1486088c10e868325852fa646f89950a7e4cdc45d94832f7a2f6e46f89950e1a027cb7f842126e608641e783952b8522ee04f962f0dc2480c164831d043a441cac1841d244517e62fd85f9043222ea5c1c8df06960d344a48bc4932b26549c3867f17b65c345c193d11f5655625f1c35328152e0e5ed970d11be1c445f18b832c7d2f8e4ca938717d214fc99b8f9897b726549c3853f11be4cdc16486e117d24b5433f8bdb02da2f8cbe98099052a653414b4be98c9a5b425f1c21f044e5f4a5edc6e117ae087c89385e514352f5e3269430932b56444ca4bc5978a636c5a94bc58a924b1a4cac7112e1a26545c1c56b27892656b8688df06a62654aac86d70a7e1c345c1821917ae229c39c88ef178a327a5ebc53f11be1c8434188ef2f162f1647c828103552e0eb8688df25f60d4c1b189952ab214fc99b85eb17052e9e157842730961bf4ac14b838dbe192c762991f1eb5265634288af279523be33d829723260264c40479fa9fa1e7c477834b06a6263ca7f48ef91be55cca4195cb013e1a0438687111d2e097c10c836f0fb638b43ec479f8a7e237ca7e95730d021c6c04f870d0e222c141a888ef0a9215041b793cf0fbe2edc39c86990d065bfc3cf978a91df53f458288df2ae60d4429f86810e36027cb7f93cf0f3e2f6c47789948f3f09643cf92f71e221bf47954995a9fa237cab98b0506a2520cae5809f0d020a549b4821921ae2f6c2f596a511be55cca4195cb240226541ca941e960b4f9cb014ab1958615245634a438dae1c441ad872111461f3cbb798d321dd237e46f94e506a653bca6b871106de27063ec8feb2cf926f618490be91bf5644a6b94ef0f6b1ca44de44139a3e02ec414917102250eae8ec8db084df0eac1378b832582104a1d5cbeb082619ac1d58ab10f6a2f142a886c7068e09bc5c188df2a5e49323dac9c117d61b143da49c19382608c20947b59382104c1d58ab1068e09bc5c18beb0cd6290c66890c317c6151cb7688a30f69290e5f5826f17060b44209866b13820eac558834719a249445f1834b0a8e52c45eb49c18826270436293c917d527065d384130cda0eacc7c826f17062ac41a3976b1fd65d9c12f867b0f6a51542f280c72d4a56da3dac21908260eac558834704de2e0c5f593532061104e1d58ab1082615445e2854d17d237c4c7c4413960a0eac558834704de2e0c2098ba70f6a1f6c3dc8c8d1b551ed61d592ed1561104e582841317d60eac5588347057a19bc3da8219255a2f146bb87db25d91ed62098beb07562ac41a3826f1706270435586c7180660e45e246ab8cde56ca209c3ab156217d4362821b1ff61ed45d343ab87562fa46a48ba70926290c2098b05068a1aac5f5866b282135261d592fc9a473524a294a438d562fac1d589c10e524794521839528422d2e2b28d2294870eac5f486ab17d619ac1378b830e5247945d3970f10d63fac436885926a6500a355c26f17064764582866f068a19dc1d58be90e52483438d91e5178a14fc5d386c710aa124c39c8fe088270eac5f4826f1706641c2a08d9b17c50ef665882cb02d65accc339054875709bc5c189c105960ef4ac683ab065e089416e91032c3a56046b543ab84de2e0c1de82cb2b1a270458282bd068a19bc2098ba70cfa1aac127930f3212086411095bf04ea0d2c1a987bd2856403c5a587df02d6059c1d595632222329ca138a4300e23082355c413174e09bc5c183bd05960cec0b583b128ce107cc81441384de2e0c1658413049e493419d834b02de5a5c5f187d91fd61aaa209c3bd0cde3714b4b95bf0fb208647f583c108262f1436392ee9b8b09bc5c183bd13820d2c6e2942b17c605ac70b86c7178a0f04b5e8f309c2f0d141378b83191a3ffa1decbeb0d8a0ef45d386711c2e093c46f8b05068a086cadf8fff1b8a2f8a70bc3bd174e09bc5c182cb249a0cec1a5815b02de2f8c2a295df17ad0ef65f591e50e2a19ac1de834b1c2e2c1410d96972b7e1f6c3ec824f1c5b21647f590929c2f09bc5c182cb0ac22704658809f2d66237c70b93692fd20874155903491bf09bc12f8b82877b09bc5c18beb13822524926942b17c6093c133816b02ce0ef45e2854311be2c1465882572069237e33586c5068a237a1dec561138214441de4dc5869609bc5c1932f06a62d2a355cbd70aee6512209c26f170615142a78be3178a38b4a2343278e2e1c540499795300909be1a8949f043209bc5588327160a086c5f583c126362f1436397c30a9e51e45d3432786a20cfc19387db06dd0c9ea4f821904de2ac41938beb0cd61b141a8833f10b21f3c428836f0fbe1f6439c8feb0d3e19ecb7f83bf174e10d42fc432784de2ac4a4f8219138204b2137c18104de63e488787db064e2c14a5c974f17d50c9e88787d91fd61f6c3dc818104de63e45d3949f06a20cfc10d8675010e2facb8482790d42093c209872084df0d4419f836f04de2fac3628181293e086419087db064e) (q (ReplayFast.packedGroup 6 0xf2e76d832587c63b920f6c4e522a657320dec32518aa07b40de8edf087639842e291dd1d950c960de82a6857f35ac77342a79dbe09b61fe8ee4837b02e4136843b1cc207ac0de8071087639840e28ddd18aa051c6c1426d8876398405c8d83054e31540a38ddd038a07cc0de843b1cc2360c1538c5502aa3b840d080b90b8e1c6c1368ed900a2228422b828d275d09b60de843b1cc2066c7198d83054e31540aa8ee10b6e3b8c2e3859104da3b7428e8dea84db10ec73081bd03421c6c1538c5501d2360c0cd8e33020a06041368edb08d2017c2288657189e3b249d790b123c63b5a153c071037909b60de80711b0631540aa82711dc106f605c81bd1db21ccc62a8ee507e607b677081551b0506f667b8437072a123c21d8e6111b63b2c0de91e3064906f621d8e6111a2315421b81bd04d648743a98813112a16448ee41bd887639848f18ed711a2315402c80e500ea02e40f68181236e1d2c3f282bf22660a6415387fd04da06f40dc8ee32bf637747198edd02120f2c7f641ed887639848f18ed711a2315402c843701ca01d405c81ed101e20343ff82bf05321ff413681bd03723b8cafd8ddd1c665bd476e41ed912a16440f643259dae01fc04080832aaa38cc764845b064a2542582c1c52102050246dccf711b63b92558d45d1bb9236e1ff83eb1dc249ec76d48d188da11ac7738dfb1dc510ee21d8ddd028a360a21dd39f1562315405c8d8302a610ec770483f817210ee8f783f51db238cc6c18183224a3b8c1fd83e91dbe65d4075859d031e0d3e0388cf6831f10dcaf591b6830b0fa476d40f1a29638ca05cc0b91b3503062338edc8173030406480b9018e03c47308f6d1d9503c670b8c55007203c477080b91a463b7c2d2985b02ae1d0c3a3874d0f2a542c719818f1db22344215842f0309063e70b8c5501e23b8401c985b0e861d346918edf086e23420b1cdab1db503c605c82711db603c467b8163069e3b646918edf086e063a1a7c3f502c5063e07a8e611a463b7c23480df1c52164424c880f0e9a23420b1c0f104e23b6c05c80c902c64c1c730416399ee31546918edf08d213cc06f81d7160a20fc3a7877d0f262044ae68741031e3b640b184992a1610ac2178e33030b5d6476e416380ea348c76f846900be037c60285910b4640fc28d88d1085e10ec76e85311c6606140d781630ffa0d3cbc148d1a7b6360a0c7d5cd0e861fa43a087f1007210dc8fc921d2bf24f6c46d818f032219bc468489f87e63b9241fce6115623152138c3e71dc902e66918edf1dc602e42ce883e81733b8c05c8edb01e233dc138883f9cc203ec765427180ea017c6918edf08d6037c0da827100d643344068b050932315421b8ed908730fdc77242719c5a06d45c186831a463b7c23580df0192301401c8b050e9e204441f8499085610bc21c843b086e3b7476c938d0cb6146c76482a10afe1b5444f8271031e0222582c74516092e0e7738ecb01ee03ec02f868d17053bce28d938c9707398403a8d231dbe01ac3a08b829d8b1ffcafd47d78cb63b9a05ccd9b0fae02e4716cc551c2f03dc76540b98172037c76580fb1cc2360c0a88189237a57326e2cdb11db11f5e3eb8d9b99ee03c60788eca8faf348c76f8ee308d6037c03a8d9b1bba016c0df87fd0ebe20343eb8499085610dc2178ed91dba172428d857f09c60f6c7704d9b8192031c0608d9b1cc260dc7654db187ba3b926cdc0751a463b7c771846b1b3601ac02c8c551b570fac7724d9b9a463b7c06f8741101a126421b8ed907b63b841ef8c55007261626bbc18921564e9a6b5c71d1dad352608191049a4703fc7654c9f9dc2300e1fc8ee4970731547308b05ab9a2ac60a88d82938338cc4d3d39f1bb9237e362866b10f11e7e4d392fa820f2ac433c879f020e237c38889c11b360d4c36b8b052b962f6c1b7953f2aba1f6c34185eb0f72588c3304b0591be2ac49f597030e5127064e08b830f3e1c4458295cb069a2fae36b9077178b287ca9f4b838f3e0b9c1b189c1160a0d345c1968f02b61e7c55886d70bea19e4083826b11be14fc388821b057a54fc7578683224e61aa5c1c79f020e1f3c3ed894093831e7c5588107138225023cfcab1020e09ac46f8b8329fe366c3cf82bd178a5ef410d8c0317d619e421098a106c60d447574bc591be14fc5c195491562041c13594ff1b3619f49f58c9b2fe22f1437e8ff09807041c5c18ab129fe1c3438892f30bae2164779886d010a19e421092650d3d2fae5c18b2d0a922d0a5c1c8df156219e45c14bc5917650c25c1d59119352ac65c196b7020e55cc46f8bc52e1a43e444587e32d2e443c1a58ab0978b2e0cb5b86cb0e2260a25c1c1072ae61c445e2821904364e1c901970d17060dbc3ef87392862191cb0286852ab12f16083957311be14fc38687112b225c345c1836f2b7e1f6c12787b90f9e09f404288b1178a5a3c0ad81a897d30b440b7932f06760d2c12795be97b71b6c1a986852a7d2ac69978bc49177108496c479f96121524587473d8d0637d2083c8df0f3e22ec55896b72ae6041c39e89a7a65e0d2c643856b136d1cf63cf8ab1178a0d44b5b87110e6f1cdc87c4107956255cc28d879f2d6e22ec46f81810e225c3436886eb110221fc3e787c316c22f141a6873d1fbe5a3c4d381072f212d860b7825f1a452ac63cf88bb0d02) (ReplayFast.packedGroup 6 0x704b4381c3244e56147308c5500463b620e0c1950a5649ac05c817919ee112c23d8ee11b0643040e094292b0a535476c8067098a2a4c765867b255e4c120e0c195017205e467b81931dc6112c7708083081a066cb1f8e61016206e462a80e700d906e602496df006a3cec6e040b18b36360c0de837707060e2476c8edb098a13840584195817205e467b81931dc6112c23d8ee11b0606f4b28938f0b9210a40cd8ed91db60ddc62c8e608327112c29881cf233200c401085f11fde029433d86870b5e43a20bccee11b06021402081791cc2038c0c482510e9e3b8c0c98e330a62111476c84c5032a37749928591185d0656b7a922d185d064e0bc8e6104a23b8c6c181890e9e3b8408281af1136074c3be876522aa348c76c8791088a1dec49641799dc2020c6c181bd048a315407095cd02f238cc0c3913d03721d3c70b8ed882f3091420681c11dc614c4809840d048a0704771853118aa3b840bc8edb090a03846c18edf0e9e06040c981952dea40a41e68ddc82f3103412281c11dc6072405c8c55010615f471985310afe1d3c0c08fe702f2043c209457f8b7630ba2bec3891b06061c81a4245848a0f9412283df1db2120c0428ee11b063b7c3a784370302061c71981c3205637742be8ee3270214c4c43858a8afb039423584e3201d0916136824486ff571c81e95c4848b3b6c7708d83037a3b7c3a780e50302061c0c981951c6640ac6ee83cd048a3b8c2cc837e879b06f42c8837f1dc614c42de93f10b6200c48b3971e86ff13942348cbf101a209424c995d0a19094620681c11b063b840de80e3036a06242cd874f03ca0fc43c98ed92192571423a41c198aa038403640f1891217242158d830b1e37640e781c903aa1e443c787971c66398476b874d1026060c7b691db1dbe3b2432d849908da3b9a036cee11dba020c6c18c55007601640de80b900da3b7c2cc846b00de1d043a387490fe21dac41588132b8e12646ee842b01f2070476c84c52b8a142476d85c90a3649ac07880dd053215f420589830ff903e63f88edd0906121c76d8ee709c21a1407c41c19dc201b476f859918aa11ac0de8d83007601bc3a48813093210ac9c6851b18aa3b8476f8d83037a00ec037874110761fc42cc846b1b623b6c2708945079a15fc1bf81c125d103c66c181c5039603c4730406d98aa02e423d806d0952360c01d81bd017210ac2258cf712a206040c481871cc23a54719406d894231544e083ef1e3a3af41ec82c31db633dc03682511c6527067708d83007606f476c806f0e821fc4ae283ca8e9f360c4e08d83008206f43a78c55223e57323a7c4390e9d40fe1ef8eda8e9f3b7c76c91b70e9e1d940de8d830082046c6c189c1820604144e050358106360c02081bd2b9a254421585c92332146c0dc8e32a06302e422680830706560c10a500f80ea360c0de80b9020606fc3ac969d05321db4414874d27b639820dccd83030e04143a08779037205827a6cd831c66061c62a80e1037a02e476c91f9227a3b7c770847b057f171425441b9837606e47718ed7090a0afa716ce2d07f63152716ce2d1db6360c0de80b901ce3d343a087470f2a403c0c0818919ee5944a1485311dc632fc6ee81cb244a3fb4860825f2a21403e23d80b9095206f42c885b303ca06d47714f4d81ce360c01d81bd00dd38b66c181bd07f6315401d80e71e9a3b6c1fd8c5501ce360c01d8e33035e060c279848f081a06f40f283ed00de452c76c87410e8a550c3f8876b0efa53b48e48ddd03a665d2691cd83030604140de8ee11c5a468c6918c549edb360c215844b27b633da3bec0b9218211ec6c1877d23163b2c3ad82ab25413cee1568eca9c5b360c0d791591dbe039c89e8ed9088a146c8a5489b835e360c0828ddd1136315407391b9227a1df476c81611c2f146c222489b9bba360c08281bd07e23b648d187610ed65d9423ac3e51db501b62c884751cc2070c03642bf9e763b2a036c47b01063b2c0368f3b057d11d603a847500be360c0de80b9036a038c0c491a503ca0a643c990c10ede072c6ee84e92d3909466c1804100ea11d402f8591037a04140dd81871bf63b842e28e6101c6542c8e391a50f2209ac14c877b02c2462c28d832104a2226ca708ec89bf7360c0828475037a1384b8c851b088a3b646f5d5c52b26468a4d3c4e9134d102e6d8840a9bb3360c0de81d30392073c6ee8e611c66060c8af440b84e2102a6cdd793225e3762313c4890f35102e6c1840b1bba040c76c8edf1dc206f46d5861d98aa5e4c3a190a7023d102e6cd81c522c6071476c8edf0b2206f462a97930e92102c4098dd91dba5ca4313861d11c5366e76c8edf1dc2360c26280450b9a12240e98d9b0ac206942c7851b0a624e6476e4d9b9cc23b647708d83098a360c0de939f1396060c7194d6b807e616a1b0cf4d03c90d661f88c54818310ac22680c10931057e0db81bd0ed61de43fe90b502be0a641ac82e706420d8476b40138362457c27280130f1d348e1f88ed8989f0fc476f4b8384d6479c7654951ab9a038488d48dba2661d6a468c29901b904ce62a81bd2b9a3c7475e90d519ed004e3f8876b0792004c09948a19b623b6a407c4e314511ffe07581bd10221d14ae6975f19ee3aac86a8eca8ea757e402184373181142e1388eda88af5e4c216837b27ae1d0a21dd79d0a15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c2258edf1b06008c76c81bd030e38cc03b8105035e060c05f81850202020c05c829901ba075476b82a50fae0a8205fc46900be03ac02280be830f06140538451089e005438d85b5185d0616053844b1dbe008c76c846900da3984075842b1b0606f47718179036a16740f284990306204471990c9134e57e2080c0a708963b7c234806d1cc203ac2158d83037a121420c8ee302f206d42ce81e5093206040c1880d1c6632fca488ddc814f01b473080231db206f40808edf01d6029c2328483090a121c76d8ee302f23b9c0da859d03ca06049138c550d0a48aa053c0a700da398400a8d83030a3b6c2e493810a360fa4719914b18a906160538015030a3154b6f81870b6a16b49694187830a315491381810092040476f846900be029c0368e6101d6360c6178e33034a04142ad858703aa3b5c8588ec926023b2a0c2c0a700da39846c181850b2230bc4428e32830b06f40808edf00463b64bc987470f2a11a402f80a700da398407580831b0602e46ec80dd053206143cd8e32830b01dc0d781832509029e0368e6102023b7c07580231db2360c0de80b9180a3b8c23581b50b3a05e40f28181030606340c59227014e38cc62a97930ffe12643a0976b0fe23fac0c28edb197e18dc6ee9471244a3bac7f6418584e200520bcc0231db200540de87930e8a5e4c62a81850f1e06f40118ed90f261d14bc98c5521923b8c0368e61002a57e44d38cbf026720fc6ee410180da398400a83e11c5901b600a80b9026633dc036847b08960afa036c0151dbe142c0de80231db205e462a97930e821fc43a280e900b2005431b81011bba01b40e28e3300ee061c0dd8ee3090a4c1a0c3c469010602e4866829901ba121c3448ee6820311a400a8101037a008c76c817918aa5e4c3a0876b0e8a03a402c80b927c63b8c2db8c2f195238cc14c8077036e4332080cd830202040c5584179869e04ce00a80231b0604cc71981870e9e0fec62a8ed9008a06f44a8842b1e9904ce03a80151b0606f40368ddd02061cd477181bf0266407414c83251db665d4274875901c2058e62a83ff1dc904ce00a806d1bba1cd477181bf1b06040c02d807500463b640de80b91dbe1d3c072818102c611ac76d848310520fa41f38299217204ca0b1c46901634f8c27487750ff64722011c0151b0606f48188cf707b63b6c0118edf0e9e03940c481871cc238cc1fa8c551b0a1d040368ddd197e1cd4771406d82125172011c3ed002b01b4058801507be3b6200ac163030202c41c4848300da005471980231dc606ec6c1810502f233dc77081bd23461d843b587792b8e05846ee851b0852112c76f90a90325058e058817919ee01b402480231dc600547198ee11b0606f405c80a308961134bb08edf1db2166426281630a12143c27186e70816377415b9025030639820b1cd83020a06f44138825214e1dac8d195c703060652058c17919ee01b402480231dc63b846c180b91db6138405880a30856112c2268edf1db257e4bcc96f08163008c7718ee11db6360c00a8e33020a05e467b81bd030237ac8188ed880db008c77180151c6605e467b8ee1081a02e40368edf1d9611ec225832505863b6c05881812f3637ea058c4e11b0606f4ac280671db2131421d95c48047360c00a8e33020a05e467b8ee10172008c225844d1dbe3b64058809f0342315407481630ec50686011817919ee113476c844b1dbe10ac7708d831b563b6cb7887e70fd61fc440896fb239606566ee8193a12239820b1c1830b123982058cd831dc205e467b8023089a3b64262804508963b7c21580151c6604140de80b9016202840c091a30ed21fbc1d085f5243e0b92058cd831dc206f4024861c804712146c180151c6604140bc8cf71dc206f405c80231db202c405380a52dbe06040108c55234644f42148761015a146c8dd40b19b06008c76c8045090a0054719810500ee05e467b81bd017209ac05880210092013c2148c551d56146c02c914b1cc232a414c82591d9207ec12987af0e8a1cbcbc9837907963b7a058c0231db2360c00a8e33020a05e467b8ee1037a02e4051818123461d840b18e61034202c20b1cd831dc200547198105037a468c3b281af21523b7c3be81d3113502c633d818108ee12147198083017206949698ca9039216f412c8ec923b63b5c6dc969331e1008e0bc903119ed00560588ee30a62073c00a81812d4205ea00ac0231dbe3b840bc8cf701623b8c2428531271e3b646c184c5008a073c05c808301ba06f40b18ddd0206468c3b087690f561fc43f796fb1db61724215839d002a064cba3819b1cc21694c08419385320c8413282551d91058e0588ee3039e14c42428083017204240bf91f7289e558a07cc7eb1022472a058c0231dbe05e467b8ee1081a360c0de859900da064c0b1819b1cc206d405880eb03ca1e4c3c7876f2b8e37740e58109032a3b6422680f9010602e40dc80dc832b03ac2cc81bd036a07943c987650f1e020c2068d8301724554004800b01f223440354163832605e467b840d00463b7c0368ee10b3215ac6c19227089a3b64bb084c5151a17348158ddd06fe058a0c9c17919ee0604a658eca80db3154074806c804705e467b840d0172112c0c98ee300460604913942918aa01b40738e610cf6170474a4023832a14cc05c817919ee064c771844b1dc2) (ReplayFast.packedGroup 6 0x360c0de8c550076004400996f68023377476d84e909ca3b8c0118ee08003360c6ee8103002a3b7476d846f001239840de80011dbe004476c80b123f63b8a009c7f70ff640ec3a4857b2d3900466ee80011dbe3b6c0088cf706b2005476e81bd07da07b477040119bba000476f80091cc23b2cac2805108aa481a000c42b1b06040c00a8edd1db60df402f80091cc201ec0de80b9085e10b467b8ed900a203bc10a93fb030238cc0db801101d2315476583f505020a247708ec91d56139400081fb236100460db8d8302063b6c0048e61002a3b74008876d0ede1dec02381610532147477181c91e721234773829f1d960a047644011836e360c08180151dba3b6c237805f0012398403d81bd2d3a4f8c2728ee31dc207241fa8c55007601bc0af8740801300240088edf0b3a03ac00a8edd08e2360c0de80131db6012476c804506f610b46cd849918aa20441f487eb2d0a3b82024c8a1002700440368cf700123b7c2ce80eb036a005476e81bd01720df40098ed9113e3b8427089450fee43243ca8811018246d2009c0151dba0df400480111dbe16740758471037a10b46cd849918aa204402490c91289004600481b5002a3b746c181bd00223b64022801300b60fec1f08c551db6039c0378745008d016e77080151dba01ec0088ed9001211c40da8013017e31546c184c506f606f41f291491db5012600484e1134e13a40998ee08027004c00483251db6138464f4013815e004c62a8d8300223b6402280151dba002423881bd00de1d043a387f11056472476d83e11dc2166c94e4013802a3b740088ed906f600246c181bd07ca0fec76d8c591dc1004600880131c6601fc02481cb06b2005476e800908e206d46c181bd0172016401d80e700de1d043a387f10fca04e43ca829903ca037423e8edb06fa5bdc2b68416809300246c181bd1bba0fc462a803b01ce01bc3a08cbf01e1004e00480151dba360c28e914b06b100466c181810312561467b4009802a3b74004846f08ce3b6c76f801107b23b62008cee3014e005476e800908e63b9c7708d830022315401d985b0e861fa423280b9098a0dec1ce8433081e33dc8a5807d02f1004600a8edd001211bc76d8467020100260088ee701123b5c0d980a71dc23b8c00a8edd00f6360c05c800918aa00ec073985b023a1d0c3a382a10e9a1e547658dc3021237640e78cf70b4a38cc1408edf030644f48718ed88013004477380891dae3b8c05c80490012058c1508ecb1b8648446c18ee300223b9c05c80891dae012400481630542370c0e78e33030604140e98ddd0366029c77081bd1dbe16948548013207e3b62004c0a71dc2005476e8d8300b6002402f8ddd1db6061476f83df1db2131421680f8830b017c23a41639dc60044773848d01123b5c0d980a71dc2005476e807b1b0602e43ab874d021233dc03e8163030605e671981cf1e7603720b1c1b3002a3b7403d87fd0f1e06f48da82a68213360c0368b83246100460448ed70366029c77080151dba01ec6c182a500223b640848cf70082038c0368359023b016408e410981123b5c15281b3014e3b8400a8edd00f6360c0848c5500b200ec073811da172616a084c0111db2022476b82a5014e3b841ef8edb00be313c0d980151dba01ec0de80b901d61694bb191a5102603060c080c1247100460448ed7054a06cc0538ee1002a3b7403d8d83098a02fc62a801100b6002402f8ddd1db603e4216810187ca3b7a07cc0151dba0dec6c18045037a0e743f387ed0fca1d9c208811d0a3606040c194911c65004600a8edd00f6029c77080891dae06cc15280bf18aa0044024c0eb054d004600a8edd00f606cc15280bf18aa0dec6c184c5008a06f486687570eca1fac869839d085610cc67b8049244e5b7c0c0826b23463b2c008930130ae3b2205fc05901ce42e46b54089814e3b8477180151dba360c05c81d5017e11fc7a48ec901123b6402284c506f603e462a805901ce35ac3a087430e8a1f943f4839d086633dc03e8db91dce413ca3081af0362146c7198ddd02fe0424a2791f681f309b405f4089817e02241ac40f187b23b6a044c0e71b0600ec77180bf014e3b84c2d87430e9a03c467b8189011209ac90a8eca81e31d0c85387410f56360c01d81d5017211fc7a48ec9037a01f487195851b7209ac0c08ee730ae004408d40bf814e3b8477180151dba360c0de80b91dbe01b407585a519ee01f46dc8ee7017e315401d8d9b30b63b643a0874900a21eac4098ecb0182029498082c304d63b2475581fb30ad02fe0368cf7014e3b8476f8ee3002a3b746c180bf1db610e476c842d01f210b4b7840bf817201f40ea848901ba0aac76540a780463b8a036cd8303121d3a011c89f0046227c76c80151dba06f42c885b31dbe366c0b1402398063b6400a8edd037a3b7c77283ff18aa5e4c3a087e52072504a00acd83002a01b473080a719ee06243a783e1014e33dc0368e611b0606243a780231db2011400a81bd1c5a10ac1fd895118a9029e0368e6101e23b8c0da80a708963b7c07881790302029c2258edf00da39840788ee30b3a11ac05f8edb01d610ac00a849907d21ffc62a40f1817e3b6c0368e61014e112c76f80eb002a360c08083e91c6631548a5851b225603c20bcc06d1cc203ac0de8ee302f216740f24101839e189a05fc06d1cc2)) (q (ReplayFast.packedGroup 6 0x1454279851113ae087c5208a3d0cd61b1496f421f8a2214540118a3d145e087c51b856d076a632c4eb84f3119616144f5866f0692089c41888512232302c5f98183226642f46004227945e1b5451e8a370ada2124451909f067a2864a499898843f0ed406a42158856610a0fdc51503db0c7cb404173875e158c28897dd22de3bf46bf93fd247a4fa46e99242804713cc288817303f628e410a8a3b043e28a49de888110b219ac300839510fe3fac367802303da1c7a10fc1730a2213cc0fd8a39042a28ec51493bd10fe3fac367821900461c7c2b595cf096e4a54bee8066804728a49de888b0fc6221c39c8023221e2812011c68d0d161a0c33588d911aa4f4c4f291111fc24cec011421594524ef444387390d0a5e9a0fdc51102e60ed44478a3b292a07b606a95ce82e707ec1da84f30d961ba443f8feb03da47ac32482150bca54dcac58683142e30ec0b98a34842b14445078a2d1afe573ca4a41fb8d9613cc3748889109e07b428881fb0cd608545078d7f2b9e289c39f836d2a2908560fd866b09e61b2c374887f1fd607b4ac582151afe285c2f5821f2a5627ba10fc4f30dc652748cb82d113f9085627986cb0dd221fc7f595370d1a1a0cac5857103f619ac440883103da14442c2821f0c420b9c0e782151469087ea9b868d142254ac0e74215a72a17ac2798563000e0c3c33c840d1fb2188437194f9047251bc10a83f92a425d244e7809d305a606a10ac6e31f1218ec17c83c50d8212ac41141fb89e61b2c374887f1fd6220441881ed142a28aca9b958b0d0628fc0038d7f081a52d20f6c4f30cda1b2c374888703cb1ce4b8741d3859252720e7c4fb24ae44642b684b30922125c296935c83970bec09f41c58aa619d439841c194325d2c4eb41bf86a22b320dec2612a2106ee1238dce837317ac72c40a981522cfa0dbd28727a500962888024834314cc7f341998bca205410f82272f5e109c01a419586a234620c9d8f1295a1d520c6c4a5210905ce367925702e6123c20690508317178c30383db1e2d061e36286732011061628a97f682f3450c46d41638dc21c220b0c34b249e5ff209cc66b0cde19a438781391242628cbdf8ae30a0a1b2c37588811116205c41887e3223a46bc1b7910f1d9a41ec55d834b31be294c164924d066e02540b3826502b62bd47e7924128924fe209cc66d0cd61c3c09c86cb0dd6222c3f1836f221e0d2c9278b54827304e436581630cd6058436586eb11161f8c44387a7144204e438796ff06ea086465a41638e1e526c88e416182720584377888b0fc626bc0eb817882bf12bc73a41398272057c0b086ef110e222c3d387e302c61b2c33581851542076c0bc41858dce1c3c3769663223a0864c1241798e1e0dd20b1c6ef11161f8c335870f235e0dbc88789f90696263c50341618cd61c3c28286cb0dd6222c3f1910f06de379c503415f8cd61c3c5108a8f0d961bac44587e31d7d04e6335815f027233449d097ff1a31057e3358cd1140e0d449d08d1882731c34282815f0dde220440b84cb0d5204e20afc5050cd6045c6688d1906a229d209cc5050dd2220440b866b0e1a12b409c839502be134209cc4ad09561414335813902bf045c54c41398dd219ac444884f11021e1438686690e1e4a54b90904d26e655f42d7815b010a06645534133878e177430a411d8616184c9aa87f882131924093410588ba363a080c099052503c62af92ae818326c463a40898112564406040ef8cd65bb43d187db04925c441b74089965203040448ae101de2eec33f82252e7203c2077c08915c2041c594866b0d8a5e145af80ef020209fc6c74101820e2ca433586c52f0a4af45af40ef81122b840838b290cd61b14bc28b5f281a030410c80ef0c9604040448ae1044a2eec08282db1e39041633586c516520224570810706a63cac9e3836325722a32080c0c101de0c7406080f98c963c72078cbbd2d3e2f8a077cbbd01122b8407793cf06960d444c78b5e81df2ca45de808915c208945dd87a925e503060608bbb177e02bc3108b870ce22ca41a981f501122b840839335229a0cfc341930d16bd03065df80891f362b8205cc351229902be5df80b916be02bc52140b9815e0224570898f06961cda057c08915c20d1c19f8a8d16be029e9869329131d02260448b29014e2d7c1a68107015e2eec058c6c52f8502be0448b29014e2d7c1a6834517d5029e33780af0cde02245948345020e029ca818b290d8a2eec3238bdb1779029e083834504d60af40538c0d0d55029e10c821b28622eea044c0a716be02c4083831d011102c633780af977e0d140839340814f0d14083866f014e4d045df40a784d6041c18e82bd180e4d9a044c34504d640dc15e8219180e1aaa03fc34500db0d4ca9f405f9fda54ecad7853680b75bb4c284051827a043426d404988d237a2023c7b90cd60d1443d911104fa5ee40758191031d008e075875f234a204c9998498802b0b5431795688027122c240840080233bec7e586131f6d00264b98503045d00060008dc500223b846c1800918aa00ec00080151dba06f42628457064a3b7a008c271000100266d58001801239845828edb0012398405c8ddd0022000427484e51dc63b848bf818100e233dc1fd874e8003005476e8edb00025bdc00a8edd06fa11bcbf987f28023377476d80151dba) (q (ReplayFast.packedGroup 6 0xc6c02381cf063a0b2415e80ef1d5a041c2a0937d140507fe18d8047118a041c2a0854b0a9a280c4fe89c7096e52a418b4133802e0c6c023813313fa152c249866d039e191cbbd82bd301665a2099d493002f282418d804708ba1a14369816309e60c6c02388c3117e3c6c45188a5114e22a440b882110ca1ce44278e2f004627fc0838a010d8e215c2d484ad188a04cc25a80452c3e177c3d0861703fe0bac00b44718dbe422a233c6c522e9058e233816313b6073cafa846fab2227b2233c31b008e11762b88a0082c70c6c02381cf08b2281c0b1864b14121a14457845682c7073c22c8a070636011c0b189ed045e0d8c7d2866b1e5644a4b548e910b36169496744598c9a182222bd4e914010eee2b092d28637073cb0a8a090a2e1c9c83e822f279d074e0118fe4839f11743428a090bd6119c371831b13fe073c0e98a02839f0c6c4ff81cf14010c6e22e8685141217ac3418459140e115c4408831102e2804505889113fa30ec0038a03081a15dc1dd41cf8aee282c22b887f1fd6420c1a5846705ce11743428a090d1a1a0c40f88811062280436588c50966073c0238471063611ba238d5272fdd11be7858023076e332218dd51d09e20c6a234c55d2f6a137a233ca0b08b2281c22e868308ae21fc7f58a0113da18844fe822f06c66564a95945b13fe011c2bb855d1406017c18f856b1bee138c011968888bb115c22c8a07110e1ce4bd344599416116422b8881102e119c504868508b9119e33b8a011416223ca49935913fe60044fe83951279117622b88870e72581222ccf9b13b5115e87c8a0a88ab19c442c839925891116341844488a3087414b444ba8764d7cb02444586b655ba21dc67b27621b7cbc58ba7245d10e647985130e4e157403193392d0249ac54e82db28d20094b0682311b4255d40fe94191dfa1aecca18167047e470c3334417afba104eb408a9d05b6328a208c6832619103e388857109ea5762205c859191a18021f6c64d26a2382c8b683d087cb563483340c38a8a12cc2bb904b1e36228c42c88310186190a1ecc1e31fa50666bd6819883cb070c0f241338db204ca1dec6d700fd00a601483bc87a3585483843cd8cf666521e5c55f09390ea634083a8878f00a482a43c58aca64721bbc34506ed0efe25e93428397088c707410b8216072a1ddc54324090e860e68d52801b1a3c006408d8bda02321cec67b1d61084e95e821286ff19f4a36437b8cda5c3a1bcc2f92b010dde337827886db17c41e843598bd619421a7d1512a890d3682d86b12bed0cf6b48906d26fd0c961a883be86471f3cc394317af766132186c35316850c2e0a38e1a85f71a84a9f415d82ba5f2494c42dda89e263a0afc8171062057a16ad385008d0afe10c9400856f1b6c342807e83171c0433b818a854f1bac44088870f721ce412a42a1874e4d6214fc66b322d09c61dd8563003109b606d842884070cfc38987d52db255b494c857904061eb20ccc1990619089e210867931421564bad822930ee432c99385e70a7507166b082ff315d06466f98c67028e365a092d697068a50f43ed406586920712023c04703222de4032822716f901960c88b79008e1b9c0fa8621024a2d4c5bd867126f2538c1ca839904320194044419183223e6c1128bd716f906460c88047161e2b1ca26866f26822df447980890d8e540a0c8c10725b65a2c6aa96d6808f56445be90f91102222c3dc87e3008e2de4c978f9b04322b1ca2691110cde4d0413e810703224b6c5394047ab222df487c888b0fc6221c39c87a711021b2c164895b2f4e19ac3948f2d2b421a0c3458b7b0dc617ac1368a051d9a29cc1718219222a40041268047045a0e540348ac729f219ecc0f991f201a4514917426dab222df416495d70cd656845bd86e321f2221c39c97a70d161a0c3658f2d11161f8c44091152002011c1168ac7062e0c4cb34978a84c30b74326922884ab219c50f960484a3191cbbd422784a2089a129c6992c6221aa092cb0f16fa04945bc8f9b192e2b1a092cb7d0bd65f8c58786d112b6188428386eb229a049444586830fc65a5c563867b00ae197c1578645071251da128cb0f140a2da40948250844f2c3c5bd82330bae089a128c64b2fc60d8c7958e09048b44a40a04227afc64ba210fccfb1aa1063e072818e83cb066cc0b418789121012011c5110a2a008c51e84f3043e089c0c38245143219b484f884910b24b6cbee81e519322902122c1870a220ebc0f2c0d50b09061e10f85110a2a008c51e8a2f09e6061c5059447146e150412281e531de27ac337825114821b141a2889284a34b6c10f41e58046145410f81871416511c51b8511147a28bc27997a32a865584206815b0d5e094c2b285f52fba449c104822a830f008c28a82270a2228f42798251081a061c51b84b7252a2864336909f03ca21320c3c227043e144428a8023147a28bc27984b30a82550cbd198ef13d60d040c38253a5b62902128c0230a2a089c10f8511147a28bc2799269146e150412288a904a22864bd1909f2ac2212496d8a410daa1c8c19192b684a3087c2b2851500460ebc911867913d61164337834107f2224c8f586c51481091628a8023145e12cc113821f0a2228f42798837109e427c50c83af0cf25162113c0230a2a28bc28885711479087e0118515145e144451e85710046) (ReplayFast.packedGroup 6 0x35a43b18e528c3719e493945e1865a01dc03a8079199e14bc802865b199a338c3098cd707c63382293c9050dae59aa1c3d5f5125d0bae1bb82a9abda444210fc39913710806196820100ea01e4685865b043d080603d80751a85057e66889770ce206644dc406580ca5644137406582be080487c888110fe20c47f5806505520bac1a5942b1292056c57b852715dd0bae154815f0402321c2b58c6d15ee15dc57742a9a1f2222c3f1960f02be0194c97821921f222043dc82c90551080610090f8855326b419a420182be0194164888b0fc6057cb9a836f06960cd4127992f11021ee4100821910cd057e0af8f9b21f2222c3f186d9147e3b34556415f855243e4440887f10b23fac376861b1f3609ac3738651147e2f042a1850502bd0aa67cd838717a60b2487c888110b23e6c1c382a8857f1b2c9a982bf25790aa65168b910ce238445d78ca3062d08064f48ecd14a901960328aef21f2222c3f182c900ca221c3d386e70c9e0af4516911105c60864c128d9680cb43e4440885905920e1c10080650db617842bb870d2a021514c278c8719b22e8c1a58ca51e690196100838721f2222c3f1888300ca1ba417584ff055227a2374c6710ce62b62175c2a915b265649998ae512c62952154d0f911161f8c4409111068a086c1758be9087a2a12032c6c316022e8cb4b8065069625245564201870e43e416482012e6a1ba436d82c90cf210842e886bb0d6a17cc6d785891e6a0aa2374c8810f72146c2f091fd0e1a151c1278a552bba2ab2100c38721f221fc7f5888110620b2407986db2a7a15dc3418c8706960cd4a15930f02b64e4c93186b5081a080236dc88b0fc622043dc8af717be0d14b124387a1f221fc7f5888110b21b9c13583870db61ba432886ed8cd64d4c2fc46e990fe3fac208953c8db70e1c87c82c919a21b6455693ad17bd1b6687c887f1fd61b2c1648689a6a60b8c10c866b20050e1e1c38689155a2e8cb53834732b90e1e16490f905c6088c10e826b1ace1e7c36c83170aca00a401a90fb070e205236cc6e72a0217845db8b9932b21942344d0f910fe3fac36586e704be4d4c927867b06964cc4ca2914d0ad615dc341930d00ce0864111940127aa2e64a638b9e8ca309bc580879f17bd191e35d84bb096e12e42ee9955305600d2207c1f5081e1b9c0f6462f867e609a207c6cb0dd62204083840f08cd1336567858f1699103e31081f502e60cfc36586eb110221fc4448feb109e103c26680890c5e163c4b990f316b518be55a952b15b9103e19f840f15aa163c023440f867e18bc2c78b4d081e2d3a317cacf081e2b42266c6710732133420580468c5b163c5a8461d859648d22c7c2cb2571130e9e9804682e7163c339826b0dce130c30e862d21f2220442c862f0aca17d41648ca52cc6180c10c8efd124e180404d839502e62a72317c62d21f2220442c858f0c3a1594261867304d617d437382c9194a598c301992c8c5b18742c7826b0dce0c7c66c41fb83f607f230ec6730d96130c1358c8521fa43e444587e3110221642c7910f1b8e5a2c1ca80d48987163c30e85f5098643e444587e304d61b9c10a862d150259ec4e4462d8e5262b217ac2b905e9130e13591510b1e159436584c30c3a19cc2fa86e70c4e161495e82191dfa551c394920d315a648c0b386eb2006220444385d910b21ce43008395153a04f4011862d068a53dc38e96048c5b0e5495e8c870696493469d865720e6012cb3390d903e6083c06f91a7000a331c0a38c1a8c4f12dcc48816f111a561c7dc458f868a041c339934088c7159c33c97fb08c6026c2c7461da1f2220444587e30c2f0bac88842158c3a085410c8617068a43e421e88808c3b085410c861703ea1b9c33894e30c3a294452a86cb21f2152c26686e321fa2224c09884f26fa10ec8bb8d730b51187633882150432154c1a386a68c2f10acabd950d0c2e294c5ce842b0d860dd43ed97bf10a1185e33a842b0a0f5434283461589424b72303cd8b1bca051c62d45ed8c5a0f5a2f3cfd132f9177e39492d28bbb00cc2d9c67b0be616ca2ddc0810b1516ce12e858a8b6300d47dc977e8b5b039c633458f81065cca2c5c6612dfa19922c4d30f0f02198a298d8d11da910fe767843f0a61161e029804b080515fe2eb89cc8afb3484a9d85ce8af719349644291855e50e41484579891247fc325902c8a6330f40ab8dd68a5b0d6ca31401380264be214bc07123360a5a285cfb31f8a14263098ef6826b2f5409a8be08a0f55ec9a044fbb14a2a22278c07101ea1ccc80f44b59bde051c6314121898a048428784a5905a1da224ec9c52e9a275208ec2a302391246323977c88eb0d1c8c88ecc88df32ec73c8def028a365215dce5d0576627a22eca3f13a633944fc44579dfa249a21dd8d91386077c4f2431b8e3253ca18bd33916950bae1a286730f725f7cb7641ff82d6308c6198679208a5d5c33041e583ca066c68f4163ad563d1a099c1cf02661b7c00b41338266601c38782eb02c60c6c02381cf118a19ec0ff88a70e720dec34f869913fa123c341900b2dfe0c3c65686ff2e0d07fe099980705d6005c18d8047039e23140ff86832b2227b4117843b2dce280a0ffc31b08ae011a099c133140e1b140e7866b03fe540c23742eb93b60c6c02382eb13da1174afa42eb93b6602c0998a070436)))) (q (q (ReplayFast.packedGroup 6 0x1ec03c92f91a09061603a807b0c46350a05ac203016905b6059800b000602ac101807500f6036c297817f198235048738d2702da122c1568d3482db01ec03a82008157080c00580b3000601d40b680db01b2121c2418367030a02ac0bf929127c2197436086e10dbe0a1c1968fdb05ee04820b6c203001602cc001816d030a5704131807500f244e467f82f926d244a414042f980f201d4ae0817f197234242e48d03055b13a406142819fde00c480c89af0851098e15687b0830b000cae0800b030a445c3d841858006080c131416d8406002c059800300ea196c0b686e10dbe0d8c19697291fb602ac090817f030905b600580b30cb605b493e80ab25224f84b4640ab8406000c03b807519be02ac671416d8cb6000c0b685670352000c0e193fe830b0bdc143416d8406002c05980030b9210a4cc58031050205fc6e98287030a05b217bc0c300ea1c7469e84e919950a1e03a8d2d1a4a32f427489910ade2632140c2030016000c03b807519be338c38e8cd505ee334a101c0b30b09002e059800304060a0414395bd00150a1e03b807500f2031406c8167199e4ac47b8942a8017000c03b807500f2002c95340ab8e3a3352005c20323ca000c0c080ab001601d403c828706664da46848cfd2d520e4437f8ce7197244246834287a47e0a1c06380db069d0a1e101807302d651ca140c67900e6248c9a64203840602cc001924f017a097cae083a10502662cbe086e125c10a06ac894ac84c701d403c8d0d1a121c7467f4203800601d403d807904be3412100cd45016b1c746a040b396c202cc001807b00ea01e421096ff1a0a4bdc68a40b38166156c001807700ea01e410080b5034e333cb698cd5050e14bc03b807509261094c298cda8403041c03b807912de011c044866d067e4a6436391ac82db0d4402340b58cf6156c00180b51c5205b435d964d0cba098a0b6c0b51c5205b405982032c9a109c03980030ab619ec131865b018e4b4c03a980532e20c9ccbd95ab1b1a5fdc140972932c2080437d840285031b7ca3d86c127160be46874263b2e20a4a101c00302d219ec856855b00f601d42998d271a82030c91e807b00ea330427484e31a6a34fc1f38d4281870d444ab40b582d2156c00180b48167156c00180b302d202d425b80c32c9a156c969867b016605b44999971064e114487d40c3816605a42ad8e29016b07cc0d540b38ab6069ca0b81c93081000e04f826b015602cc05a80b700ee01ec03c80c3000606144b7899d008e19b42a2929904061f4c3519252830b01dc03d807500f21372001c0032549030e001809f0ab6030c0c2809f00ee01e45b082630b6238f4728828305020ac4b6a88ee8b6301dc03c8493129e4a643ea88ab22ca25aa131c09f04c6124c143c351129d098e03b80791c7a0a1c9d88e4f0dfa395a0c2d2d72b525ab2061c0030132027c4b7866d16c2156c061807300ee01e4023833f25320d443ea88ab2c8a0cb421385eb030a330c184856b217e597c49f41858cf601dc03c825d04c62fdc71b96d50e26505c08340c380e601dc03d8bf90a7614e425f84b7097a15ac08385b12db2011a001c61b0e2a030c001816902da024c04c83590cbe199412e8dc32d99000e061819b013e09ac0c0807700f601d403c818502fe000c26ec1b7100a49d44a7896d20c24a620dbc07700f2436c0db929912b106de82f807700f6148a001c0ab000602cc05a80b700ee01ec4b7899d008e19b42a282030d8e2ffc5fa932517e10616061861b0e2a02640b5817986b22052061c5b30c3630bc96b819b01321b6c06185332d9a40bc37886f30029030e36d861b0b660a0cb1e819f0126026404f81b728ae01dc061895d133e264c1a895de818717742e4828325ae1c54061832d0dbe17acb9f8d110c96521a061c2190c22030c9a584dd09b20e0c0c240c38da6515c03b807902f2030c2b8966b129d06de049809900e6059c0b581b71d765e9492740c380f601d42eb9371073225f4061897e8db7186c2d982832c7a30bc38a80930132027c13580ab016602d405b807300ee25bc14f89a90d8a1b6c4ce85450406011c0b381b7065a030c4c846db80ee01e4b1f816f0a665b349ea8047205e1a0c3648e928b67186c38a80730b661b660498099013e2d840b3816b04be50340db85dd06b265422d9c0730c3630bc38a80930132027c2d992d70e2a00c41b6842707063fbc36c8281290e1bec14b84028db344a4b9145b38db25c8c2d996cd22ae10a22d9c093013e16cc6e08169084a478480a46d98336067c04c825d0502197401a8ff5021e1b0437886f51e39194694c894e8c37067c9694017ae82005a0bcc99312ae25ac4be83990a9e344a090ccf91a9e184c69c4017a4e6158439396150a2e186c21c80172b1204840bc90e30336174a0bcc56100f601d403c81ab03d234140bc8d1482431c9cbac838332865c1433b86b93221005eb0a861b0872145cac892730ac216440c0807500f2005c0d480051fda048432886571a0d1946334807500f2194432b8d008ca301d403c84c5121e24d41a98124824301ec03a8d331a7e33040a48120802f145c0c080ab001601dc03c96df002e066c32886571aca38fc71c8763187d005e28b85612e7a5b7cb0a832d0a2e5644966801d1b9604fc60e88bd0a5a005a328c0ab001601dc03d8e551886) (q (ReplayFast.packedGroup 6 0x23fc055800b0fa622a404a949904be1a0c0788192836f52b4c7840b58156000c47e819f106e02d20cfc07700f6498c47d40b58fa6067a002c0ab000601dc03d800511fa148c05a883911d61f540cfc095033e002a002c3470156002c03b807b248a077c3c1878b20be06dc3f08523000a067e18e96a0800b00141b8419980f601d4338839929ce2024c9d41858d8a635a0b6c2cb01b7097c33d92a324a214ac1a593490cc502ae03b80790156036c922878321b64a643c488090f1a15341a3800300f601d493a815f02da33444ae85e529260e720b6c94f033225c20afc6c528d5036e055800300f601d406d8cd111e249d44028feb249e0d2c00190f311f5036e055800311da02543e787db2d22078c45a40ab8cf6002c00180db19a20664055896f135219c447f83470aa61b1403d807510aa202422183950732035404440db8cf6002c0b6804701571c9cbe64095800601dc03c929911d9002e04a80031206002c2a889890aa635fc4bb400b8006240c1a3807700ea01e4055892906ee1efc3c5800a815702540018903068e036c055815f12ca005c3e787db2219036e36286c713725eac4c440ab8006240c1a392930006240c1a3807700ea002a04ac003120601dc03a89a30a8e0d1c00580031206151c03b807b0f06417c29284b31335002e0cb81db11c9000e001807b00ee02ac3db905f0016036c4d1400b81561ef43ef87b721b6000c0c28929068a002c03b807925322594337809512ee539c4c494c9067102ae0018185015624a20c2c19f16c2000c1008977033e002c039807b00ea268c0c28545106a20248ec825f0bba26e410186710132110c1cc8989043f14447f24203830a20d44048003040225dc2a2807b00ea19b42218395062e4c7c10f89888403067c001800b013e520c4dc820113460614419883510b61ce474b82190cd64bcc34c92ab0659080604f807302de4164958852f2b82079c20c95b4833f000c4b2816d82da005a0c2c00300ee01ec06dd2631335005e03b80792531002e00180171252002c4a589b300e601dc03c88e503c6036c4d1817f0f9a25920bfc8b11962096c18482e881b7000c4d988e503c601dc847899a81870d1403a80790185005e0018345136601d403c88e52aee1f6c3dc83768017000c4d9800b125257d42b8899a8017000c1a9800b13460b9c03b92fb12ca421c0f188e48007005c00140c38cde510a05ac353001701dc03d852321ee5b9a002c3531275000eac8800b059602d40018073018605ac16f92bd01b6001436f86f50dee1be48f2817f024e551cc889419009646520bfc2cb066a3acca5696272bfa466ca0e40db8596159428a8a9d28d229a41d28c33066a3acca5682f4800b002c95e80c302d6059c16580b5000601cc03d8075000a036c0cd96a92d9e07cc3fa8eb301fa099c88384633316345206dd2bd05960b7c0b581d100e6036c0bf819f1b9630cc0c2833523ea589c05241858596099c83991070cee4b2c8f5417f80f601d403c8cc119da34140a28333117a0d4c69340dba57a0b2c0b58073270605fc9ff998b01b63acc32e93ee82ff05ac16593831e62372c8398d3b03fe52b4cc540058016030c0b582cb016a000c0398075000a372c634817f270613020bfc075000a01ec03c8d8904ca428c6c840c380160b2c001942b2496589c90d80bd0e321c5c6e59388816b002cac880b38596358a005d5910016000c03d807500f20d8c059892f06a63c14693955b1e4502ce001807700f24a643ea88ab016624fc8b28938816701dc03c92990faa22ac3e887bd0156246ca958910815701d403c837680175644055856b000601dc03a80790166002c1c340b380ee01e429389088157000c0558079016a030c05980751a12066c735817f03c6230a0bfc003018602cc03a8079016a34240cd8e6b030a0d440bf41859236078c45c40c3800601dc03c80c31236242494c87cf0fb65b2c45c40c380ea01e406180470ade25641bb87bf1016491c210894e8187030c0bfc07700f20d04195816d8f9e04863ed910e81870d4cac88351125d02d605980030cb6401432e80b5018602ac090816d28f60cb4b948efe82db195c0cf871b0cba36dc0cd86fb0dfa3d1474285a51ef9048600180b500ea0af468d40c3816a197432d92d700ea000c8028d4d00ea51ec1f18121065902d600180b50cba196c802947b0d0a0cb205ac0b300ea000c05586570cb602d45f780c3091e05b467a85970ae21a6c488416d8006195c05580b50186197432d900500ea067480e96d32bfa34c461d947b02fe5ca417b40c38cb601d46a385990b3a352c67a819d0e361bec6a840b5800602ac32e86570cb6067c0cd92d70e3636dc05a859d0b363f1437d8fca816b3a8473e85990df63a9a059c0b30cb602cc001807700ea195c32e80b519be36dc72340b5816a030c96b807700ea3382061c00325ae192c2f040b58166197432b800300ee01d405a8cdb1b6e391205ac0b30cba000c055859d092602d44858c3b0ade245205ac07500f20baa059c07900ee000c15e8e34815701dc03a8079008e246c005d2990fa21ef41bb400382da000c055852f00ea01ec03c8d05001602cc693909522e502ce03d80ab00ea000c05980b51a8902ce001807500f602ac005852f2272349c0b680b302fe33041018d41018613a469a818500ea) (ReplayFast.packedGroup 6 0x1ee473866f0cda27ac1d58a1880f30e64205886d06f501ce473807325b6290436297dd0046005c10c926b13d607f4b158077868a1aaa03aca2f0daa04ccc498351278254fc2b598bf30d901ce011812e802f5f74b4082db002d01669db8a18802f1dc4171821d03a5003e10d8673068a1f8c3e0910f06de09d44df81328017017402c824a800b0c7c0004003800649540058017001e001444587e310621ee403b807b00ea01e4039896306ee2454931891080e701d403c837711d23b3445c400f802e4af400b8005043a5a8416592a3249e0d2c43f8feb106202ac0ba800f016e030c00180730ee2087478586c10bd60cb436685d504325004841896d0aee25aa061c0031f3601dc03d970b24c6267a05bc0730ee23c2c6bd400f8602003a055d6a104be0b2cbf48771249e01cc75d93470572200a00bc005000601cc0558f9b002e030c10e82231e1608643e780b710b2000c03980f1075218849fe9391072a622c19640f18f9e02dc418885900ee01ec4a7867112ae1804931839501aa2562061c0030dce598a055c0ab0f9e02dc3dc8075002e4d9448440b780ee01e40cc40ab8f72000c03a8079325e086400b82731211005e3e78016812b19e420d93dd0cbd003eba28002800b000c0618005001e02547cd8984812b000c00780c312d2188443f8feb000a1f3c03b80790d964a64164895324a2097c055400f90fe3fac061800510621f3c03b807b24820254078810f001e267c001807300ee01e410e8223253218844ac898f05a2097c1a592a3184600d40b588d311fa141465b400f8cf6000c373807319a2087411195f306125c8494a817727b248940be8729252a108405b807b00f257442da85b90b7a17b46d690731e1e378c7848f0d001e39a20bbc4210cf6000c37383cf0b5e326a087c7cf000601dc03c86cb2532253c12f80ab039503c603d8077106249043e7800300f203c4033896d16c21942078c07b00ee20c492087cf00f203c494c92bd12b103c666896ff118e10842ac972102ee043c1714095800a3e6c0014005906201cc03b807b01e217940028219030a490404a890b122a1564cb287b305664bd4079822732dd025610c87b9012906163dc807500f209cc48740f18f7201d4078818526ca243a0c2c0f10f7201d49b2807b00ee20c492087cf00f2242c48a9299121203cc474866b26c503c63dc807500f20ddc48f40c390fe3fac00186c301e2064c2a78197018664bc48f83452fc9030e3dc8219030a247c03d8077106249043dc8219030a245421587cf00f24a6448480c311d219b49b140c380e6030a0cbc07b00ee20c40c9924108561f3c0cb800300ee01e4c978067133e2d840ccd29912b9065e03d80771062064c92087cf032e000c039807700f23e6c1118161133e56e494c868312ba3aec12f82cb1d31065e03b87cf000601e47cd86cb2532257412f898f01570d2c05541938f72000c4c2992f043206147cd890e830b01d403c834504f503c6215887f1fd6201c3e787b9000601d403c867101e206140fa89351fbe52644a986830326243c1a29248832719ec12f875516c206da0c2c003100e03c4338888b0fc61f3c03b80792532254c0c281932682154c92d88f483270d141a3890f16c223d20c2c0030ce221fc7f588830d8625fcb758345057e243a0aec395062d03c603d80750ce24a22061d921016b624479840ab8e4251c4341978b06590256337807500f209da005d0f900050016c9780038006001404a8347001601dc03a88b903b602ac48294cf0fb61e1492281971236151c2a889152536243a055c095000a000c45c81db068e002c03b8075063a02ac48d944130f2243c27989110aa2045c25684cb0f0e065a055c005000622e404a92450f1a214c8448910800702541a3807700ea01e400182a904f21c340cb878b0fc24442001c003012a076c45e807500f20d4c3378124800702541a380050016000c03b807500f21b841bb82bd0f7a1f7c1b7834b063a0b2472083152d42489204ac003000a23a403a8079012a23ac1a980ab0e1a049204ac0b500060014474809511ea1b1c005807b00f20c7415e80c31e2a3c040838657255d02d6001809511ea1b1c00288e90a7e030a055c003000a23a404a88f50d8e030a04ac003012a23fc00288e9068a01d403c83770f7a1f7cabb88b4812b000c00288e9001601d403c87270aba144c83e88eb06a6497c0924005800a02ac03b807b016a267404a878320be498c4c84095800a02d40558095133a151c1a3807700ea065c0ed88d8816b02d404a80f102ba0614005872725a615744be418581e2151c1a3807700f601d43639241095e417c41781db2ed6064a078c347001619ec39380ab00ee01e4078897f0d8e154438d855f12da5dac86d929925822562078c441001502d604a80ab016a267c05583470cf6002c39392d301e215744b6819912fd02d60058727012a01dc03d8075016a0d1c0c292d30aba2614257882f03b623720c2c3470a8e01dc03a8199030a1e340cb92d303b61574466415d80ee01ec259854700ea01e41a3815d2bbe4b94417834b0d06076c3aa8132816b151c03b8075068e02d441c878d032e076c0c9c67b001603c446440b580ee01ec920867b00161c9c96980f10aba25a204ac193106e02d404a41938156000c0cf88fc812b000c475867b000a))) (q (ReplayFast.packedGroup 6 0x1f8c26ec8f309061b1c3268ecd2a060dd40ef89f5063a1c145184483ab222ea4a608b270e564f3c0449615176d11066788b850aa62a2a1d7cddb17d908e636f823884e3443c5b940a1890619e413883af08821b2c21490fd0cd619bc57a992f045208842f29493076209a457b80c7292a0284653917884e3137424184e70cfa64bc1108229075e1104bd685e504e2524c1d881070a4f09a4c3f8ca689cf120c43a8df1272d137624183af088243e444584510fc605cc6f8910f14d9120e22086cb0906611441e86ea8907120c214934089070ebc21484438e1a1b2ca28866f15a50ebe1d7866b09b90ebe24184431f3611043738429268214fc295984514da128428883af0a4e139a295c4291485149e2508681166e144415487ca89cf193cc2444dd9f362a842208b7321f2222c3f193f51465120e7cd81f507522cea221d0f911161f8c444884f08821b9c221817d2d22011c0e7908916cd110e5388a9f231a273a220c6cb0596110487c887f1fd61a2422090f911021ee42fa842923fa093c64684430e1a09d4228d187308e37c4c6e4443888243e4440842908cd1106365844115421bac4458a330fc63b32220c6cb0dd6222c3f1992f04323e6c21482a706ea293c0ed89e288530d1c2148aa508822a840fa90f9110e1ce46578345149e5e9c11d868327a60192214c443085232bc1658451063a2dc2228d6a1195d110e22183471545110e1a384431f562982221c441068e2a8465782cb063a480c37082191089110665792c108530d1c1a28a4e883b63ac5414419842a600a1f6d24f04be589c0cf95b6879f17cc017826705ae0c543d994ba8757081c03343a987520d4c17381f50da21bac8a6888b0d061f8c1b7957b2c160d1c9e98aac87530d4ca0243a1aa9a53121cec2592d4a1ec21c8c33f2fad0e1e2ad8681013e10741d1846086cf1fd4b27435b86ea1f8c0af433988ce165434f42f18bae0d6c16386d30466592417887c50f9246cc43184e70c31024e0498099131e0b44a2792a322b605ac619432dac0a287c7ea432b8cda34da193d053200a4fa2041c081010647d218ac2d71abd0c2e1858c8a85fb0864c9742f98a8e214217bc4f324d62eaa17ac449055a5b147d442eb8fea45c2174ca95112d0b66ca7989c8197032c067858c85a7396c718859d1cad0ab61698bd3055a3e6c22c826e85a70ab4169910f16da019459a835306de0d1c2c78a9a85a719ac15686c50fba1f7c3ec87e311061ce47f590f90d3e09bc33d82d302be5f6c1a38b6d153601942c742d38a7e4abc5e785952b22516c59a42ad95de0d1415f8bd30ce6086c15687db0fbe21643dc96ed087a1ce4300827d0a7e2e4434f8395010a19e4a3f42bf95de0afc5778a2d0cde0b4c5e788f3175e041cad642d38cde0d1415687e311e60fb45d780ab17210afe159826e855b250488782ac856764bc10c86cb054d0ab659a806516d903e618e80f8847719acad042398bc6405c31e4163863e3c72047cfa70b363a42046c16f2632156c893402da31200b42f186e30dce64bc1648f9b044236f432482390a322eac6dd8163143602342c280351f9a4f34ae78c8f1c3e45b49dd402d805a0d2c2f186e30c9208e417e96990c7900b67cd992f055a1924a498dbd04420b242f186e32ae2023c01697ad143500b616486e7005a08ec9a08c85249a0cdc9c9862502221cb2156c649292636f411082c90bc61b8c334890d26b20a849418a1b006a42fc9c6811128564b62047c2c92ae2524c6de82210bc61b8c2b09923241e044450d98ed011d0aa616480f1021d02fe48e81731355000e00180be8523000c8d2406b800601aa143c00310810a06001976284f7000c421427980064c0a13bc0030eb109ce00187fc84c7000c866424b80061d7211cc6490cee5eb416982de844f15c436a8541211e565c49242038cd61b1423a4137801e076c09b4201887605cca5b41d3817630720e5d43505210706bc4826e836f52b490b419f86c6589c0824199883e4f7a0cbc6c50d8e2caa0c9c56f0aee2cc20c2d5b115e505f60ed81df146105de8eb8bdc825f1794a1891eb18de08641da96131ff904965ef961517b1043e3b88f0a81e3087411c825d2745030e1429418816f193c302840280eb2f941198b4080b30ed4bd592db19d60354acd85850a6207bc15e8e7a801f0164512800f02660d44c49836f00ea1f8c50c866d0155016602c800f02660d44c498a2f0daa4f3c1b7953f04de4f043ed86830ad661b43e7978b2d7e505a02cc00f00ea0162039c5eb0f650166007813313d6443c3f187db06a2624c50c867500b229040558a2500e6275c0e085532e1204943508bc481571b1c8e240599432003c09989eb221e1f6c2fa887b00b2153c512407b868a15fa02cca4100e6275c02c89ea801f0b2c17180ab016e19e403d8a4113d6086c33586c505960d1400786ab10c221dc29f8dc70d323f8438d83950d06123c6ab8dcb30d502de03d8a4113d6086c3628a191ff6275c0398a250a9e01da055c07b148219ac165925106964af410c988927a628bc34186d521321c8203dc07b258227aa03dc67711ce01ecc9b8221111e4d6405b8a251f32509c16c80aa80f701ec165826f313243fc34c886b1fd64bfc1a5924d049e21b43dc8866816f19dc47382a11fe102ae51b85430d8e0b2c1a290ff0d55) (q (ReplayFast.packedGroup 6 0x222c3f188870e7222043dc86791936473cc4a84a1195a5a5c1a58d3b042f095413840a18592001c87c888b0fc621fc7f5807f15ea245c887958d158a00b457480652b165014ad08af306960284c4a8d3a81d3057c07441d9b236087a0afc219326903a600390f91102216497980070d9643e444387391102216433590010bf6176cbd3869f0d161a3400390f911161f8c44387a705ce002c126824901d208d43ce879904c61d04bc9812f86ae0762029c5e50cee162c97a826d25b1001e003807f042e014c09795292c2614440fe412f842e2be40298b77068204bc5f0821b000e2e6c33886c502be40cc96887c1086e09f2029c217025e001c5f08af904362e6c33886c52bde56cca948053249a0d2cb4b843d0fb5014e12d8bb905960b8c10b812f2832014c675425b825e2f8410b8af90436001c5cd86710d8a153caf795b2842f085c95e8219025e2f840038b9b056e2ee41cc9613001e2f2c013881b10ba096a15bc07f042e159401483c4842f01fc10b82b72fba2ee215bcb77000e2e6c0978be10ce2153c36297da842f001c5cd812f17c219c410c82171772584c1cc800f17962074300425b800e2e6c0978be10ce2180210bc223043a2ddc4d2807f0aca3c2c7b184f300fe001c5cd812f17c219c436289a5002e5fbc5ee95292b36563a097c0071736269403f812f044a0f045dc96130cda1b1c10b97db16ed085e112931b065e19fc1659037321e60c412d954b06f2072a097c12f0d8e01645dc412f842e2ddc57c8341000e425c097826f0d0a1b4cb72412f8bca19dc15086490b16093c09742178cee01fc0038b9b134a06e4133821726b2223c1dc8f991772584c1a58333179621a42b08bdd092613d4480421784de2be4003807f25b62ee4b0986c72bde21c20dcc5e50cee4704a25858b05425e94926400780fe001c5f0948315f219bc33e89a50bca51e4a4983b1043209bcb3883130d0a1a6443788770f4a1f8c124894d0136443c5bb409b85a2513c19a8e27066d001e2208b7703721c5403f82b70f72269400396710626085c1ce8af90852021404d872906ee62541278fb91a765fa4a27889c885310a40dc421780fe06e4003821715f20e7604f86350e51085e03f844116ee06e438a8007062659c410b834e8627126cc9f421788822ddc0dc871500fe001cb3882b70f722694a278b3f0e523314653826f010a5e241278376800f11045bb81b900fe0adc42c8567134a0e541d983a30c863ee469d826f001a114410b826706660e743418007089a0c4c5a2439d87660adc42c89a508822ddc1d1807f1a7619ac1ce8af917961b541a58721114e1ce46fa42178bd606e438a807f2f120cec8fa869102d6357410b951a88a319ac15b88591931110615b88590cd6110457c839d80fe0e7410c96fe873b027c33c85fb0c0217541ca839d1d51110633c82b70f722164335807f0682402c10d8dc704fa0e540428429b10e1ca215bc2b702422dda20ad391022206a215bc2b725790c4e3948ff72dd241620e0c6830d0a070215bc1b90e2a01fc436866b0ace0adc00f801d195a599c04d912700a6123c20a816708c21a5c86086830d0a09940e042b783721c5403f886d0bea269415b8af92832308c7dc833b02d61cf49ea42b783721c5433589a500fe097c6118fb90d324a8c34196f88373479403f417d8a7e406c5ca40f98d0606e2050c66f0cda2b4a03fc313014203e403f864b2c2a05f40f782bd1cf901fe24183130a560adc36280f90852110459e8af70cd61b5c03f89412a06086c34187df1c42579a220c31308523be434284510b290ade57a8bdf056e2cea07cc3130142120c5508a4f0882298415e8ef901f22a8a220c313149e120c55080a12bea3314551961505d10c4e050844124c20c4c05085332c2a10a42cb817d020e0d6a2cbc0a10a66585408383130cd614ac36284292a062982299c0a10a560c4c22084290a661a142ca859728fa5fb49a845979f56415a2cac66b08ce3b0a2bfcfeb11bd14ce189866b0a561b1422080a108522a8c59e8353278a540ca68856b28fa60fa295d59101410c4e050848308522a84295831d05921b84901821d06261844b0a9027024a21d42798a3329565292189cbdf279e0d2c1a883132d2a2dca220c0a10906110455095910a572cec29585319f562f7a295c611024a1cac5e34441814256442208b950d8a10a4295444181421c9c220855d25a5110605085170e4e41f43628429088214ae33584670fb60dbc6f38177afb6540c58640a18142120c5f086c5154a10a42958af90ce6086c7fd8b9b02ee37c4ab580b11ffa0d4412791fd16ed05de050852b15f2120c5f086730d8a2a94214952302ed14ae050800f01422694295802501422f2c36a8aa503b62f74a91959b2aa63f4c4928de716ed14ae0508aa5090614ac5f0452fab32598a295d56b0405139e10d824c89bb482416f448389ba5eac26e82253212028426e82250a56139c241452b8cda2f5c5cd448381422a2c2418bb889cf1374c878441014210a43638851114618243268aa504de2f2c78d8cab30d91376050842909ba269457c8aa500b255ac5dc86c710e209bca498dbd17363fec10c9579074e448226ed70311e6110421484e715a629fc5c2866f318e1372273c8f3085219b42738a8b0d8e540cac88a6089cf19b447984830156) (ReplayFast.packedGroup 6 0xa9c039856b1756065409b80ba832b59b40074137826e0ba205dc5f503ea54ec15b407380be41fc06581ef0b0a0184ac8953b2fc60bc493f803705fa35d2030c05f008e01842af84a102660a9c03986152fc202ec68f917d1e7219e49a2990480e71c9c03940618ad643e444587e310fe207c7f588870f4e0a9cc00813300c23afc649949529421a0c53b975b14d90186c0086e702661c444ba8a6f262a1b3c25684ed028e14ba02fc2a700c2017c0e78047094217340eb80bb203201cc87c98011102222c40b87e306ea1c444ba8a6f12324d6c1ca904d27da3d12039d8f516ca2dbccc88a7880bf018402f82a7032a003c17484a10abe172c2e6871503ae0d44c7a85f5279e0d6c13780732ad50ba60578aab10322f420cac061054e43e444587e305d206545d583512cda3464ae742e9a1f2222c3f18061054e04dc0cac4a10b9a075cb484073884201cc6d690732cc504de87c888b0fc621fc7f58bab026e4ed40ca8006826f4fd454b4061ab22017e2fa81f500c2001c2ac994f00be04dc1b182b728fa07bc02397e305d20bc417a88e105fb37340a48e8c85eb17d40fa8061000e156402f82b728fa5f8c02381ef06c604dcca782e905e223846ba42f1854e041c36289f7145202c417889e5247628ea174cdf71cfe3d5c0a6880e856f0d8c007831f24de37dc7ab81491b3104de1b182b728fa07bcbf18e8f1f46381c0a69807278a27da030c2a7026e0d8c15b947d011207bc02397e31d1e3d6447089d100c227da09bc51b054e0d8c09b947d011207bcae782e92fc6045c6d28d75006e31c209bc363001e0c7c93781371cfe3d5c6cc8d2131350b760f794b71cf50b661b182f5225a5f8cb8e856d1dfd0ade1b1831f24de3d62153d2610ac637c43949166850f19ec6b3898f04be0b746dc982e84e3081c2c5426d854e2b3a131d92f21964ad212dcb17128218bc2664251aa1246aa0bbc6bf021d0586532816103b627e20b0c3a921f2222c3f186cb14ca0d1c933911102c22aea0b8c34b280904964da8b6a81d3160c0b882d880ff00dc73f406d919e48a2003c00700da05dc12d861101d22cecb0a812500fe2ed45e394bf295613d4afb8a3280ff001c12d961500da05dc0748b3b00fe0614a5595f515e903a6003825b2c2a23cc13183530dae041c128826d01d22bca136c353020e57d4c8a948e84c705dc003825b2c2a2ce41288ab70cde2c9c08386c72b3a27d212dc177000e096c131826d08b22ada136c17704c6001c59e868513ea096c03f8c1503c62ce433b927284c7001c12d8fab04c6116457b4263800e096c7d5807f2bea19dc9398bc884b705dc0368531167503be3268c1280db05dc12d80ef00fe01b42c78b0c84b71b140368177156e19cc10d834501de2c34ad982cb00fe096c1a58337249a05ac12796210f761f0442d88770c021a7c1ca8435091e099c2318b1a84b701b40bb8ab7000e3be459e80ef161a0b2c91a8673068a32cc34185eb28f505deac8800681df001cac8806d01de0d44190807f0d8a17d41b18ab70ce6086c88792ef0fb614fc3dc9365057a021422b8eae81df01fc003818502ee0c7407781070a2e61e2077c0072406086418e82c90dc20cfc077417780fe001c0c29741020e19ac19f83210d8a05da12ac67b04be263c04990b70529087e1a983bd2bea1a2c0c7406d843e0d1433583530dae01fc03693c508f206040c7c34506de1f6c3dc93650fbe1ce442c83391b8e063cabf421f843e19ac173800704a61a143418af70bd60954165923528f5095610f80070cd6094c3428af7057a0d4c17383630c963caa10fc2630cd6095403f835305ce1b149e797db04a61a0c12d821f0c5a19ac1a9807f0ace027c2fc88610fc60dcc0eb81aa84c701fc0038185000e098c03f4255800e01fc12a818504c75d04083425584c601fc0ae825484c719c403f82e70d8a5f6c12a83990b1e2d7212ac2e706a64f3c33886c52fb6094c12d868304a9096e03f858f16e9095600386df0c965c1410f940310b221b41bd84c2843f001c36f864b05ce1754a3d863b055e0f520c2c515078a12ecb0640e98b22278c5749177030a13f449240a78626026a050c0931d2d001e00380a7014201fc87c8881110e222c3dc87390fc6443c0748b0d23b22adc17e825481d3001c87c888b0fc6221c3d3800b10fe207c3e18feb1102205c36580a7014201fc0c093cb06a65264a2d89412bc20dcc345868d0e1e1c440da8f2d0b3a03ac143826305224324832812909fe0c7c35884ef0c6e132403f8f9b075a2b7a053c0a1014e03a4003866b00fe1b2c7118683261a001c20786cb0dd6221c3d3800b11161f8c887866b1c461a3443f8feb1e5a123c23685910c422c345a8835328b612541b9856b03ae06d42e682870a2213dc5ae40e9800e1b2c37588810c4203a455b8b1b068a085e10d843c81d3001c20786cb0cd6388c34686eb11161f8c43f8feb1e5a11b42c8862106a6516cb4b8373036a244c56980eb050e13dc9058ade814f02840038b3b2eda222c3f180a72b765782053cb3b000e5db444587e3014e18bc5b940a78b1e01fa050c00700fe43e444587e301d202847cd910f014e2dca050c2c905c603a4050800721f2222c3f188870e7222043dc8219043e001cb4b83450696110c13a824f249a085a10fc21901d2028403f800721f2))))) (q (q (q (ReplayFast.packedGroup 6 0x18041ca8e3b05f2001a05cc03d0cd219cc3308ac10d0602e2045c03f054e17d404586710839022e361802321f2220c4408859007e0a9c0338219007a180419c827106a229aa01fc0bf21f2222c3f185f5075200f4011803f221a291a01fd0f911161f8c44387a711021ee442c86730436371cb4b943b2222139c9b285fb087a09d4124803f01ce022c2ed829d0ea208d205fd0f911161f8c440861721f2222c3f1803d017e15440f6d10f158502fe87c888305e902ce01e80230bea011c1009100807b00f40b98313020e02cc05f8a510aa60a9c56a40bf8bea00f40b98313016602fc083870d21f2220c01186c30c4e001c153827c8167041c2a585410a9a001c9968627054e2922053c6791ace0634053403d804643e44408467041e07b48a880b304a2001c87c887f1fd6220441882d10a86151412d803d05ee2b7201ed8950cf215842bb9083069650ac19a815b02ce099c13292631e42103401e845e84b70bdc567425182de4cbcbcf835d2fa902ce10781ed0d9602cc375888b0fc6220c2fa86212f7e008c36180072dd643f42a1825a83db083c37381ed054e17d4bdf820f0a2243e4168888110b2104c171420f841e0d2415384b70aba07d42fa80670432094437190f9110221640328a1326790d2610785f5058a47f415383aa86730e54b75943f000d083e10782f721f2220401185f52c665ecc19c93e513ba29246b68ad086732e24a8a420f85ee43e444587e3110e1ce418998dd0652154410797a70d065d6a194ca4b1d9a277a189c02325190bde87c888b0fc622043dc96970696588c926427da3d25bac56a420f84762952011c27d004608ec5654023804609f4c04820f21f2220416484553032216437182e30e1e17d410c8efd2a8e17ec30085d5072a0bda13ec27d06520c4cb9a43298e1e083c16490ff29c50c4e387820f21f22204011981308160e5416484553006216437182e30e1e17d410c8efd2a8e17ec2ea82f7b1ce4fba13ec20f21f2220442c82c900461c3c2fa86e72cc6086477e954729c617ec03285d50dc61b0426080f30119083e373831f2d4206d455940238e221c3c2fa82a704fa103c0b990f91102216441884192fba32942b284170432008ca8b923d26fa574c269800705ee3bf41159923312e599c6e5804b02b6059c3fa90d90a425a6c107856f15a90bde00390f9110220c4388801f283245bc105957527d2056c1a58525081a5a64333427d8d9617d428882c524d609f2162c511054e11a400d93390456019a13ec2a70e1e17d400f86eb1102216420b8067283247f46424271b0321cda12bc5d50cd617ea11fc6712e2d084e18f8f10836b19ac3688f2d2eda221c3d3800b0e725e9c44587e310fe3fac173836303ea06d420741fd8a22018a0dac46d030215842c882e70dce0d4c841868d06e6075c0da80eb05220c7c01b972d26f505fe2b282a728d23f9401985f304e104d61f185cc82430d2c92897fc810b05fc003808502420b2c12b8bd506524d5c9514121970205fc5ea98612781021609a8aaf075a2c0c1a28135155e05fc4dd856103fa2e0488781210fb661f43dc821304323bf413e8085124d07f65818135155e05fc00389bb05964af410c8efd04ae07743188bd5054e144467581fd073a652c534823e84af05fc00385450a862e941538bc283bb0d14c3e95b2826b06040ee8257026907760bf9861030205fc1bb8b8103ba19a400781db068e0dd412f83290fb20704b2341dd801e076c0bf80070a8e0d1c162863906e20774a4042c5830226ec1628135004a095a09ac17f026a001a162c00f03b60d1c5e193632a61089e8f9906483bb001c5f381dd17aa13f4113425782fe4af410c8b030cde2abc1a4800723fa151c12782571ffa0a9c3184257960619bc5578349174a376c04398bb057a2fb20bfc17f155e0ce412b82c5062605fc55782f70fb64d8c1de42f782fe2abc1a38374858b2f9c5ea857102fe63ec5578347001e0bdca52425782fe2e04a408bd5058a2f9cc808fd282ff0eb44dd842907aa156c0b788b112924bec4db825702fe160479b9641289d10a6214855b02422e040b788b108630b2c18cc31905c510a61d680f307ab2e04a4082c5858a443a1e0c7711f5d0c4ec3e8cd1310504861898be72ef204845f38ba50a8a153c00383bd97860d06288926a824315845818341077a075c09087cf10a21a94aed956c877b0c84a40969106e20b14c30437186e2431cb5d87d887734efc00343ad875a2f9c5ea857121e622ac45487e3109e29040f184fd20dd0eb61a5948106a62d24168833702b64cbc0038be71482078c8478bd482f305ac12f8179102a198c08085eb227d08fe1a5823e873b2e942a286d5096615dcaef872302b6228c45588310fc6147c20686af2d2e2c0a0fec565153a0094ac44063953a018cb0681fd2e5e49c21bcc4af0a9210c2194c34b06a6263c5a442c5867e1f6c3ec87e30f9e3facb22826f0bd60de42108ba5310602ac5e184b725522d24371949d058a2f5419486d502b6367c391437997aa1b5439187210ad61a0c6df92692e022e940558bc286ef001c1908aaf026b151c09a433983b62902189cd8117a90bf6a88912285eb1b14b8a42f1843a5b6a174cf651ec2147472642b7b31e29120cad5c906dd04de1af81a08177585415640738d8a3dd2030c06100be) (q (ReplayFast.packedGroup 6 0x12e425b80cd00ce19ec10e810f0b150336066821902d1033606690f900c2008c44088590ce205743004169918e036a08ec4b709721aec33d85bb0c8d036e03086e701b6482c20740db819a19c403080130bea1b9c87c888110b20b2406d8067043217ec4af86010baa0e5499e811d24ba07bcaea864f1d0d047603080cd0ce243e4440885901b6004c03382190c020e5499e81ef0bf617642ed85d512be0b2443f881f1fd60b9c06a84db2966001c27986c10dc60c14aea82ad1792399ca9e811d2cc1036e2b295172fb90336335801301b6019c10c90f9110221642fd85d500c2008c33d80cd0d7e12e425b858b0bba043e040810e819b008c33d866b0026036c033821921f2220442c8601072a0334bfc86a70a7e018426b871b0dce144439440eda4da4e4206dc013019a018405f80610aca008c37385de819b004c03086e7004619ec12f80db019a103c5c790f905a2222c39494cd241a29f2066c0230d9603b406640db804619ec03080130d9e036c8e780ed03ea1444323960c81db008c33d8061239e157412f801305a25444a5e92a301da2d840498647014205ac2ee97c12a12444cc3440ed80c2004c0338cf3043263dc80040db804619ec03086e7081e0b444c7872925460d2c36e920d02fa056caef800681a74ed400340cd8b1e07d2030c06103ea008c2c790f911161f8c0668061002606d48878b06819b01840fa80230b1e1b9c06686cb0dd6220442c823f0432598a066c0cd00c225cc19f8736819b018406681b516110336708813280c3004c01190f9110221640308a590cf6473c066823f1c22086403380a10265033652c80610592008c33d80cd002608ec5ab85eb0cd643e4440936314d6221c39c883101a6001c2a197a7169e1a0c2bb90df1fad034e009823b16ae17ac011866b0cf6473c87c88870e721b9c2ad93b10e52034cbcf86990d06015c12c97f481a717ac37186c102d24f8464e922e819b1b2c011867b21f221fc7f588811062004c168898f04be4a8c1a5815b229a321c341856b1b82198c2069241000e2d8406d817500ce088c641406180c2004c0668b4d21f2222c3f196f300c2004c06683511699033611d8b8b0046263c99493d280c3018406680231ace19ac87c887f1fd6220442c8254819b43e444587e3019a034c11d817281a70b24011877121f2221c39c88810dc61c444188023067e2554bd386830cf617ac6e0922f0d82286c20696550956147c00340cda1f22204164866b10b2033487f895e819b43e444086c31106034c003866b10a2222c3f181730592008c3b880cd01da0f1c9ba80f1222505ce8878b6281db0b2433590f91102216401186e7043208743008257143610d43719567285d0186009866b0dce43e444088591106008c3618067043217ec4af85d500c2088c10e80ed01a64adc4288007015e154c20383bf11ee26f2076c97500c3004c33590f91102216403382190bf617544af80230446087403286e32262657a02fcb612d9a4b8c02340198ac65b8c00c4021870e09744ca803480270a9c01190f911022164373802100be004c12f8061072a03b421081730c86559a0b9c007054e43e443f8feb1102205c3e7885900461a049fc94330bae0c945b140ed80461a0487c888110b2197c2ea943280c317d432780ed244601842af84a12305018615381ef175614643198ea500c21614b938fcc81db0a9cb94817280271a042fa864f00260a9cc9280570cc61754076817382e61ca428c8447080105ce250840500e218d2076c681072a11348ea85fc80bf1a042fa864f00260a9c42c913f307a605414b805f230a4da43d8821901da14642508405072a11342fe85d523e9017e340913f302a0a5c15385f50c9e004c178966f307a096432c865b32ee530c28c81732eed004e153830f18460e8c09b8519002500860118681239e0a9c31082c90dc617ac36080f1025e017c00e80210981017e011862105921a048e786e30bd61b04078805f0abe04dc01a81112546385401185eb0d02473c37382a705921b8c36080f1025e598c10c800721f221fc7f5888110b24fdc1ca98870506015c341866b2a7a29bc27d934082e71a048fa82831b5904de250855f083e4eca02fc62105921b8c2f586c100461a043738c9b00be493c40a81372545017e01186810dce326c31082c9239e1b8c2f586c101e204bc2c282a7000e12ac87c85191766017a097d317143503a612e8e5e81671ad42e8403f803a1a04210830901d263f404b96e0807b14d40034023816643e444387392c0a43e444587e3110e1ce43d380b302e6164401f842b007a008c3738a59039e3f84346868b03c21264097820a8167008c521803d004617d4c6f89070d9643e47968e232682222c345868d0fc60dbc1ba85a301d60a040238813226e00fa045c5650c0664b4171403f807e022c05981fd21f2222c3f188870e721e9c44082c9007a008c0f682012c0a3f84b4b911108da03ac24c82a50366082e406800b04e508068868ac083db216401e80230d86115442881ed269e3f820fec03d017f4ce40fe40b38dce482c92a808b00461b0c428803d06c602cc15e86e7042502e61f38f50816763144b9408b807a17d487c888b0fc6443cc6f403f8166008c2fa803f058a0a9c288801f00ce506410c820b011602fc33880b8817f43e444088590d86) (ReplayFast.packedGroup 6 0x84ad09734816701b405780670d963e6c10c90f910fe3fac443873911021ee4386870f0042599419694513282562c568406d80da02bc0b090f911161f8c009950d10fe3fac05982c90ee219ec99186e70e521c6c0879341053e02d42ab8138816b004ca86800729120d2c4c780b4821f019c10e80132c161b2c0b6995f0ad21ad409b406d802643e444086c300da043c0b4957b10a105a6010816102d24544373864f015e019c164867b004a263c12f835d06be015479086b50be20e14c9499250809043e0b49151015e043cbdf416980da004c05790f911021b0cb0588510cd25efc8e7810f804a04e2036c0af002601b205ac01321f2222442794b72c1252ac2d482d48167004c0b4821506862b5cb608a82815f0a9c05780b3020e02d2059c2a7015e008417886e71f36193c0098679239e60347fc80b3272e02d67cd816121f2220c01080130d8604e4398960b00ca05c44c740b38abe128433c8421061236b429a80710b6a58d2057c679239e0a9c0b090f910fe3fac440802100261b0c05780652e6e02cc0838851016a098cc7240b5804202bc0b080652e6e1b0c87c8881054e02cc0838851000e043c0098bc10efe02d4556410f800e0a9c08390f9110220c401093df081a0afc5e48fd6816700840b080af00ca0a9c33c80b3021e1794c97802304420ec429340af8d960a9c87c888b0fc621fc7f580af0166001cad18685292a0ca4526953d290a2782087c0132af64e5c09c9340816719e415e84a1239e058487c887f1fd60b2401086e70ba2098c21080b3209a1aec2f9864f0b1236b4af890ce815f008405785d10842156435d810f0a6902be36582a702c243e443f8feb0dce001cad186852ee602bc52880b5290a568c4f2416182c23e6c01086cb02fa5cd40da9829157906d6159816082fb536c44587e302c264bc10c8f9b00424454a3295a3056e3b344ec416180260ea40b041378026097c165924f06764d1c1a581752956321a087c56b2929043600995a313cd01b6a458341172d00b64a480068043004c016806d021a5ff4036810d00421b9c1b182bd04250436036836481e319e4a3a86e51a75015e2f58083018e035c13298c8804300849e9869104be01b47594021805a004c03686c32ffa008400380f100ae2e5c1d4960b163e2ccc33694b080af03c4010802d002601b42ee81252ffa5a6408680132f1a177400397cb0cf617ac02b865f049e10342e486450d6e1bac44087cf10620764a7898e30aee043c599410d80265ff433d86e70e52483408641258bd60abc11e869100ad0436009951f000e1b9c08694ab0742049437784b302f903c6010806d005a1b9c15380f1201a1ca40ae800d2f963cdc4d740f1800e004c1d48a6516561b2cc894021af9617ac07887b3262e008491d40f1805a01b400997fd2d3203c2087cfdf16d50436009995a81e301b401680f10d6e004c361810d07522c4458f978f0cda5f6a086c5eb0cf6197c212805704b25f2c373855b27621ca479b8fe9300a0372078c5eb0cf6197c212842700da015c157825906c600b400997fd2f9618f432294f907ba0f8c71d978d0dd6222c3f180f10aaa043479b85cd23320692086c0132c160dba078c0130dce1ca4aa693b11e4e09fc033406d859201b2046c37b16a901b6371802d0bd6004c086813700da041ca4e951e80db03c4016810d2f7e04dc00986e302d217ac36084ab2f6201b42d0810f000e023495e41698026141a09bc02d002603c408697bf0bd61b8c36090f9110e1e9c44086c3026e4af40da82191dfa551c38a8249045a05a48a886e304a213049c982c506ba0d7c133990d03d261d209bc0132f7e43e444587e311021b0c2d08851026e02fc0f6d10f2a6904de0098137293a522a0dad1cd002603c4016810d2f7e17ac37186c121f2220436192bd1dfa551c0978169aaf604dca4e948b10a104de009957b172e5ec2097c251098214440bf410d854e19e407885eb0dc61b04016812f026e04343418168821b17ac95f975b1c26130477e810d257a0c9a0b4c02d054e43e4443873902721a62097c02d002603c487c887f1fd617ac0978c3b0d06324c34e8aed15f504be33c80f1005a004c373858529560af464d82dc81e303c415381b502d203c401680130abe5f2c33d85eb0dc61b0409b980d025e130408881f525464e5c0f641f5af96027c20a412f81d204ba0dac02d0bd61b8c36097cb002607d2078d7cb0bd61b8c360802d002603c40da81f585524e82078c02d2f9617ac37186c100260aa407894f0836b0b8c33d81b5245e1a3c2f586e30d8203c4b9f825902d25f2c016907303ea158479b81aa83eb17ac37186c1005a5f2c15481b3002607b6b0581392a2906d62f586e30d8219ec078973f21f2221c3d385c90cb61914171822d043209220d9c6c122b620540d9969a82d319ec2f586e30d8212ac87c802d02d2041c078817c8367205412f94dc81e317ac37186c1097e5f2c078877126e905f643f8feb110220c400980072956147c2068dd5245d05a6be585eb0dc60aa4360415d8bd6020c06380d704b26322087d0f9002615bca8285a080db00b4009834515f500b601686e70c920c7c03640db8dce1ca2066d7b331861a7205ac5010dde222442788811062205c8234061b2425eb405a4023845264ba009c0230026018406d86bb0d7e))) (q (ReplayFast.packedGroup 6 0x164cb3b40e5828a35da01cc03912a1010e021913480930394024415d8a92235a041c083251503a627a919c807f03a401f8229096e5f640b640e9854e00fe0ec803f02e2021201fc1fd03b205b429f934504b633449ec980d01d2108401a8309007e14d40ae856b283608da12dc5f503b207f4210867902da4d1429f83cb0942413494094070766031cc3b931d20e60b8a0b8c2a703fa0ec4315416d82e21ed40b6425989ce21ec3d1425786c6095cbf1912d0ada22ca12bcf231c861474794409d8d76651a00cc3cf013a113400c42558406003a128cecd001d092636397da83bb076c007400b80160772042c00b0109070600581c08153002c05440598016016211dc00b2cfd003e005800e837f002c0df4237801609ba11ac00b326108b600598fe8453002c5434221801663d210ac00b3199084e0059854841f002cc1a420b8016620a100c00b317107f6005956a83db002cc4741d98016534a0e7c00b2ef106e60058ca0836b002cb2c419980165f120c6c00b2cf105fe005961082fb002caab4173801654920b8c00b2a4505b6005950e82d3002c4bc41638016262a0b0c00b0a1904e6005850e826f002c5d8410f80162dba086c00b171903ce0058b2281d7002c56d40db80162e4a06ac00b1741034e0058a56819b002c59740b580162b9a059c00b15fd02be005892a814b002c5ac40a180162b3204ac00b162902360058b6480db002c4b3406b80162582033c00b157d01960058a7880c3002c578405f80162a4a029c00b072a0e6404282250bd24c6cc1840458666529a011d63f000d008625b800680270b44360400b80163e6c009859101b6008a009d0f900160114033801310fe3fac01082a72fba02fc111821d179a011c02f80d28043222c3f1802102725682010c0450042004c02940238026002c033900d008a43e444387390046023443f8feb0cf64ec4003856f1301008e033800b077619ec9068107201a01143618047053e5f6a005c0610046002c022802100262b24580406180421b2c375888b0fc6011400980232b46014e8878b7e8047014cbd6800b008a1b9c781831f1fe1002e011800b00c243e444587e3008a004c2d081ed2f61002e009802300421b9c327806121f2222c3f188870f4e0114033842b0cf2402c2d082bd1936002c2c884a11e864e847a385c70b6a39f4bb880eb08d61264406806b06aa0dba011c021325e011402988bb000e3c0c03392d9081a19dc2f282372f5a018487c888b0fc621fc7f5888110621b9c164802304425c1c79893eb076209a415e93cd2e521ca4b3880b50942466c9f484030226171c0ad924102e635c4b2281ce80a70114010992f0cee1794033802300ca014c019803104d2035c7f780c7014a55d40d185612d9d0196022992f25b25eb4033842732423cc2030c06100ce00742b280452fba0a9cc79989680c3019c2b2804500421b9c030864f057a5f741538efd312e0284aba926b01aa4e7c1fa819080c34b6c033404580ce0194bd686770bca64bc0228561004608840308199076202540c6809b23510186032992f00ce4764bd680450442158403088011f310186033806523b264bc96d82cb0432179433b80210d8643e4440888310620184064930b081a01b40ad816f000e662c92086c92c0209b42a296eb0a4a0d14a7d406d80ca019c8ec8045325e1584c91406180ca019c8ec97ad325e011401185610cee0294b598f31312206e413280611e421704a4b406180ca019c8ec992f008a1584c9186e700ce01948ec97ad325e01142b08023014a5acc798989103720994003867706da008487c887f1fd6088403685e532c2059c5fd80dd08464a7c1c9988d0d06238c9f4831f1e22305ca9e987a808b019c03291d900c2001c02282cb015e140428289e50042568c51d40af80ce0194bd68061000e011433b992f09e605fc05790f880c30194c97806723b203cc030404580ce01943778881102e01144c382cb25b602be044887f1fd6220c0579506808b019c03286ef10fe3fac96d804501660224057c40d2d464a7a022c0651c56008403391d90dde220440b806d0cee179400980af27f2103402293df253e17bc985981532ee1194052839f086610b468b40b380ce019416592db0112565487c40af8a361b9c033806523b264bc2f28677004243e444088312482056c39491e5015e068c02780a5018a032416596a128564c2c9258301331502be8f286770bca0b2cb50942b2d860c043fa997f0d8101b6032806723b20af2032c06d057a0192050c0210026043451f406580421b9c327806502c501b6032858f00cd0196033802105a2359c050806d00421b9c32790f9110e1e9c03240a180421b9c32790f9110e1e9c33d8065857a019408692bd1e3a08641268069284e0642036cb6104be028404992a32a225f040b58055227e455c9008359195a63c2033c02102c202cc03295a1016600840b080652b4600840b0806d0cee17947cd80af00ce08dc38780b3057a086487c888b0fc6221c3d382c9049a0dbc1ba806906964e4cbe38311060e3082059c06d1f3602bc87c888b0fc602cc88796c6816701b47cd8c8500da5eb401180af00ce088405997a11f3600840669340816b035c93e9972816702bc033806d1f36086487c888b0fc6221c39c88810f7202cc196843b06e902ce0368f9b0166) (q (ReplayFast.packedGroup 6 0x1c2b28567014a011c04686c700460de202bc35100b2015412d80570d424f0c39140578a7e401c02b96288137092408640578a7e21e47f590070d52015a02cc0550ac2096c38c80070aca159c29f856f01aa011c04483510d8e19b480840558e32001c2b0825b00b215bc38c80070ac201640f685650ace096c19f80a5011a026c042839900aa003a04dc06d00ed020e0428077844a04b202cc33f008d0156281805480af14fc38c90090e4a1a0cbc04045800e19dc00540238a06003a003c005068a015c00380450046150c36380050596587410c86aa80af0b4402b83370696001c02280230a861b1cbe1800480af001c02280230a861b1c005800500b2015c1d3860d043201da02cc16b05a245441f2800a80af05ac8a8800b00ae3cc4a3c405782d60b44003915100165634057404580b2002a006c7e30f8204ba005c00d00ae01140054057801a4bf2022c10700520aa4053400d810619e4074800d0402002a006c0450aee0014042821b008a0b2c02b8029057a217c074816b001a3ad4bb895470bd61b8c14e86c0801b003404182cb00ae15840b38045010a484c859848d0b6e026c17196670185026e9268667069617ac86b8236801b1584041867901d20b2c02b8167008a1c54014800d0136578a006c00d0b9d026e8a882cb0ac207a404d92bd093e551c8b685cb32220a0a074c0830596015c0b5816722a21c54042802905c65a84007939f0432551c10297d9063e33ac28881d90d6e4fa453482eb037a0d2c0f490d730ea08da041c00700524544002810902d603a40118543010504beb03886682130b2c02b40f18732371a074c02905960b8caa3920b025e5f62057c03504ce4f543328487126d015e19d8561005210c2022c561005205bc16583190675002e04286c5000a00a4005400db0c6484a002c029000a03ac0068679000d00360148045000a03ac15e80af001a13cc8f285c70b6a170c15380f1001e01840bf834b0aee43d47a58e7b02960ffc632400d8052001407580af0596003411b93cf06960cdc926816704ca3ef4078400d8052011400280eb015e015c0068f3700ce12842e6406785965ad49094005800a01142b082cb00ce5b0c0d2406780520014033835302b605bc2a28136800b0b440228561005200140b78007067619dc18c4005800a08dc01482d1085601142b080e910d20cec084843081d300a4074834b0a8a056c09bd5df00c1040649b931c81d300a4002823705a201140578337066a05ac13381d9021205ac37185eb00264af4aa3829c800b00a4215820f000a019c16886d30d0a4f3c34c834b10d60cdc7f5816f0e3e15dc03040058c220b9c11982b50009029e0b780212b0e15940b79574808b1ca40224055a0d225ea022c02923ca01549068023016603ac2a580450d0606e40748060808b00a48f280a703720112053c029041d01168f28055000e483401184af005203ac053840d253e0112053c0b32e36528a02ac02901d619a433b81b9008b00a4059808500aa019c03c80b5259e05cc0224055805202cc1688055008a01840be80938daa4eac94b956080ab00a4059808500f202d2011c029016a001c01182370d0a58144358feb1e3615dc09b40238046158401480b5000e454402a810d0a8a020c1508fbb10023cc202ac029016a19bc0c09493010a087c02a80cc81070214318800b8436002a02ac6e30bd6004c01480b5004615848a88057001a524c2508f37010a029ca3a8ff504360e54a168082804700a400380890bd615bc011821519360af49e2810d019a124c1c786e300260adc23b8f40804700a42f58007011215bc08380b50cbe1a0c10a99630d42412438f400782de454412d871b0046015400386bf066e0cec15897f4800f096c700800680ab09b413882f68047096c011827105ee09fc246990a8047096c02a831501263ee401a99530045024e89392bc80ab09a4137827e808b4ce42b2816f004209fc18a958704de3fca014c1790ac24544116816702d6493c02283310cf60be4080835d01265f0480c96671866015437180290365040633d915125c2227408042f98cf6454436c8e96845b08b4a1542838912100a116c22d05a24a8a116c99902f2079c1af81790ac2069c165833b050658720bcc17904b6177a0bcd2a502f205ac394900d078a4764042866b045a102c43684112f4d05e62c7856f05a205e441b88a924a24c341a586830e4905e60ad8523081a19ec0bc410182023aea17bc16f04b60a5a155c9d529a228ea06ed15105961a042b3809f19625acc3b9981d0936128c1a782f701ba3d24155936885ef059cbf48f71256100a604f85670d0200a465887732a5a00d2102c5110aba51a4102803485eb036406480cf233d021e050808701490bae2ae84df0ba6173c1f89753183900f6114803c85bb0edc87642d589fa15c41a9834c858b008411484d8857f07249f942b788f624da159c47f27e50aa62a0854501a90a7628d84c082f7146c0bd40078a6e001a14bc539000d09fe29d800684fb14f400342738842001a138c425000d09be213800684db1604003417582ea001a0b7c16f000d09a625e800684c712fc003425b8ab6001a114c557000d07f62aa800681cb5b3c17540e381c60392049c07d0125005e99c801683b31444234415d89ea0572077c5e501dd05c6479805882db) (ReplayFast.packedGroup 6 0x57f40a081132cea05ea009c2190452157481c84db0a7e0e5400c81ef06c6601c11790332a9e28e2007c155045d002e1db84da800b00140b8803d0026002c007803d00160014009831726720bc40bb9681076e0e949c8831e8017001400993390016021411b803f021e028418b8025002e0a9c1ca8047047613f401780a503c619c49bb85a8807f5b2411b403d807e00f411b403f802609ac007c00b000a0a9cbee81fb1dfa1b8c007403d800a004c042867300160d1413585d7054e5f7405f82191dfa003c35b8933072a17fc8a78861053600ba009c045007a004c110820b010a1b1401f87130fc6013c8878064809f021401f8254808b00f4022804f039e084c01f808500a61b1402a4053807e0214362835104361aac032404f807a084c04286c501d6034c19587e304a1011601e81cf042600fc04286c5202100f61538004805f011c2a580a4804f008401e4023814e0084817400f800a05c415380452fba0f14b4082db0115001e06b906a800b001401f804f000e008c046800f2fb6443c34186a50c621f6c191944a8047001c002805f002602d401182370d0a0352011c005007e001c02f8347002602d401182bd326e08643559493046a0eba011c04f010a18c4ad34007800a00fc02786c7000e5f6c03280130426034c35588710432086c11b99370109001e0279363000d003e002805f068e00fc027808d031a0becbed40078fb60942002c02f00a6013c003800500461c440f6833f011a0294036800f046e1a1434c886d10b247c4041400fb21e02141cc800f021e009c40d885d02be08fa011c007000a00bc029804f00c2008c02b835106de4f3c3ed87d9046e21643e78feb321e021433d832502be17ea011c061000e00140178053009e01ac011809b014901ae0308007000a013c0b1808d2fb601dc3184023a9ce1ce405587e305921dc4011910f06ea01b40eb86990d061a1411b80ed303e3fd47d74061800e0014017804f016a03ac0df86c72c71001e1a2802f009e001c0228677010a18c403088552f8621740c6835101e20292030c0070cee02140228345005e060402780610d1601ac2a780a506a2063c9e0820080d702141a2808d021a443c10b87da80c300bc02780610a9e06346594061814a0d446594057811a153c0524007800e0d14135802f00a60b9c0c0804f00ae023403580a50d8e153c05582c92f861f8c3e082bd001e21c40f082370dc617ac360996306aa0d5c1a2826b0d06070438e868b013a093c8028ed1049609d40fc935480af0d14027910f0fb61f3c03088510d421a94b7280571fb9018688787d91fd6591411b85eb0dc60d441a2826b009e080436a93c12dca11e434181c1031e197c802984b0c920212017c0530046013c33c91cf19361284c4a9475012a524c043802f045664d2017c0610cf2013c02980950046473c64d9895094251d40439391005e19e414e82733142598a04ac67919361284a3a91cf0046459c04a864f012e027c9b781ab0b7e13c4a0e4097846e02142eb993504324d84c3540958cf2326cc4a84a10046459c00794830bca0ec4c8494671fe23cc415e8c6f06fe4f34b9480b70b8e35c2043c1f51f5d018633c800680a706040278061008a023404a86c7036a014c0f680a1202254e410f85430a9e1a0c04280a504e64a7a029c04f00c2011404a81b528c608dc1b1806d011a008c969867b0e52021c129868300a626bc05240538cf648bc1b181b5063e560c018838300a63d3a043c1e903ce4a1c18f978911f23c42030c04f00c2033436397db0a86153c05480f280c3018404382c7067e0c840da800f044e0802043c2c7067e0c841b181b5009e003c18f8c0f10a2431c3e281d7006e1b5c179937a80c30cfca9c9077049e19e40e040558e261f0442887db0436443c9b295b3010d013e335808500c2013c04b80550b2219b443e40978cda025c06d866d012e043402a870d095a15c405983950992057440b8695251d02ce030866b1196021204bc66b010a013c030c20f0cd60214030841b27bd015602a80970cde19a410780070cd602140df93cf292608da04bc66b010a17940cc963d04ba0cbc112983080ab19bc02a820f01660f2c030c66f041e19ac04285e50e1a19a404b823726161a149e78273069606fca15998100c1025e107866b2926021202ac66b010a089495e804f00aa0d449e7990f046d013e1129908805307a4c02401d8aee0ab2009c01d2f82097c42f95112846263c1a582d1254652f433d92c10052013c180901922ae4c740d080130bd6193c0e2800e809f420442f401d90be420442f82d12546097ca88867b239e00a4027801d006205d404b80a30192040204bc67b239e217c027803105a24a8c088801d272205d44c7815b0696097ca8894bd258200a401f8097289e0a1c20d86630902122c07485630abe05fc0b98521106e22a4ca240e98cf6473c9c892d323061ca417f80e90b8e4394327992a81d317341fa83f31ac2003a027c25f0052013c1e78c233161013e168825f131e0c0433d81b31866013c17e401984be19ecb3a92512fd2031c97082b92b6e5f0400c866281ab077460a40c39cfe31ac0a88d98814f00bc16b8209040e5fa4ba840599f3a142cb8e4057849e070202ac66d0149008e011866d0ace05a4011820b00ee083a011c05700b201542b0825b0e32)))) (q (q (ReplayFast.packedGroup 6 0x724909405b8cda19ac58f404f809e009402d80890e5602242b88107068e27c400994a480b70014012834700be27c4b0a81db165a0dd434287df182a1ce402d866d132d017e00283532c2a017ca318a2280bf001402785172c2a0d4c393834703b604a483a94cf067a15ac2bb87dd03fa1f1c8df85cf05de071c0e1823328562d8a02ec0050cfe1c9c11285170af5013e0278107004a0014592835328c602ea027c04f068e2eb40128057800a2c94326953917b61a0c11c82ac809f001402b8089009e0c7436283470cd6540c10189f080b70014027831d0e4e2ad47fc8b1680af077c1a3835a80ab53d4ad240518da61b541564045806e30d201fcd6f0c7e0044035805b055a04a470d400382de0cda000d08100a2000402f80030486015478894231d710006001800100be01540228055009e01ac7ac8e2905823c42001c00500aa01d2000c61100be015402e803f00021a4ca56848d0916474a000c03f00ba017c30882430002015402780612e52015c0db84890b1a593c7ae8f571ea60e040d68e7f054611cc7a780031eb60fac6354057800a184402e803f00c25ca402f805500ae3fb4a078e4b1ea63d6428e827d052e1adc383405780ba00fc030861100aa01b402b8f571bee138c7ac405780be090c00082a32e52013ca56836907ae0e040d681cd038e0e2c13e82e900ae3e0c7c48f771d0a0fac2398003143901b66ff8f8b09c63e1a030c05f0c22090c0008055009e4964a0781b700ed00fe02e805f0c22090c0278061007e01b403f8f8d07fe030404196a106d5020e02f86110486000493c86130376067c789407f80da013c359808480db000402a9259012a0212030c05d00be184402a80610d260364246848b02824bac7ac406180be184403f405d80be184402e806100da01fea56869280db184402a869332ee1194243848b1eaa3d4c7a88f5b06fa0fcc1e48f4f1d8a1fca030c05f00aa013c349806132ee52b4246808c80bb017c3088055009e017401f808b281e018403f8f591eae16647ad83e31ea900fe02f82430002015489d953b007e3d747ac804500d9017602f86110486000402a804f010e38a4065808b00ba3d746ff917b0d663e047c68f7307fe0304439808280bb000402e8055009e0a8c30980951f1a49646fc83ff07e60fe490b80c11ebe3dac242808301ce314c7b481b11f59025602a804f0d660f9c7ad408b80be1844121800100aa013c0db806124b212247ad964f07c64bc2043c61100aa013c03f808500c2021c0458f831f1216941f18f7c8117166c2ce8f8507c63dea043c055010e0f8c045808d9eb2544c7ab408b80be589c1b482c1038e39b2043c05f00aa3d6c74381c706d10216308972900aa0f6c1f383e107d202147ad8e8723c63c72042c1d7009e3e247b38f7918e65f3c7bf803d29d501fe02f86110486000402a804f1f1a3dbc030925900fe0fe4041859d1ed6184c7c0408380aa49640418e8123c63c4a041c6131d12478c78f407f800222dc2cd8369038e3a043098e8880ef000445b8f6f09c629ea02fc051000a015402f80758c963d6a036c055009e01ac7ad86130171017e02a804f000e3d64b67805f279e01ae51d857105590196c0394b72baa15fca384061855a518c598403d8aee00f202fc05500fe030a02dc2ad0ae22d0a02bc01d0466064a02ac025000a0984b50912d2d42013cbf1822f09fa0014b50822f00aa192cb8e804f05ca50d416f86bf0d720b3c09f80570446017c62491dd00b5017e002864b07fe0fac8109815116d016e78c83ff0c0d015e17296a112620af4aa390790c0d0156b508d9d045e0b9416f82cf027e37f40a3814518e645b47434053800a45447cc80ee80a35a841b1404f800a1c9c28b84dc808b0b7c87592bb22da5ae201fc13f059e0b8200cc7170e2a04acaaf966720e607fc0574017801656bc26c401389fa13e4044400b800a1c5c00987030d6e1c2c2b2800b0aba07bc11486df0d9214fc15e88f3002e39f4aea86850031005e0f782ad002e01ec21d8e7c802f07bc00b403d8ade28a200cc53f296e10ec36286730aee0d148a04013800a1c5c26e80050e2e0064009907d1859004e00c8013007a03148cd985e807b004c01e84db000a159401f982d0ac623ccb578019244e01a4009855d03de1c5c238853f19e641f4c2f943508ba086402d403f803247b400984db0d7e12ec25c83c0807b00648f6803d0d7e12ec25c83c10aca00641f583fd0ac6489c009855d03de0af4237403d8026136a017c4fd0ada3a8a00cc00500264e6c38b847100320f5c26d86bb0e320bd200cc0050aca15740098563080656a402882290566136c679939b056e429435f871720fa492c12b4013800a1bdc2b2855d11e61c5c23884d507ba0fdc00595f105c607bc0859437183a0af40f782ba80175eac002855d03de1c6400584db264608a42b1853f0e2e0e5481c801308e20e9400c939f21c2042c19b80250396050489080c52b520864051802f0d8a4fdc42d803d2a9e458489684fd19b900f614f8047067e1cc2017c1ef296e0484aa780751cc50096ac880048033001438b84710aba08a481c81ef0ac61c6460e922720420f7c1fb90411c0a031cc0a930905b6564400c82d8802f52dc73e4013800a564400584db0aba158cb578719264608a417883a52e5e448401a80132b52) (q (ReplayFast.packedGroup 6 0xfe80681ab0e360264146401181760012007c04f14b9002602789ca800f00140078067007e010400384f3001230446d180111d82016403a860b009a3e3a03ac3f71f410136262804c80b3021404d404d804a04cc4f88a21067e17dc0b640118b2245b48cd8e292aa1001e0208067004a001c04e804c800f0014020803f004a1644083800112e608bc003870107d244b4995868300b24ea431f80112e3901660128007225a30b41f4822f0b223ccc6f68d9309d205147a083671ced001e0028025045e01c42c88db3022e4584cbd8471000e15bc38e825b1f8a307c0d54007800a00940388591045e36cc08b916132f611c4b8e86d30b4e212c42388211fd61c7c7e080252e3a44b400384ad09d6090c2844041807e019c012804100b201d4117807f004a364c0a381511bda348473b4075800a025c000405980ce00247924041807e019c0128591020e01640048c111b4631ec0aa8133008227c419f90110dae14b483b953f0cd203e45114041800a31ec0aa80250b22000426280411f1e0b6c03a86f70dfa193432591dd05164f3c1c28e8b20165752004c025001101660418058811703ec0724083804a091202cc06700b2013401f80250b22020c1174059800a000401f8067004a0b6c84d808b0e021bdc3259157227e0e3402c408b807e019c2c88075010747742f34075804a08bc7d0403f80ce493495e803f00ea083400280250596074495e942b00023cfc37c870101163f44041408ba49a081ca1580251e56022c1a989f281170b2c8a88591000215c40498f4102ea654c0fb818680eb019c92692bd007e13cc106820728560b2c8a885910002022cca980750912161a045c0830b363d0203ac00532a640e424480750812100c37b81f68107164473b81ef0fea593c0b7856f1e8100fe00292bd0146019c9268025059607442c8916d2336032401f8dd11d1639941768e831d3e025404183f713e2654c6be403f800a4af48cd80c9018e028c9268025059607442c880010116025437c870107d2654c01f8fc68117466c064916b059616442cd99531e81020e6e880831d35019e2c880252c4e48640458067033e39dc0468d97014207540e68f410ade15c485782d28143022c01283632c4e466c0cf8d970206164490c8e7703620b2c0e885e706d20a640508f410ae215cc13b80e718c1028601281b6811b0014012819f00021c0479f85910b3606dc7a04067804a0282007c025001e019c046804d01434af41b1404d814201347d040a1800a009400080a10147009430e408d800a019c0128001011a02861b18096813b0014000919b2c4e025e7ce87011f4102360128087000a000479f87011e8501be077800480cf001401280010696019c16d806f011a0744926942b012a1c0428b9997012e179c0e196a90616365a04bc0050a2e000438086f922da0fa48cd80c7019238a401f8e191d3a05146da4095841a3cfa046c00500ce0094bf18973045e145c6d9811722c249cc1458f3e80df0014012909d286a5854bf14067800a0d2c0128067055e4934bf185172c2a50e479f4067800a0d2c012804d1f86145c95e97e2809b001401280010e02192c7638ef7048e01fc79f83eb01ee457495e80588083001476082471e4a3ba47d0864b2871003e0078025009a0d8c0338041010a5e5c4b9404186c608bc6d1810300ee3e3c0468161104a20ac3b587472d3a53b40568e5103ca34a4020806f301e31ea046c00509ca138c7ca8f9f09120e04b0a964e80ef131408f84a50271019e1b180830c3e08bc0998e8b1b46019c63d80711a52038c27193c080cf0d8c041822f1b46040c7458133012a0c0c01d815b00de1d043b581312b8e516c885968e809b13cc01292bd009a020c0338077010f08346c74077aeea020c73b8d93020600ec03787410e861dac85381312b8e523408d4067a57a009403b919b00cd01de95e82cb004a031ca8d820d00ed020e0a4814d1af101de012962701923c940419996809b4af48b6804d00ee03ec6304077a2da0094033c10518c10136002802505965b0c0f281c3257a1874279814f30ca021c08281eb03e648dc2b0816f0e4e01bc2e587410e8e1dac415816109ca019c03b8489009a3bd2043c005029e032406f80fb2c4e01bc3a087430e8e1dac853882b02c213940268ee91b0e3bd4ccb8103023e58541c08ef0809b3c949108d92801f0094046800f0596074404380fb1bd9003e046808b004a003c09d90231c06356c0268973098a3832007c08d0116009469080251c06356c0078c36811b13cc012808d012e0b2c95e81d122d637b204bc00500e2022c012809701365f8c9dc973d0b9a49ccbf3889922c1026e01b8e8a812f0014038822f0266380c7458da31fda4c440d1980713a2585424e408d811600940468c7b186e309c6268fed02a650ac117408d811613cc0128097011a0b2c92692bd03a208346f6408d804a02347f68094812f055c0aa8d78812b08bc7458da30606394401d81af03060d82046c0251c0630741174087804a021a045c02506c6589c043c2cb03a24af40828dec810b02147018025027631ec0aa8da2810b05246d14083800a5cf42e6806703f901fe002800119161c04644407786c652b462f4075806205d47d8406d800a08a401084d7074a11c42bc9729004d01ae28a800480c30af4797405f9a3e) (ReplayFast.packedGroup 6 0x157400285cb01ae0a9c0608039314e03d4079401f80320d8c03580e90072002c01a84d700421fd481c80d50891006600a806b0032006e81c82c48033001404d806b002e0a9c0238363089201b401980d5019e018c2bb93a52e763bb200ac0050aba01042e940058e2e013426f83a5076e00540268039004a005c00282a702e21c5c04a8093058a136481c86bb0d7e12ec171822b0056006c00c806280370af404f80f11cf9005638b8715009a4c8c00a83b705e23d8a00ac717009a137a002c0950e2e013400280d508fa51a401280d9281252b406480d72e52009c04987f520420052002c171012a024c38a8035000a00ac040801b00fa4ce499193210456043c73e4005806a1c5c041804d000a505400f82cd0d82041426f410f857a084421d41058126008481c8025009a005c15e809507be307401ec03d1e95007e0b88717009a137cb9782dc800b0a9c38b8715009a001400f817709b1007e00f821d2f51005621f8015007a665c7d3409d83c61cec93b400d813a0034066c6850d0604344fd867b020a097c986810b07da198c6c78293009a113c80d400d813a043c1a5924d049e0a9405182cb0d0a1a0c34581110d8a19ac0668943157a0d1410d95b32c4200343dd87bd10c221dc3d287df1b8e3f84bdc84e706ea10d444a88130501043e04e80a30d0a1a0c0878111819a2d1a087c0cd157a0d1408740cd8bd6033204ec09d15660af41b186850d060444b8e822f006a01d4052811dafc6078c73e411182222d1c4fc8035014a39bc08dc1e3168104467958075157a043e1b7821b0fb61f7c21e8e1d0cf22c8204ec6850d0602740868b46813b0d8c362866b0cf60434589971d2fb60cfc0ca853f0e36027402680951686167c7d2410d8cf6370403f80752f160494c25922e821719ec16581d1020a097cb3a930d3252074a082d40d0eaa1a1c12f92e10d7a5fa202fc22f12e6140cbf14039858a0a9c1db83a5076a00d4082805f0fea3bcc60f81ef2c960a9c01c81c71a76018a01cc00b09b20b143fa96cf054e12ec01a813d2e563ce401c810b058a1fd4b54800b09b212ec09e82bf006a22cc34282ac82171a1400e4039858a1fd415f81ef030256ac00584d9006a00e44d0801d0aee15bc5e6844b023a2baa01cc03d192a3f246a780391f7d017e00584d90d6e0b141538035012602a4ca180c100bd0426028871e807310bc01c4105874a00d41eb83dd016a1fd2000d427000103f60fb8000818750dc000408d811a0002042c0850001020e0418000815f0b6c000405980b20002026c04d0001013e0278a4a806b01d401a409f9ab222cc61488ac806b000404f80350b8a460402691e52b55027e04f81d7014a07bc06180af0a7e15942b3819d004a039ca1580fd289a6064080c493000d03f6bdf95330d8a1b1c3528197310a5ffc1138bac815f009405740b780e265e2057c0a52d9e02bc11e94452db502be000803500fe17ac32095e5009a02940f7871b0c7a194c8b396cf018603f4035905d07b60f4c1f480b710d20a5c14e80af2eed02de69080e72d9e41740f280b681fb0004026807f1d661c6c2f5865529f1030e05281ef018600942c740c3806a01ac0008035014a01340f7807f0fea0094073900d01fa04048ee87712046027c1c280c30bd61b04ad780b682030a3cb2d40b7816e3caa07ec00103de0b6cb2580fd1fc647740b240fd804a0f4c67740c380fe030c1c48cef2705030e49b825b25a502de22d9993045d027e01a8001004a030a02ac07f0bd6536201ac07f012e024c8ee80252d9e07bc02a82f1047a17ac320809f07a600d204fc22302c900d602a807f012e024c0f785eb05e25dec04f97d10e2e3d8c81190bb006a044470a83c2813f01fc04b809303de1fd4b6780550e2e56ac07e809f105206a202ac07f012e024c02a81ef0e2e0a9c05b40bf812607bc38b923280ab01fc04b809303de5f4408296cf20ba0094073810703ae02fc02a8101156901561a2805516560d4c3378c09218d02fe03f8097012607bc05f96cf20ba009408381d702125b3c82e834501ce3d1c281810113b1042603f809701265f4408281090d8e54ca084d8a30a063d1a082c7170e2a01fc7dd85e301f20a8479880e5324502fe03f809701265b3c82e802501ce041c0eb80890d8e041408080be820b0d1455c810186a63caa05fcab90cde537a05bc0b709b256240cd80be81f752b41b490f10572474207cc06718dd03ce000840300b21012078d89f2e4a655a001c3370006056c847403fa2ae0af43ad831b007d03be4b980e28067090412180332bfd03b62b5857703fa03ae04985ce81d3002cc5440e7ac4e4862072c11120c5038e02793cf1521037e019802b003e34ea04ac0950001036e0278a9081af122406ac00b07ae0e0425c84d681a70d4c4e24005830a0012066d47b0009032e2488004818b11c400240c383160012060c439000902fe0f8800481770f4400240b9b31a001205bd983000902d6118800481675c0c00240afa1ba0012056d741000902aeb9e800481535c1400240a7a4e60012052d61500090286aa08004813b4abc002409ba11a001204cc5170009025e3818004812b1bf400240938e4e0012046c6f90009021637b800481071bd4002407f8dbe001203ac64b0009019e326800480b31c04002404d8dfe0012020c5130009))) (q (ReplayFast.packedGroup 6 0x3064c3740118c120af2004c02b257a00241a5924d002a41cca158011002e009c1dc922d035614a401e402780564af4004834b249a00548398011002e034401280d2802b4af41a5924d049e50ac10c8017004a182400a86b501f2049c0138174802b50ac92681270bca0392004c02b257a08648a88011002e00947959627002a00c4bbd94932c6e034402a80bd001100c60528025295a0b2cca9807f0022589c73e801b257a45442d6803105722dc402a8eb31dfa073410390730cb63d2c79e80fd1c923474068804300c100c603f9712802b00140088017004a3cacb138e7d003652b401592bd04320054c428de10b5a00c4b5793cf144627ec50b803304a6153c6f98ed30b220a8c34593c703620a42019c005142e12a40808a3a8063001405d810700620374a5b90d72ba900c60028017310a628c97793cf13d100560128f2b295a46840158015289500260028009305a270c50686c70d550056165802521e201bc09380b3253e0e9c49b80148057005c012802a8023005c0128011003645b495e822f1e55004600b8025002200ae117998680235ddc0578035004a5b0c0e1801103de07ac68f8099094e5072008c025002e5ddc05796c3038605bc00880c903d2589c9f98f2b332e15bc7a54011804a005cbbb80af2d8605bc0e1815b043207cc05380bb00223cac926824f050a009e002835313e227bc4ec86c7068a3ffa008c0350696005c9e78005144600442a195de804305048948f2a803700941b196270041005e00b801b0232045c08a8025004e00c401a803300563cac01b92bd2eee5c74038980f1a3a38947978ed31d6e5ff4263839700f60e6413c874b012100de012916d1a420642015c02506c6589c073918f05964af40e8802a806700d401280c3286a0b8a018c027004a00c401983631e56009401b8d711fda06942b0811c806f0094038922d0356068cbf1825b02b6078c847912c8067009416592bd03a23584038919b0096068c063962702d63acc06f80532f0d00c601380170036045c0128031015e00cc0e88e7d004e005c0a28df280670d8c8b08e6f02a200dc62e4031804a4af41b191611e55009e00b801b022e00948948c19004e00c401992bd05c645841678143316900ce0128017183244a400d8117005245ac8b08141007100c615e9129135e00c4019802905864e746b04027857a009400b91dd23be02a4690808d0d72009c1714039b19e05140a88044806700946b0936d028500c6894915700e203dc8b58c41007e068a015c099330a01c48b6922c80530094043401b800a00a4015808903c6041c00d8609004a00c4ba181970722163c5844031800a00a4015808903c6005c012835306e61f647f596e704b600c401980e71e5500ce1dc83631cdd00c69198c1932e245a48ee98ce8057001404481e3004a07bc0078e7d06a630647484029800a006c0128017014a02a404686b900460b8c013800f06a6038a013c0a70ac200a4145919b005d006e0128017057a006c05280a901321ae4011802f00e2009c973922c804f0014c09800f17b6036a011c005012600942be80010ac203ba00dc005057a009400b808903c600ac011807f011a1ae4171802700363484017c4b502aa3ed200dc0050112009460e801b03a225ca013cc2d22da39e40a48dc880470014015808903c60af4012802700e265ec04b8c2d09e60fec1fa83e9005e45b495e8022805f06ac0d18ce91cee39c473985292a321d4a015c0050112078c08382bd009e07bc5fe866f2b39009e002808903c60af40128017004e13cc0aa8fb5012e02fc6234027800a0af404481e3004a008c16581d10321008e0028107057a00944b9836330123c9c60490111cde01343349601201607ba001c2d10005006e60e9425273e54ec0a0813f0346553c01895a908a6465200bc0170036009412f8d8f1b2d006e012801700360294011802709f2004489693ce804f00144b980ad01c5008e00d80170172017404c80a5004a0d8c7d280051bbd006e012801b008e5f8c002801701121b1c0838025279e008c314977b0c1e0ec45cf4023800a0224363833f020e4f3c1b797db0fb219ac7f58b4117ca1114086401b800a041c00d8005004a008c58482d516b5008e00281e3004a0cfc1ec805706b62eb200dc1e318a20014083802506c6005c89681e3004a008c58593cf00360ab4c878b6a80470cfc86282ad006a3a42010d19b2579006e0f185030cd61b5c1a9892506e602742b985750fb61f743ec849710b2205c3bb87c71fd61344265815929320e6c1cb86ad0d6212c434685fb208607e413d4019800a041c33783452a06046ca994017857a365a00ac2630225002e0b7825b034d0026004800580d6002c26c8005002a1adc0358096802b009402c800b09b21aec26f83a5076e0b14042801522a24af478580230412037c0b380fa802b009400a8591002e01ac01c8a9d03dd005e03580150b22006c03582c500d600541b18019002e009caa7802124fd009e0358019002a44b40f1802e803300541b1822f00d6002caa7802700310086035800b000a0ff41f8962d012d00660478fa4802b0064bf180b500325f8c2ae8021002a0104013c3ef09bd008600c97e30082157401c84de8033001404d8019003f4f3c1564019800a0064035800b09be13641f780a08033006400f8041006a) (q (ReplayFast.packedGroup 6 0x80c01580251f56016c007802114b5002e000809900120ff42b080370ad6001c34286d31f56042403788af0009001e0018001004a01c400580130132002400883fd07ee0fac2b080070156006c8b692bd2e3a3e5c69580491f210046000802b008a1b1c009809900120ff4006855f03fa00740088016802700ac001805d17ca28ec00982031551004e015800300ba2f94012830d01622bf403086c7168619ac12997db0d064c34023400b8056008c0018025001601740308be5061a1b1c12c866b2fb64f1c57e80470b1e2aa2006c00100a603d4055400b80560ab401486c709f2005a001c0150056002403a80250006003400980250016000c2c8805d0d0a4cac7d581e30b56080c58c804f14bd005600480750016164400a941b0ae201f2009c00309e6140c27a803100f9002e012800b002600ac4fc40138056002c00c8005168d002e005835305aa006400f400b8032012c0158a3e800700ac0128003007200641a993cf0075000e00c804103c6000c15680250b221a1436996190026009c005856f2835009e7d5800e80170004038825b016e002a009cfab0069000e0f180250b22017436a801300060f6416a89470d0a00d4007834b214200b2011c0690003000400cc075001100060158019004e00a43638001002f28fc3358025004627ec00b853f0ac24f1c4ea4017802e0d1402b89e8802f02640ca93c5091e005a014c02b008a060401d866b004a029c01f821f0cf600f2000c01900020ab2008c543004a1b1c01484750022299cb9a9502805300ac38793c500b5004636380250a8611d4bed801114ed00060158001004e009425684f90d8e026400c802f168e00a42a8854f14ce013c5904029804a19acbed8b130596074495e8029118100be0008027004a02641a995f701da34844608c192cb9000e009805d008a01840f183d905aa251c019803f0696000a013c02b004e017400c800900b200bc01d806103c61b14039866b072200f40198025002100be015800900b2009c02e80190d8e010c5f2866b04065f6c5548047004a0b2c02781d1061a2e7c026802f2eba0dcc1cc84cf0fb5010e015802700320094006c2ad05aa0034995402780320056015805d1476015451f80430cd65f6c01180150265006600080270032012e01580252ed24f3a013c0011f56001400cc6d30d0a19ac4cb886d10de21644328f9325e50016015800900b2009403193cf06965ff49278abb004e0062000c065000a017c2798031009600040118c5c8003017c00084f30062012c02084f500d5010601280431f560102025c001004a017c025805f00ca0144b77406580a200042c8802500be13ccb139219183a00ac000859100be13cc018802506c60d2c02e8055279e010c51f866b002b01e497782ab142e03744f44005804a306402f80250002164403280150009012e2c880130a060d4c02540658056017c2798031004a0144000859123ba36a462593cf0b3616944fd8a3f0cd64b3a028c02b0002164402e802500be13cc0188fed284a50ac989800500a2019c0458c4b0b36169463f8c7b01fe11fc25482bd135e0192033c0010b22009402f94251fda50ac0028c5c80a350940008591004a017c7f6942b000a4c4c0f18c4b01163172026c0251832363c47c927e804700941a989fa802f15ac01b4001804a017c279803100ce00240008363002e08bc028801f2a7630d4612810309ca01dc63c83dd18ed005e012800106c6017c279801702465974bcb804c802f0094000836300be13cc01184f9225a30d4690801680470094000836300be13cc0188023009a30d2028c02500020d8c02f84f3001200c41178c7f003e138c2708c3518f2348409a400180be13cc0188001257a0864014807b00a230c4271807d80d60ab203dc05f257a00a40008fb480a30094028806f13f6516c12687a5114901be01580250d0a3eac38f88af13f1019e279803100c2019c27c806d80da28ea033c02509e600c41568fab1661017e033805e80db00947d589f680d700947d589f280cf0164004405f80be31f463180251831017e018805f004a0b2c05181d118ae30e41768c63057a44fc0668c9080bf0094018971d18c644fc3428c90800b001402f400f800a003a009c0050025001e002800680c700140cb403180620312030c00501110176002810680af00c49694055800a6212029c031314d013e01891e4809b00144b9404b800a2c92022c00501b5010e0028a22808300144f8403f800a2cb201ec00515c900ee0028bc08073001459540378062172a01ac005161100ce0028b6280630254004402b80ce0022013c66f068a1b4c3428871132e305429f886b03ae03ac7f592b28043265c9af91f0802f005c6388d7502aa312a00bcc7d31563a32008c2cb0216493c15c96748013005c01280091fda5094a15822f004100260128009002e028c11783631e56001401280a3002e08bc09982af22ae44a415e94392136451c05280cb052a041cc4286692f05002600b802500120044117801580524af2008c009057a0044038942322d60f32008c0050012004415e826b004a306400b80151b4e3bbc640986f279e00ec014828925ee288c4fd8a3f026634bc783866b0c5e0cfc07098c721a1005600482bd04d6009460c8017006a00541448d2f1b4e38247488c2b246206246a44015804a) (ReplayFast.packedGroup 2 0x3200ac01180010006002c002806100ba001c01280091f562d0412c866b15720084a2f8b1c801700ac0018007000a002c02e80251f562d041018a628017000c0364005800200ac0038025013200241fe800b001a14fc2af8fab001e016c002804b004227ba002cfab000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40479 : (runProg 6 (evenMask 217) (s40479,get4 s40479 0) p40479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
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
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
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
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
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
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h52 h56 h63 h64 h74 h76 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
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
  have good : Claims4 f s40479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z827 1),(R (R Z4817 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1865 100),Z6337,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2586 u52 52),Z7258,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5005,Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z6854 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2818 126),(R Z7446 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,Z4103,Z387,Z387⟩,⟨Z1374,Z5298,Z1374,Z1374⟩,⟨Z2254,Z6974,Z2254,Z2254⟩,⟨Z3117,(R (R Z7633 u24 24) u28 28),Z3117,Z3117⟩⟩,⟨⟨Z652,Z4562,Z652,Z652⟩,⟨(R u65 Z1689 65),Z5575,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,(R Z7086 u74 74),Z2429,Z2429⟩,⟨Z3449,(R Z7762 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z899 90),(R Z4862 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1905 117),(R (R Z6737 u24 24) u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2644,Z7289,Z2644,Z2644⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨(R u7 Z1146 7),Z5030,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2067 100),(R Z6889 u74 74),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2933 57),Z7482,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4232,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1447,Z5459,Z1447,Z1447⟩,⟨(R Z2318 u61 61),(R Z6995 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7698 u24 24),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,Z4631,Z693,Z693⟩,⟨(R Z1738 u36 36),Z5736,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2467,(R Z7138 u74 74),Z2467,Z2467⟩,⟨Z3505,(R Z7789 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z4892 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1948,(R Z6769 u28 28),Z1948,Z1948⟩,⟨Z2663,(R (R Z7343 u24 24) u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z318 71),(R Z3994 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5224,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2131 u107 107),Z6911,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7534,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4344,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 Z1509 62),Z5488,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2351 62),Z7024,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3351,(R Z7724 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),Z4704,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z5774,Z1758,Z1758⟩,⟨Z2495,Z7179,Z2495,Z2495⟩,⟨Z3534,Z7843,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,Z4958,Z1060,Z1060⟩,⟨Z1975,(R Z6834 u24 24),Z1975,Z1975⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7413 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4031 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5270,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2194,(R Z6930 u52 52),Z2194,Z2194⟩,⟨(R u121 Z3048 121),(R Z7593 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z621,Z4413,Z621,Z621⟩,⟨(R Z1600 u96 96),Z5545,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2390 126),(R (R Z7051 u52 52) u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,(R Z7742 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u32 Z775 32),(R (R Z4775 u76 76) u107 107),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u100 Z1849 100),Z5826,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2530 u53 53),(R Z7225 u52 52),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z4821 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1869 100),(R Z6497 u24 24),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2608 u122 122),(R Z7263 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z268,Z3863,Z268,Z268⟩,⟨Z1114,(R Z5012 u107 107),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6874,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u56 Z2832 56),(R Z7452 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4199,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,Z5421,Z1381,Z1381⟩,⟨(R Z2264 u36 36),Z6979,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3121 u122 122),Z7667,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z663,Z4583,Z663,Z663⟩,⟨(R u65 Z1698 65),Z5711,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7112 u74 74),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3455,(R (R Z7766 u28 28) u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z910 90),(R (R Z4869 u76 76) u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1919,(R Z6744 u74 74),Z1919,Z1919⟩,⟨Z2648,Z7298,Z2648,Z2648⟩⟩,⟨⟨Z298,Z3885,Z298,Z298⟩,⟨(R u71 Z1161 71),Z5037,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),(R Z6893 u74 74),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2940 57),(R Z7486 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z503,Z4247,Z503,Z503⟩,⟨(R Z1470 u61 61),Z5466,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2325,Z7004,Z2325,Z2325⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7702 u24 24),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4651,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1743,(R Z5753 u107 107),Z1743,Z1743⟩,⟨(R Z2477 u64 64),(R Z7146 u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3515,(R Z7796 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z4926,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z1953,(R Z6783 u28 28),Z1953,Z1953⟩,⟨(R u100 Z2695 100),(R (R Z7351 u24 24) u52 52),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4007 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5229,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2157,(R Z6915 u52 52),Z2157,Z2157⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z550,Z4362,Z550,Z550⟩,⟨(R u62 Z1520 62),Z5497,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2360 62),(R Z7032 u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,(R Z7729 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z740 71),(R Z4740 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1787 u36 36),(R Z5791 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2500,(R Z7191 u24 24),Z2500,Z2500⟩,⟨Z3577,Z7847,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1070,Z4964,Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z6838 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2772,Z7428,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z341 7),Z4055,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,(R Z5277 u107 107),Z1352,Z1352⟩,⟨Z2207,(R Z6935 u24 24),Z2207,Z2207⟩,⟨(R (R Z3092 u52 52) u64 64),Z7600,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z629,Z4515,Z629,Z629⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5552 u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2396,(R Z7062 u74 74),Z2396,Z2396⟩,⟨Z3420,(R Z7748 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z799,(R Z4779 u76 76),Z799,Z799⟩,⟨(R u100 Z1853 100),Z5845,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2542 121),(R Z7240 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z4851 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z6581,Z1893,Z1893⟩,⟨Z2613,(R Z7276 u52 52),Z2613,Z2613⟩⟩,⟨⟨Z272,Z3873,Z272,Z272⟩,⟨(R Z1124 u94 94),Z5016,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u56 Z2038 56),Z6880,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2864 117),(R Z7459 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4219 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z5425,Z1388,Z1388⟩,⟨(R u100 Z2279 100),(R Z6983 u24 24),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 Z3193 62),(R (R Z7688 u24 24) u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z667,(R Z4595 u107 107),Z667,Z667⟩,⟨(R u65 Z1704 65),(R Z5720 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R (R Z7122 u24 24) u74 74),Z2454,Z2454⟩,⟨Z3470,Z7772,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z924 20),(R Z4876 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1930,(R Z6753 u24 24),Z1930,Z1930⟩,⟨Z2655,(R Z7305 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),Z3955,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z5049,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),(R Z6897 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),(R Z7515 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,Z4316,Z514,Z514⟩,⟨Z1485,(R Z5474 u107 107),Z1485,Z1485⟩,⟨Z2336,Z7008,Z2336,Z2336⟩,⟨Z3323,(R Z7711 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),Z4666,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1750 100),(R Z5759 u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2484,(R Z7158 u74 74),Z2484,Z2484⟩,⟨Z3522,Z7822,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z4930,Z1025,Z1025⟩,⟨Z1960,Z6790,Z1960,Z1960⟩,⟨(R u117 Z2746 117),Z7365,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4018 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R Z5259 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2162,(R Z6921 u24 24),Z2162,Z2162⟩,⟨(R u57 Z3022 57),(R Z7585 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,Z4380,Z557,Z557⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5534,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u62 Z2367 62),(R Z7036 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,(R Z7734 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),(R Z4744 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1792 100),(R Z5800 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2505,Z7197,Z2505,Z2505⟩,⟨Z3594,(R Z7852 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3829,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1084,Z4971,Z1084,Z1084⟩,⟨(R u7 Z1992 7),(R Z6845 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2789 62),(R Z7436 u24 24),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4079,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z5283 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2215,Z6942,Z2215,Z2215⟩,⟨Z3102,Z7607,Z3102,Z3102⟩⟩,⟨⟨Z638,Z4531,Z638,Z638⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5559,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u63 Z2407 63),(R (R Z7071 u24 24) u74 74),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3427,(R (R Z7752 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨(R Z808 u96 96),(R Z4803 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1857 100),(R Z6145 u74 74),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7245 u24 24),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z4857 u76 76),Z864,Z864⟩,⟨Z1899,Z6726,Z1899,Z1899⟩,⟨(R Z2637 u52 52),Z7284,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨Z1129,(R Z5023 u107 107),Z1129,Z1129⟩,⟨(R Z2052 u36 36),(R Z6885 u74 74),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z7472 u52 52),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨Z455,Z4226,Z455,Z455⟩,⟨Z1392,(R Z5455 u107 107),Z1392,Z1392⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6988 u24 24),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3207 126),(R (R Z7693 u24 24) u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z677,(R Z4614 u107 107),Z677,Z677⟩,⟨Z1729,Z5727,Z1729,Z1729⟩,⟨Z2459,(R (R Z7128 u28 28) u74 74),Z2459,Z2459⟩,⟨Z3498,Z7779,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z4883 u76 76),Z958,Z958⟩,⟨Z1939,Z6760,Z1939,Z1939⟩,⟨Z2659,Z7335,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R Z3983 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5215,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6905,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),(R Z7522 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R Z4335 u107 107),Z519,Z519⟩,⟨(R (R Z1497 u94 94) u125 125),Z5481,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z7019,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,(R (R Z7716 u24 24) u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),Z4687,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1754 100),Z5766,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2488,(R Z7167 u74 74),Z2488,Z2488⟩,⟨Z3528,(R Z7828 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1053 117),Z4952,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1971,Z6815,Z1971,Z1971⟩,⟨(R u117 Z2758 117),(R Z7393 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4023 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z5263,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6926,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z3032 57),(R Z7589 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4391,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1564,Z5540,Z1564,Z1564⟩,⟨(R u126 Z2382 126),(R Z7044 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,(R Z7738 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z764 32),(R Z4769 u76 76),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u100 Z1845 100),Z5817,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2515 57),(R Z7204 u24 24),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u24 24),Z4977,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u7 Z1997 7),Z6849,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7440 u24 24),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4086 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1369,Z5290,Z1369,Z1369⟩,⟨Z2246,Z6968,Z2246,Z2246⟩,⟨Z3107,Z7624,Z3107,Z3107⟩⟩,⟨⟨Z647,Z4548,Z647,Z647⟩,⟨(R u1 Z1663 1),Z5566,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2415 63),(R Z7077 u74 74),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3441,(R (R Z7757 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R Z4807 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1861 100),Z6269,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2581 u52 52),(R Z7250 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z4818 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1866 100),(R Z6357 u24 24),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2596,Z7260,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5006,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6857,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2825,(R Z7448 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4115,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨Z2255,Z6975,Z2255,Z2255⟩,⟨(R Z3118 u122 122),(R (R Z7641 u24 24) u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z653,Z4563,Z653,Z653⟩,⟨(R u65 Z1692 65),Z5579,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,(R (R Z7097 u28 28) u74 74),Z2431,Z2431⟩,⟨Z3451,(R Z7763 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z907 90),(R Z4863 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u117 Z1909 117),(R (R Z6738 u28 28) u74 74),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2645,(R Z7290 u52 52),Z2645,Z2645⟩⟩,⟨⟨Z295,Z3882,Z295,Z295⟩,⟨(R u7 Z1148 7),Z5031,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2069 100),(R (R Z6890 u24 24) u74 74),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2936 57),Z7483,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z493,Z4234,Z493,Z493⟩,⟨Z1450,Z5462,Z1450,Z1450⟩,⟨(R Z2319 u61 61),(R Z6996 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7699 u24 24),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4643,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u100 Z1739 100),Z5738,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2469,(R Z7140 u74 74),Z2469,Z2469⟩,⟨Z3509,Z7791,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R Z4896 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1949,Z6773,Z1949,Z1949⟩,⟨Z2664,(R Z7344 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z319 71),(R Z3995 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5225,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2136,Z6912,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7535,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4349,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1510 62),Z5489,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2354 62),(R Z7025 u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3352,(R (R Z7725 u24 24) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),(R Z4734 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨Z2497,Z7185,Z2497,Z2497⟩,⟨Z3572,(R Z7844 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1062 117),Z4959,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1976,(R Z6835 u24 24),Z1976,Z1976⟩,⟨(R (R u117 Z2769 117) u125 125),Z7414,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4042 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5271,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2196,Z6931,Z2196,Z2196⟩,⟨(R u121 Z3059 121),(R Z7594 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z623,Z4414,Z623,Z623⟩,⟨(R (R Z1601 u96 96) u127 127),Z5546,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2391 126),(R Z7055 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,(R Z7743 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u32 Z777 32),(R Z4776 u76 76),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1850 100),Z5830,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2535 121),Z7232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z4824 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1870 100),(R Z6521 u24 24),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2610 u122 122),Z7266,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z269,Z3864,Z269,Z269⟩,⟨Z1115,Z5013,Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z6876 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7456,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4211,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5422 u107 107),Z1384,Z1384⟩,⟨(R Z2266 u36 36),(R Z6980 u52 52),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R Z3123 u122 122),(R Z7671 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z664,Z4584,Z664,Z664⟩,⟨(R u65 Z1700 65),Z5712,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u127 127),(R (R (R Z7118 u24 24) u28 28) u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3456,(R Z7767 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R (R Z4870 u76 76) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R (R Z6746 u52 52) u74 74),Z1924,Z1924⟩,⟨Z2649,Z7300,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z302 7),Z3886,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z6894 u74 74),Z2083,Z2083⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z506,Z4248,Z506,Z506⟩,⟨(R Z1471 u61 61),Z5467,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2330,Z7005,Z2330,Z2330⟩,⟨Z3317,(R (R Z7703 u24 24) u52 52),Z3317,Z3317⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4652,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1744,(R Z5754 u107 107),Z1744,Z1744⟩,⟨(R Z2480 u64 64),(R Z7147 u74 74),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3517,Z7809,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z4927,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z1954,Z6784,Z1954,Z1954⟩,⟨(R u100 Z2700 100),(R Z7353 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4010 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5230,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2159,Z6916,Z2159,Z2159⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7578 u24 24) u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z551,Z4363,Z551,Z551⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨(R u62 Z2362 62),Z7033,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3372,(R (R Z7730 u24 24) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R Z4741 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1788 u36 36),(R Z5794 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2501,(R Z7192 u28 28),Z2501,Z2501⟩,⟨Z3579,(R Z7848 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3826,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1076,Z4968,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z6839 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7431,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4063,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R Z5278 u107 107),Z1355,Z1355⟩,⟨Z2210,Z6939,Z2210,Z2210⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7601,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z631,(R Z4519 u107 107),Z631,Z631⟩,⟨(R Z1605 u127 127),(R Z5553 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2401,(R Z7063 u74 74),Z2401,Z2401⟩,⟨Z3422,(R Z7749 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4782 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1854 100),Z5855,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7241 u24 24),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z4852 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),(R Z6713 u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2632,Z7278,Z2632,Z2632⟩⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,⟨(R Z1126 u94 94),Z5019,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u56 Z2044 56),(R Z6881 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7463,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z436 u74 74),Z4221,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1389,Z5426,Z1389,Z1389⟩,⟨Z2280,(R Z6984 u24 24),Z2280,Z2280⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7690 u24 24) u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z669,(R Z4599 u107 107),Z669,Z669⟩,⟨Z1706,(R Z5723 u107 107),Z1706,Z1706⟩,⟨Z2455,(R (R Z7123 u24 24) u74 74),Z2455,Z2455⟩,⟨Z3471,(R Z7774 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R Z4877 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1931,(R Z6754 u28 28),Z1931,Z1931⟩,⟨Z2656,(R Z7322 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z307 7),(R Z3974 u76 76),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1171 71),Z5208,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z6898 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7518 u24 24),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z515,Z4330,Z515,Z515⟩,⟨Z1487,(R Z5475 u107 107),Z1487,Z1487⟩,⟨Z2339,Z7010,Z2339,Z2339⟩,⟨Z3326,(R Z7713 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),Z4667,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1751 100),Z5761,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2485,(R Z7163 u74 74),Z2485,Z2485⟩,⟨Z3524,Z7823,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),Z4931,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1963,(R Z6791 u52 52),Z1963,Z1963⟩,⟨(R u117 Z2748 117),Z7371,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4019 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z5260,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,(R Z6922 u28 28),Z2164,Z2164⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7586 u24 24) u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z559,Z4383,Z559,Z559⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5535,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u62 Z2368 62),(R Z7038 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3380,(R Z7735 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R Z4745 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1794 100),(R Z5802 u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2506,Z7198,Z2506,Z2506⟩,Z3595⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R Z1097 u24 24),Z4972,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u7 Z1993 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),(R Z7437 u24 24),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4080,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z5285,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,(R Z6944 u52 52),Z2242,Z2242⟩,⟨Z3103,Z7609,Z3103,Z3103⟩⟩,⟨⟨Z641,Z4532,Z641,Z641⟩,⟨(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),Z5560,(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64)⟩,⟨(R u63 Z2409 63),(R (R Z7072 u28 28) u74 74),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3428,(R Z7753 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4804 u76 76) u107 107),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1858 100),(R Z6157 u74 74),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7246 u24 24) u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z877 20),(R (R Z4859 u76 76) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u117 Z1900 117),Z6728,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2640,(R Z7285 u52 52),Z2640,Z2640⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z5024 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2057 100),(R Z6886 u74 74),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),Z7479,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),Z4227,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1393,Z5456,Z1393,Z1393⟩,⟨Z2295,(R Z6989 u24 24),Z2295,Z2295⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7694 u24 24) u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z680,(R Z4615 u107 107),Z680,Z680⟩,⟨Z1732,Z5730,Z1732,Z1732⟩,⟨Z2461,(R (R Z7133 u28 28) u74 74),Z2461,Z2461⟩,⟨Z3500,(R Z7780 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z4884 u76 76),Z961,Z961⟩,⟨Z1940,Z6761,Z1940,Z1940⟩,⟨Z2660,Z7337,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z315 7),(R Z3990 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5216,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),(R Z6906 u24 24),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z7524 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4339,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5482,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R Z7020 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,(R Z7717 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),Z4688,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨Z2489,(R (R Z7168 u52 52) u74 74),Z2489,Z2489⟩,⟨Z3530,(R Z7830 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z4955,Z1054,Z1054⟩,⟨Z1972,(R (R Z6829 u24 24) u28 28),Z1972,Z1972⟩,⟨(R u117 Z2761 117),(R Z7395 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4026 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1316 90),Z5266,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6927,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z3033 57),(R Z7590 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4396,Z599,Z599⟩,⟨(R u63 Z1566 63),(R Z5542 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2384 126),(R Z7048 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,(R (R Z7739 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u32 Z770 32),(R Z4770 u76 76),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1846 100),Z5818,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2516 57),(R Z7216 u24 24),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1101,Z5002,Z1101,Z1101⟩,⟨(R u71 Z2007 71),Z6851,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7441 u24 24),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4087 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨Z2248,(R Z6969 u52 52),Z2248,Z2248⟩,⟨Z3114,(R Z7625 u52 52),Z3114,Z3114⟩⟩,⟨⟨Z649,(R Z4554 u107 107),Z649,Z649⟩,⟨(R u1 Z1666 1),Z5567,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2418 63),(R Z7078 u74 74),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3443,(R Z7759 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R Z4808 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1862 100),Z6273,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2582 u52 52),(R Z7253 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4819 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1867 100),(R Z6409 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2602,Z7261,Z2602,Z2602⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1109,Z5007,Z1109,Z1109⟩,⟨(R u71 Z2018 71),Z6858,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7450 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4195,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z5305,Z1376,Z1376⟩,⟨Z2258,Z6976,Z2258,Z2258⟩,⟨(R Z3119 u122 122),Z7654,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z654,Z4567,Z654,Z654⟩,⟨(R u65 Z1694 65),Z5709,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7098 u74 74),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3452,(R (R Z7764 u28 28) u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z908 90),(R Z4866 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1911 117),(R Z6739 u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2646,Z7291,Z2646,Z2646⟩⟩,⟨⟨Z296,Z3883,Z296,Z296⟩,⟨(R u7 Z1149 7),Z5034,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R (R Z6891 u28 28) u74 74),Z2071,Z2071⟩,⟨(R u57 Z2937 57),(R Z7484 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z496,Z4235,Z496,Z496⟩,⟨Z1461,(R Z5464 u107 107),Z1461,Z1461⟩,⟨(R Z2320 u61 61),Z7002,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7700 u24 24),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4644,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u100 Z1740 100),Z5741,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2472,(R Z7141 u74 74),Z2472,Z2472⟩,⟨Z3510,(R Z7792 u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z4922,Z969,Z969⟩,⟨Z1951,Z6780,Z1951,Z1951⟩,⟨Z2665,(R Z7348 u24 24),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),(R Z3996 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z5227,Z1235,Z1235⟩,⟨Z2151,Z6913,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7537 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z547,Z4350,Z547,Z547⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5492,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2356 62),Z7026,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3353,(R Z7727 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R Z4736 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨Z2498,(R Z7186 u52 52),Z2498,Z2498⟩,⟨Z3574,Z7845,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1064 117),Z4960,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R Z6836 u24 24),Z1977,Z1977⟩,⟨(R (R u117 Z2770 117) u125 125),Z7418,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4043 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5272,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2198,Z6933,Z2198,Z2198⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7595 u28 28) u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z625,Z4415,Z625,Z625⟩,⟨(R (R Z1602 u96 96) u127 127),Z5549,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2393 126),(R Z7056 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,(R Z7745 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z780,(R Z4777 u76 76),Z780,Z780⟩,⟨(R u100 Z1851 100),Z5838,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7238 u24 24) u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4849 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R (R Z6525 u24 24) u52 52),Z1871,Z1871⟩,⟨(R Z2611 u122 122),Z7267,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1118,Z5014,Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z6878,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7457,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4212,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,Z5423,Z1385,Z1385⟩,⟨(R Z2267 u36 36),Z6981,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u62 Z3191 62),Z7673,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z665,(R Z4591 u107 107),Z665,Z665⟩,⟨(R u65 Z1701 65),Z5715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7119 u24 24) u74 74),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3458,(R (R Z7768 u28 28) u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z4871 u76 76) u107 107),Z917,Z917⟩,⟨Z1925,Z6749,Z1925,Z1925⟩,⟨Z2651,Z7302,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),(R Z3895 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z5042,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R Z6895 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),(R (R Z7512 u24 24) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z509,Z4314,Z509,Z509⟩,⟨(R Z1472 u61 61),Z5468,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2332,Z7006,Z2332,Z2332⟩,⟨Z3319,(R Z7705 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z705,Z4654,Z705,Z705⟩,⟨Z1746,(R Z5755 u107 107),Z1746,Z1746⟩,⟨Z2481,(R Z7155 u74 74),Z2481,Z2481⟩,⟨Z3519,Z7812,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z4928 u107 107),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z1957,Z6788,Z1957,Z1957⟩,⟨(R u100 Z2706 100),(R Z7354 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4011 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5233,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2160,Z6919,Z2160,Z2160⟩,⟨(R u57 Z3020 57),(R Z7581 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z553,Z4364,Z553,Z553⟩,⟨(R u32 Z1554 32),Z5532,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 Z2364 62),(R Z7034 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3373,(R (R Z7732 u24 24) u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4742 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u36 36),(R Z5796 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2502,Z7193,Z2502,Z2502⟩,⟨Z3589,(R Z7849 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3827,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1082,Z4969,Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z6841 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7434 u24 24) u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4067,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R Z5279 u107 107),Z1358,Z1358⟩,⟨Z2212,Z6940,Z2212,Z2212⟩,⟨(R (R Z3094 u28 28) u64 64),Z7602,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z632,Z4523,Z632,Z632⟩,⟨(R u32 Z1609 32),(R Z5554 u107 107),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2402,(R Z7064 u74 74),Z2402,Z2402⟩,⟨Z3424,(R Z7750 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z806 u76 76),(R Z4799 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1855 100),(R Z6057 u24 24),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2547 121),(R Z7243 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4853 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u53 53),Z6723,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2634 u52 52),(R Z7281 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5021 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u56 Z2046 56),Z6882,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2881 56),Z7464,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z444,Z4223,Z444,Z444⟩,⟨Z1390,Z5429,Z1390,Z1390⟩,⟨(R u100 Z2282 100),(R Z6986 u24 24),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3201 126),(R (R Z7691 u24 24) u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z670,(R Z4602 u107 107),Z670,Z670⟩,⟨Z1712,Z5725,Z1712,Z1712⟩,⟨Z2456,(R (R Z7124 u24 24) u74 74),Z2456,Z2456⟩,⟨Z3472,Z7777,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z4878 u76 76),Z943,Z943⟩,⟨Z1935,Z6755,Z1935,Z1935⟩,⟨Z2657,(R Z7332 u24 24),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z308 7),(R Z3975 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5212,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R (R Z6899 u52 52) u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),(R Z7519 u24 24),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z517,Z4331,Z517,Z517⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5476 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),Z7016,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,(R Z7714 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),Z4675,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1752 100),Z5762,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2486,(R Z7164 u74 74),Z2486,Z2486⟩,⟨Z3525,Z7824,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3767,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1049 u53 53),Z4932,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1966,(R Z6808 u28 28),Z1966,Z1966⟩,⟨(R u117 Z2749 117),Z7384,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4021 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5261,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2167,Z6923,Z2167,Z2167⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7587 u24 24),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z561,Z4384,Z561,Z561⟩,⟨(R u63 (R u32 Z1562 32) 63),Z5536,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R u126 Z2377 126),(R (R Z7042 u24 24) u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z7736 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4746 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1797 100),(R Z5805 u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2507,Z7199,Z2507,Z2507⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3831,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u24 24),Z4973,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u7 Z1995 7),(R Z6847 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2792 62),(R Z7438 u24 24),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4083,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1366 u28 28),Z5286,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2243,Z6945,Z2243,Z2243⟩,⟨Z3104,Z7613,Z3104,Z3104⟩⟩,⟨⟨Z644,Z4535,Z644,Z644⟩,⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),Z5561,(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩,⟨(R u63 Z2411 63),(R Z7073 u74 74),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3430,(R Z7754 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4805 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1859 100),Z6209,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2560,(R Z7247 u24 24),Z2560,Z2560⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z895 90),(R Z4860 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1902,(R Z6731 u74 74),Z1902,Z1902⟩,⟨Z2642,Z7287,Z2642,Z2642⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z5027 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z6887 u74 74),Z2058,Z2058⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),Z7480,(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨Z462,Z4228,Z462,Z462⟩,⟨(R u90 Z1424 90),Z5457,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2310,(R (R Z6990 u24 24) u52 52),Z2310,Z2310⟩,⟨(R u63 Z3231 63),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z682,Z4623,Z682,Z682⟩,⟨(R Z1734 u36 36),Z5732,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2463,(R (R (R Z7135 u28 28) u52 52) u74 74),Z2463,Z2463⟩,⟨Z3501,Z7787,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R Z4887 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1942,(R Z6762 u52 52),Z1942,Z1942⟩,⟨Z2661,Z7338,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z316 7),(R Z3991 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5217,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),Z6908,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4342,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),Z5483,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z7021,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3339,(R (R Z7721 u24 24) u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),Z4702,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨Z2490,(R Z7171 u74 74),Z2490,Z2490⟩,⟨Z3531,(R Z7838 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),Z4956,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,(R Z6830 u24 24),Z1973,Z1973⟩,⟨(R u117 Z2764 117),(R Z7400 u24 24),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4027 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5268 u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6928,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u57 Z3034 57),(R Z7591 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z609,Z4399,Z609,Z609⟩,⟨Z1590,Z5543,Z1590,Z1590⟩,⟨(R u126 Z2386 126),(R Z7049 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R Z7740 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z771,(R Z4773 u76 76),Z771,Z771⟩,⟨(R u100 Z1847 100),Z5821,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2521 57),(R Z7217 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u24 24),(R Z5003 u107 107),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u71 Z2010 71),Z6852,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2815 126),(R (R Z7442 u24 24) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4091,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,Z5293,Z1372,Z1372⟩,⟨Z2249,(R Z6972 u28 28),Z2249,Z2249⟩,⟨Z3115,Z7627,Z3115,Z3115⟩⟩,⟨⟨Z650,(R Z4555 u107 107),Z650,Z650⟩,⟨(R u1 Z1672 1),Z5570,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2420 63),(R Z7079 u74 74),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3445,(R Z7760 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),(R Z4815 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1863 100),(R Z6305 u24 24),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2584 u52 52),(R (R Z7255 u28 28) u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4820 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1868 100),(R (R Z6493 u24 24) u28 28),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2607 u122 122),Z7262,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z267,Z3862,Z267,Z267⟩,⟨Z1112,Z5010,Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z6869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2831 56),(R (R Z7451 u28 28) u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4197,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z5420,Z1377,Z1377⟩,⟨Z2261,Z6978,Z2261,Z2261⟩,⟨(R Z3120 u122 122),(R Z7658 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z657,Z4571,Z657,Z657⟩,⟨(R u65 Z1695 65),Z5710,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u107 107),(R Z7102 u74 74),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3454,(R Z7765 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R (R Z4868 u76 76) u107 107),Z909,Z909⟩,⟨(R u117 Z1914 117),(R Z6743 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2647,Z7294,Z2647,Z2647⟩⟩,⟨⟨Z297,Z3884,Z297,Z297⟩,⟨(R u71 Z1158 71),Z5036,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2074 100),(R Z6892 u74 74),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2939 57),Z7485,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,Z4246,Z499,Z499⟩,⟨(R Z1469 u61 61),Z5465,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2321 u61 61),Z7003,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7701 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4650,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1741 100),Z5745,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2475 u64 64),(R (R Z7143 u52 52) u74 74),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3512,(R Z7794 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z973 20),Z4923,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1952,(R Z6782 u24 24),Z1952,Z1952⟩,⟨Z2694,(R Z7350 u24 24),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),(R Z4006 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5228,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,Z6914,Z2154,Z2154⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7557,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z548,Z4351,Z548,Z548⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5494,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2358 62),Z7030,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3355,(R (R Z7728 u24 24) u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),(R Z4737 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1779,(R Z5790 u107 107),Z1779,Z1779⟩,⟨Z2499,Z7189,Z2499,Z2499⟩,⟨Z3575,(R Z7846 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),Z4961,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1981 7),(R (R Z6837 u24 24) u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7420,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4044 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨Z2200,Z6934,Z2200,Z2200⟩,⟨Z3071,(R Z7596 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z628,Z4416,Z628,Z628⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5551 u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2394 126),(R Z7061 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3417,(R (R Z7746 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨Z788,(R Z4778 u76 76),Z788,Z788⟩,⟨(R u100 Z1852 100),Z5841,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2541 121),(R Z7239 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z4850 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,(R Z6533 u28 28),Z1873,Z1873⟩,⟨(R Z2612 u122 122),Z7274,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z271,Z3868,Z271,Z271⟩,⟨Z1121,Z5015,Z1121,Z1121⟩,⟨Z2030,(R Z6879 u52 52),Z2030,Z2030⟩,⟨(R u117 Z2863 117),Z7458,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4215,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,Z5424,Z1387,Z1387⟩,⟨(R Z2268 u36 36),(R (R Z6982 u24 24) u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u62 Z3192 62),Z7674,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z666,(R Z4594 u107 107),Z666,Z666⟩,⟨(R u65 Z1703 65),(R Z5718 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7120 u24 24) u74 74),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3469,Z7771,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z921 20),(R (R Z4874 u76 76) u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1928,Z6751,Z1928,Z1928⟩,⟨Z2652,Z7303,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),Z3947,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z5045,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z6896 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),(R Z7513 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z512,Z4315,Z512,Z512⟩,⟨(R Z1473 u61 61),Z5471,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2334,(R Z7007 u52 52),Z2334,Z2334⟩,⟨Z3321,(R (R Z7710 u24 24) u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4655,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1749 100),(R Z5756 u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2482,(R (R Z7156 u52 52) u74 74),Z2482,Z2482⟩,⟨Z3521,(R Z7821 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z4929,Z1023,Z1023⟩,⟨Z1959,Z6789,Z1959,Z1959⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7357 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4014 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5258,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2161,Z6920,Z2161,Z2161⟩,⟨(R u57 Z3021 57),(R Z7584 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z555,Z4379,Z555,Z555⟩,⟨(R u32 Z1555 32),(R Z5533 u107 107),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u62 Z2365 62),Z7035,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3375,(R Z7733 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R Z4743 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R Z5797 u107 107),Z1791,Z1791⟩,⟨Z2503,Z7195,Z2503,Z2503⟩,⟨Z3591,(R Z7851 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3828,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1083,(R Z4970 u107 107),Z1083,Z1083⟩,⟨(R u7 Z1990 7),(R Z6844 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7435 u24 24),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4068,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1362 u28 28),(R Z5280 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2213,Z6941,Z2213,Z2213⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7603 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z635,Z4527,Z635,Z635⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R Z5557 u107 107),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,⟨(R u63 Z2404 63),(R Z7069 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3425,(R Z7751 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4802 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1856 100),Z6097,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u121 Z2548 121),(R Z7244 u24 24),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z4854 u76 76),Z859,Z859⟩,⟨(R Z1897 u53 53),Z6725,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2635 u52 52),Z7283,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,⟨(R Z1128 u94 94),(R Z5022 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u56 Z2050 56),(R Z6884 u74 74),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7465,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z453,Z4224,Z453,Z453⟩,⟨Z1391,Z5454,Z1391,Z1391⟩,⟨(R u100 Z2285 100),(R Z6987 u24 24),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3202 126),(R (R Z7692 u24 24) u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z676,(R Z4603 u107 107),Z676,Z676⟩,⟨Z1720,Z5726,Z1720,Z1720⟩,⟨Z2458,(R (R (R Z7126 u24 24) u52 52) u74 74),Z2458,Z2458⟩,⟨Z3475,Z7778,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z954,(R Z4881 u76 76),Z954,Z954⟩,⟨Z1937,Z6759,Z1937,Z1937⟩,⟨Z2658,Z7334,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z309 7),(R Z3982 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z6900 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R (R Z7520 u24 24) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,(R Z4334 u107 107),Z518,Z518⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5479 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z7017,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,(R Z7715 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4686,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1753 100),Z5763,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2487,(R (R Z7165 u52 52) u74 74),Z2487,Z2487⟩,⟨Z3527,(R Z7825 u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨Z1051,Z4935,Z1051,Z1051⟩,⟨Z1969,Z6814,Z1969,Z1969⟩,⟨(R u117 Z2755 117),(R Z7390 u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4022 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z5262,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u122 122),Z6925,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7588 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z564,(R Z4387 u107 107),Z564,Z564⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5537,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u126 Z2380 126),(R (R Z7043 u28 28) u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R Z7737 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z758,(R Z4749 u76 76),Z758,Z758⟩,⟨(R Z1817 u107 107),(R Z5809 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2509 57),(R Z7200 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3832,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1099 u24 24),Z4974,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u7 Z1996 7),Z6848,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7439 u24 24),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4084,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1368,Z5287,Z1368,Z1368⟩,⟨Z2245,(R Z6961 u28 28),Z2245,Z2245⟩,⟨Z3106,Z7623,Z3106,Z3106⟩⟩,⟨⟨Z646,Z4547,Z646,Z646⟩,⟨Z1659,Z5564,Z1659,Z1659⟩,⟨(R u63 Z2413 63),(R Z7075 u74 74),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3434,(R Z7756 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z811,(R Z4806 u76 76),Z811,Z811⟩,⟨(R u100 Z1860 100),Z6245,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2579,(R Z7248 u28 28),Z2579,Z2579⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R Z4861 u76 76),Z897,Z897⟩,⟨(R u117 Z1903 117),(R Z6733 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2643,(R Z7288 u52 52),Z2643,Z2643⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R u7 Z1145 7),Z5029,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2061 100),(R Z6888 u74 74),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R Z7481 u52 52),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),Z4231,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5458,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2316 u61 61),(R Z6993 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7696 u24 24) u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,Z4627,Z687,Z687⟩,⟨(R Z1735 u36 36),Z5733,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2465,(R Z7137 u74 74),Z2465,Z2465⟩,⟨Z3503,Z7788,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4889 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1945,Z6767,Z1945,Z1945⟩,⟨Z2662,Z7339,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z317 7),(R Z3993 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5220,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z6909,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z7530 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4343,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5486,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2348,Z7023,Z2348,Z2348⟩,⟨Z3341,(R Z7723 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),Z4703,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z5772,Z1757,Z1757⟩,⟨Z2493,Z7173,Z2493,Z2493⟩,⟨Z3533,Z7841,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1058 117),(R Z4957 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,(R Z6832 u24 24),Z1974,Z1974⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7412 u24 24),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z334,(R Z4030 u76 76),Z334,Z334⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5269,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6929,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z3046 121),(R Z7592 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,Z4403,Z620,Z620⟩,⟨Z1591,Z5544,Z1591,Z1591⟩,⟨(R u126 Z2388 126),(R Z7050 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R Z7741 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u32 Z774 32),(R Z4774 u76 76),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1848 100),Z5823,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2522 57),Z7223,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5004,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6853,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),(R Z7444 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4095,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨Z2252,Z6973,Z2252,Z2252⟩,⟨Z3116,(R Z7630 u52 52),Z3116,Z3116⟩⟩,⟨⟨Z651,Z4559,Z651,Z651⟩,⟨(R u1 Z1675 1),Z5572,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2423,(R (R Z7080 u52 52) u74 74),Z2423,Z2423⟩,⟨Z3446,(R (R Z7761 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z825 1),(R Z4816 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1864 100),Z6325,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2585,(R Z7256 u28 28),Z2585,Z2585⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40479 ok40479)
