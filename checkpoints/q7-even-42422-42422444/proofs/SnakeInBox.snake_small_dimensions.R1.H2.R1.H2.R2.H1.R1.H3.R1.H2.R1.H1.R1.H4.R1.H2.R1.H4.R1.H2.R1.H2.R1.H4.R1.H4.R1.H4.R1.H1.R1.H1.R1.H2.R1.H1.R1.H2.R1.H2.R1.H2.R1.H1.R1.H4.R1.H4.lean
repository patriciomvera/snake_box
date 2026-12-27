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
private def s37189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424613) (lf 57349) (lf 57349)) (node (lf 6778363941) (lf 1117015860944044056) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 7674566185375712411656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394310) (lf 8781587017975575740452) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 80999653353768227677749252) (lf 123154631229464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 8486322023603420708908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 7453205258689818394636) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 999917876343980120) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 918836587893719098) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 8486484158687564480566) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 792724803948953622) (lf 122610379350171) (lf 122610379350171)) (lf 3260681)) (node (node (lf 10537361549) (lf 1117019159478976523) (lf 10537361549) (lf 10537361549)) (node (lf 11953868503918561476612) (lf 9150566961834990714964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025212113) (lf 7969849208440028119066) (lf 123710025212113) (lf 123710025212113)) (lf 3522875))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 7822239228152575868956) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301387) (lf 936845488643768328) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040878251) (lf 972878685722574886) (lf 16040878251) (lf 16040878251))) (node (node (lf 647185) (lf 85770967367708) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 954857684774584364) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 972874285931233292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 999906881764573252) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 981896878281670732) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499771) (lf 8043735281518988918842) (lf 499771) (lf 499771)) (node (lf 6510321749) (lf 855785094336987158) (lf 6510321749) (lf 6510321749)) (lf 3227927)) (node (node (lf 6375596055) (lf 954857684640038936) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 8412724223781565628506) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 101166882226208) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260743))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 8043699236229295472668) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 7674737322161552801800) (lf 5436465227) (lf 5436465227)) (node (lf 1941709) (lf 127555161374762) (lf 1941709) (lf 1941709))) (node (node (lf 1695879) (lf 94563771711499) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 8486511174787770613804) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 8191246158425383026700) (lf 47834326425623) (lf 47834326425623)) (node (lf 136904835801273) (lf 999917876880851032) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1261056276323049480) (lf 1035944471588290644) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 105015911309487) (lf 9150593969139103825978) (lf 105015911309487) (lf 105015911309487)) (node (lf 8265136760400524181660) (lf 7969885235038023893014) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522845)) (node (node (lf 2214830105) (lf 918836583665713176) (lf 2214830105) (lf 2214830105)) (node (lf 15638077639) (lf 855771897982861344) (lf 15638077639) (lf 15638077639)) (node (lf 1859747) (lf 7674701306558673305632) (lf 1859747) (lf 1859747)) (lf 3375445))) (node (node (node (lf 1630343) (lf 94560952975371) (lf 1630343) (lf 1630343)) (node (lf 11068532865973856059404) (lf 8265123215508996046876) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040714443) (lf 5903651734897633214476) (lf 16040714443) (lf 16040714443)) (node (lf 202317522370640) (lf 891817191635730494) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10805715081) (lf 918834388602028086) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 6272586621870053474326) (lf 66526963769369) (lf 66526963769369)) (node (lf 210014640652350) (lf 8781560015069509140550) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8043618172539944263818) (lf 1035947770123173978) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033746499) (lf 8486484170782192386124) (lf 5033746499) (lf 5033746499)) (node (lf 123160269373598) (lf 792727003240677402) (lf 123160269373598) (lf 123160269373598)) (lf 3326251)) (node (node (lf 2885984291) (lf 981901273039798296) (lf 2885984291) (lf 2885984291)) (node (lf 972891882010476680) (lf 5903633718300100444168) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13208400242012121219110) (lf 891809494249029668) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 6715389547731715719196) (lf 11611185285) (lf 11611185285)) (node (lf 59928551710789) (lf 792723703497785352) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 101166882275366) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293082253) (lf 126450682494987) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 8043618180232095678508) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 8191102043237306908684) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 130857454403694) (lf 991349) (lf 991349))) (node (node (lf 1286277) (lf 102260353220619) (lf 1286277) (lf 1286277)) (node (lf 11584834534455804051498) (lf 9150593966940080570422) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610245001371) (lf 792727002972241942) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 14832378013) (lf 837755296490422296) (lf 14832378013) (lf 14832378013)) (node (lf 15369543875) (lf 8486529211176512684116) (lf 15369543875) (lf 15369543875)) (node (lf 123710025113761) (lf 792723705108398112) (lf 123710025113761) (lf 123710025113761)) (lf 3440961))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 8486322014807327686684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1071953477465128968) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723248810) (lf 7674701309857208188966) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 647199) (lf 1008892084880637963) (lf 647199) (lf 647199)) (node (lf 11879694508) (lf 8486457131592242069548) (lf 11879694508) (lf 11879694508)) (node (lf 12544308438262711230532) (lf 882806691430170636) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136356019617974) (lf 936857586492899398) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 86871553228934) (lf 1035940071326973963) (lf 86871553228934) (lf 86871553228934)) (node (lf 499741) (lf 9150539925943575281722) (lf 499741) (lf 499741)) (node (lf 6241820701) (lf 972878684648833046) (lf 6241820701) (lf 6241820701)) (lf 3424537)) (node (node (lf 12819112095) (lf 1026915279751708696) (lf 12819112095) (lf 12819112095)) (node (lf 12027664488512300269574) (lf 9150612001129799385178) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913040483) (lf 936845490254381088) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 9150503880653881835548) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 8191327221019652587528) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 7453376411968333201450) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581133446) (lf 1008900883591462956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1515699) (lf 9150620983040286703660) (lf 1515699) (lf 1515699)) (node (lf 103367511405016791359471638) (lf 7969903243938975268876) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531562716496056) (lf 1071978769453793374) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85232590831888008332066826) (lf 1117009265149542484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192414) (lf 8043735291414593568844) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510338135) (lf 1044949472826228758) (lf 6510338135) (lf 6510338135)) (lf 3277089)) (node (node (lf 6509830169) (lf 1008908577555300376) (lf 6509830169) (lf 6509830169)) (node (lf 15637995657) (lf 101166210785318) (lf 15637995657) (lf 15637995657)) (node (lf 13134604257418382426148) (lf 1044949473497317408) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490133))) (node (node (node (lf 79174032212100) (lf 102258473893899) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 8412724189696705167388) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 7010456379322219577356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 999903582692819006) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 100061329932299) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 954863182332723254) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272277) (lf 6051252714582900473878) (lf 15101272277) (lf 15101272277)) (node (lf 17249009888) (lf 1044957172628963398) (lf 17249009888) (lf 17249009888))) (node (node (lf 18143888236557) (lf 1026943869403299936) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 9150593979034708475980) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 7674611231267590848538) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 3422904355) (lf 1117009263874179096) (lf 3422904355) (lf 3422904355)) (node (lf 1044953874766004360) (lf 7010438362724686807048) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 135805726957799) (lf 999895885306118180) (lf 135805726957799) (lf 135805726957799)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 774704903586414620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 828753600028393480) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 999895885440335910) (lf 16712016103) (lf 16712016103))) (node (node (lf 112710479093893) (lf 774704900767711243) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 9150422824656682041388) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 7305676342096147333132) (lf 6107619411) (lf 6107619411)) (node (lf 991351) (lf 936853188446388286) (lf 991351) (lf 991351))) (node (node (lf 116558702723204) (lf 1035930175722176523) (lf 116558702723204) (lf 116558702723204)) (node (lf 11584834533905444192282) (lf 7822338323837052616762) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 999920078253801626) (lf 855780696290476054) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162383)) (node (node (lf 2214846491) (lf 981870486713761816) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 1035947767908483158) (lf 14295867589) (lf 14295867589)) (node (lf 123709890896033) (lf 792724804620042272) (lf 123709890896033) (lf 123709890896033)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 2617548809) (lf 837755298369716252) (lf 2617548809) (lf 2617548809)) (node (lf 130306155323533) (lf 972878683709308936) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 7969930279830390702118) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 819749699241558060) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1026915279752052780) (lf 1466419) (lf 1466419)) (node (lf 14832836821) (lf 999900281742016524) (lf 14832836821) (lf 14832836821)) (node (lf 1693419988264583256) (lf 936859785516154954) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143619768329) (lf 116557292945492) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341807) (lf 1035930175722405946) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 7231979443291280621590) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 14966579355) (lf 918834384642424856) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 9150621011627589025888) (lf 15503777987) (lf 15503777987)) (node (lf 15504023779) (lf 855785095008075808) (lf 15504023779) (lf 15504023779)) (lf 3391821))) (node (node (node (lf 1105927) (lf 9059893259) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 6272568601973985820684) (lf 7449731143) (lf 7449731143)) (node (lf 909391) (lf 108864000622662) (lf 909391) (lf 909391))) (node (node (lf 5435957261) (lf 1026915282369413164) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 8043618185729653817398) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1044949472155140108) (lf 66526426882133) (lf 66526426882133)) (node (lf 761917) (lf 8191246185913173721150) (lf 761917) (lf 761917))) (node (node (lf 102814874558611) (lf 126452897726550) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228358177) (lf 9150539935839179931724) (lf 4228358177) (lf 4228358177)) (node (lf 6376087631) (lf 1044957169407737878) (lf 6376087631) (lf 6376087631)) (lf 3260711)) (node (node (lf 123705863938193) (lf 954875276826345496) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638143173) (lf 15570698357) (lf 15638143173) (lf 15638143173)) (node (lf 128108474179749) (lf 8781623044573571514400) (lf 128108474179749) (lf 128108474179749)) (lf 3490135))) (node (node (node (lf 352267) (lf 116557292929048) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 9150611967044938924060) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223437) (lf 7969687071156861091852) (lf 6510223437) (lf 6510223437)) (node (lf 974899) (lf 936857585956028486) (lf 974899) (lf 974899))) (node (node (lf 1237139) (lf 1008906378532012043) (lf 1237139) (lf 1237139)) (node (lf 100617327796375) (lf 8486457137089800208438) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007636) (lf 7010483406417541988374) (lf 136354476007636) (lf 136354476007636)) (node (lf 3449251) (lf 1044957173300052048) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875817996) (lf 1035951066443415563) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235342531) (lf 981901273039814740) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 936845489851727898) (lf 53332690018337) (lf 53332690018337)) (lf 3408183)) (node (node (lf 15235063971) (lf 126450683002904) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 792718205939564552) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608413863) (lf 972878685588357156) (lf 128108608413863) (lf 128108608413863)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 8486276978811053899804) (lf 6912598055) (lf 6912598055)) (node (lf 100344827939109294114947140) (lf 101166882029576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960203) (lf 882806693175001126) (lf 16040960203) (lf 16040960203))) (node (node (lf 7526974222789667537028) (lf 837755301926486044) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 8265060173910305767468) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1044928581433901068) (lf 14698569923) (lf 14698569923)) (node (lf 974951) (lf 1071961177267748926) (lf 974951) (lf 974951))) (node (node (lf 47830836387863) (lf 1116994971498381370) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466155454618) (lf 8412634134196832010298) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321755) (lf 972874286602321942) (lf 6510321755) (lf 6510321755)) (lf 3293455)) (node (node (lf 2080595991) (lf 1116978477548142616) (lf 2080595991) (lf 2080595991)) (node (lf 14295801989) (lf 1117015860944044118) (lf 14295801989) (lf 14295801989)) (node (lf 141302345375905) (lf 1044926383752790048) (lf 141302345375905) (lf 141302345375905)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 8486340029205837201436) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 7674701293364533772296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 1044957170481479718) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433739) (lf 918828887084204043) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 8412697176895033917484) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 7969849200743446724620) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775325369) (lf 972891881070067792) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261025489527685128) (lf 1008922874092453972) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 516127) (lf 8486484160886587736122) (lf 516127) (lf 516127)) (node (lf 15101304989) (lf 8191210135125922136086) (lf 15101304989) (lf 15101304989)) (lf 3391773)) (node (node (lf 8191210140627843104918) (lf 1008906378532012056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564253893) (lf 1071933684980760588) (lf 14564253893) (lf 14564253893)) (node (lf 1892579) (lf 972878685319921696) (lf 1892579) (lf 1892579)) (lf 3211601))) (node (node (node (lf 581639) (lf 136348502523915) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 1008892084881113116) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966989007) (lf 7231799293808627335180) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 122058140155998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 9150422830154240180278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882073) (lf 8781650055176219508748) (lf 66526426882073) (lf 66526426882073)) (node (lf 1941725) (lf 1044949475510583358) (lf 1941725) (lf 1941725))) (node (node (lf 120409073901723) (lf 1008926169741606923) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475328032) (lf 1035940071327055948) (lf 21475328032) (lf 21475328032)) (node (lf 123710025195727) (lf 7010483408616565243930) (lf 123710025195727) (lf 123710025195727)) (lf 3457321)) (node (node (lf 1008894837821505680) (lf 1026932871938015256) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564335753) (lf 792710509358055432) (lf 14564335753) (lf 14564335753)) (node (lf 1062975421309026468) (lf 7674593222366639472676) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359067))) (node (node (node (lf 1400971) (lf 119852807421963) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 7822239236948668891180) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 6272613637970259607564) (lf 14027448525) (lf 14027448525)) (node (lf 13651122103079349665842) (lf 1071965574777389126) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10403111059) (lf 1116992772206690358) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1035927976699150390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625000986) (lf 1044923084546768918) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3383707)) (node (node (lf 10478164998020239958028) (lf 1117018060974129252) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 1117009263874195540) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 909828290133966874) (lf 53332287299617) (lf 53332287299617)) (lf 3359035)) (node (node (lf 12013887651) (lf 1035947767908483096) (lf 12013887651) (lf 12013887651)) (node (lf 14698520779) (lf 6125039683181291503624) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941383) (lf 8191210142822503530532) (lf 135805726941383) (lf 135805726941383)) (lf 3539297))))) (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 1035953265466703896) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 7969714090555602108424) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 8191327236412815376420) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000833945388945089052676) (lf 125353386082328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 9150404810258172526636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 8191075021639542636556) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 127557845778520) (lf 1859763) (lf 1859763))) (node (node (lf 1286291) (lf 954865381221548043) (lf 1286291) (lf 1286291)) (node (lf 16644513974) (lf 9150566945342316298294) (lf 16644513974) (lf 16644513974)) (node (lf 121510733373595) (lf 828753600967917590) (lf 121510733373595) (lf 121510733373595)) (lf 3326217)) (node (node (lf 14832345243) (lf 1117019160754192486) (lf 14832345243) (lf 14832345243)) (node (lf 11953940561512599404548) (lf 8412724220483030745172) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345490649) (lf 1044943975536443418) (lf 141302345490649) (lf 141302345490649)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 8043600157037493141532) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323595) (lf 972874285662797832) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040681643) (lf 999900283486847014) (lf 16040681643) (lf 16040681643))) (node (node (lf 90119) (lf 85767678558219) (lf 90119) (lf 90119)) (node (lf 16040452263) (lf 8043735273822407524396) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262711230546) (lf 999895883695505420) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16712130791) (lf 127556503666756) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 1008918473160097803) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124077) (lf 8265096210403906191418) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 891813891356016662) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 6375858207) (lf 94563771711512) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 8486511200076538052698) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 855780696961564704) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 8265060165114212745244) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 7969930263337716285448) (lf 5436465223) (lf 5436465223)) (node (lf 1941677) (lf 855785095679164458) (lf 1941677) (lf 1941677))) (node (node (lf 1433759) (lf 981879282806915079) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 9150593961442522431532) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1044943974596919308) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315186392) (lf 127557845844056) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 8486529196882861523002) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 7674755344256643710998) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 53328528777241) (lf 954865381221548056) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382921) (lf 972865488294707232) (lf 14027382921) (lf 14027382921)) (node (lf 1876069) (lf 7969849211738563002400) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 1122313) (lf 100064618266648) (lf 1122313) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 8412697168098940895260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972615) (lf 6125012663782550487052) (lf 14966972615) (lf 14966972615)) (node (lf 24696963152) (lf 909831590145245246) (lf 24696963152) (lf 24696963152))) (node (node (lf 11879456905) (lf 954863185621057590) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 8412634131997808754742) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565912) (lf 7010456384819777716246) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 210014640521278) (lf 8191291226307494019142) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8043618171440365453450) (lf 1035947767908483083) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6644359235) (lf 9150566957436944203852) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926708908190) (lf 828755800259641370) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375405)) (node (node (lf 2886000675) (lf 1008922871206674456) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476048404616) (lf 6124994647185017716744) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13208400238163494748198) (lf 909823892758544420) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 6862963500321660567580) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 7674584199774221926408) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 891809494383247398) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 136348502523928) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 8264979109117012951084) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1044926382410612748) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 882809992917844030) (lf 958565) (lf 958565))) (node (node (lf 14295474309) (lf 981886979388424203) (lf 14295474309) (lf 14295474309)) (node (lf 11584834534455804051482) (lf 8486529194683838267446) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 120410684874907) (lf 828755799991205910) (lf 120410684874907) (lf 120410684874907)) (lf 3260685)) (node (node (lf 14832345229) (lf 918820090991050776) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289283) (lf 9150611997831264501844) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345490593) (lf 7674584212968361459744) (lf 141302345490593) (lf 141302345490593)) (lf 3473729))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 9150404801462079504412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 855785093397463048) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857723052202) (lf 8191210143922015158310) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 81605370723245044590002182) (lf 1026906486276390940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 9150539918246993887276) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564368595) (lf 909828289194442764) (lf 14564368595) (lf 14564368595)) (node (lf 2039929) (lf 972886383511928902) (lf 2039929) (lf 2039929))) (node (node (lf 100065692762246) (lf 1117004866834595916) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094009373) (lf 981886979388653626) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 999900282413105174) (lf 6241755165) (lf 6241755165)) (lf 3490073)) (node (node (lf 14966595743) (lf 1035922479140667416) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 9150621008329054142554) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778806339) (lf 972874287273410592) (lf 6778806339) (lf 6778806339)) (lf 3244363))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 954848888681562140) (lf 12550791339) (lf 12550791339)) (node (lf 6375989323) (lf 1044953869933281288) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 7674755355251759988778) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1008900880973791243) (lf 1187857) (lf 1187857)) (node (lf 1466533) (lf 7527109351664846848054) (lf 1466533) (lf 1466533)) (node (lf 103367511432038389123694614) (lf 8191264172823892541452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058409375531192) (lf 130857454469230) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85232590957989897477251082) (lf 119852807929867) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844126878) (lf 8265096220299510841420) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510338127) (lf 8191327228716233981974) (lf 6510338127) (lf 6510338127)) (lf 3326241)) (node (node (lf 6509830161) (lf 1026922976333217816) (lf 6509830161) (lf 6509830161)) (node (lf 14564335813) (lf 12349472885) (lf 14564335813) (lf 14564335813)) (node (lf 13134604253569890156580) (lf 8781587015776552484896) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539285))) (node (node (node (lf 1138699) (lf 102263909990424) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 8486511165991677591580) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 7305604284502109274124) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 127556100948030) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 981884783385329718) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669479) (lf 8043735279319965663286) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 6125039690877872898070) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 8191327260602071187536) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477261) (lf 1026943867054456843) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051153) (lf 1044928582373425178) (lf 53332690051153) (lf 53332690051153)) (lf 3506477)) (node (node (lf 11208532131) (lf 119852807929880) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 7674521149379438624776) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 127555161325604) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8043555121041219354652) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 7674593206973476683784) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712016101) (lf 127555161341990) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552835717) (lf 819740903148535836) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 7822338316140471222316) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 7453250294686092181516) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 972881985465417790) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1116994970222804999) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 918836584336949306) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 882802294054748182) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211535)) (node (node (lf 2214846487) (lf 1008892084880637976) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 1117012562409111638) (lf 15369609413) (lf 15369609413)) (node (lf 141302345441489) (lf 828753601639006240) (lf 141302345441489) (lf 141302345441489)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 19864535076) (lf 8043618171436002656284) (lf 19864535076) (lf 19864535076)) (node (lf 8707854109071898132676) (lf 999900281473581064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893029) (lf 8191291208715307974694) (lf 893029) (lf 893029))) (node (node (lf 1433745) (lf 819749693805658123) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 1035922479141011500) (lf 3959873587) (lf 3959873587)) (node (lf 14564368581) (lf 7305766414088694906892) (lf 14564368581) (lf 14564368581)) (node (lf 206716307144792) (lf 999910180299456586) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 48930482233367) (lf 116554004594699) (lf 48930482233367) (lf 48930482233367)) (node (lf 516155) (lf 1116994970223034426) (lf 516155) (lf 516155)) (node (lf 14832853149) (lf 7305766419586253045782) (lf 14832853149) (lf 14832853149)) (lf 3244315)) (node (node (lf 12819095703) (lf 954863182198259736) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 9150621013826612281444) (lf 15503843527) (lf 15503843527)) (node (lf 1876195) (lf 882806692772347936) (lf 1876195) (lf 1876195)) (lf 3457357))) (node (node (node (lf 73735) (lf 100064618266635) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 8486457122796149047324) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 792716007184711692) (lf 7449862223) (lf 7449862223)) (node (lf 909359) (lf 111063023878218) (lf 909359) (lf 909359))) (node (node (lf 2214731785) (lf 1035922479140667403) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 8264979114614571089974) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106603545) (lf 8781587004781436207116) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711431637323710524) (lf 1044943977952362558) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 120407060603027) (lf 126450683002891) (lf 120407060603027) (lf 120407060603027)) (node (lf 21475344444) (lf 981896874993303628) (lf 21475344444) (lf 21475344444)) (node (lf 6376054863) (lf 6125039693076896153626) (lf 6376054863) (lf 6376054863)) (lf 3309863)) (node (node (lf 88521290514576) (lf 112155958018072) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564237449) (lf 104465953628222) (lf 14564237449) (lf 14564237449)) (node (lf 1062977070778040516) (lf 1044957170078826528) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178841))) (node (node (node (lf 614411) (lf 116553869885451) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 9150620974244193681436) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448785) (lf 8191048000041778364428) (lf 5436448785) (lf 5436448785)) (node (lf 811091) (lf 972886382975057990) (lf 811091) (lf 811091))) (node (node (lf 1269907) (lf 1035927976698888199) (lf 1269907) (lf 1269907)) (node (lf 135801968320663) (lf 9150539923744552026166) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 7305631311597431685142) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 1071984268622544976) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020239958042) (lf 1117015861950873696) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14161633475) (lf 1008922871206690900) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 999895884635029530) (lf 53332689952801) (lf 53332689952801)) (lf 3424567)) (node (node (lf 11476983971) (lf 136347495612440) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 828747002958528520) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526599) (lf 127555698196516) (lf 131407143526599) (lf 131407143526599)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 6912663591) (lf 9150359765465805717532) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939109294114947084) (lf 855780695350951944) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960171) (lf 891813892429758502) (lf 16040960171) (lf 16040960171))) (node (node (lf 7527046280383705464964) (lf 918820090991050763) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 8412634126500250615852) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 8781415867995595816972) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 891820490707484740) (lf 974935) (lf 974935))) (node (node (lf 47832447000599) (lf 954875276826345483) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155389082) (lf 8486421110491804434490) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241869909) (lf 999895884366594070) (lf 6241869909) (lf 6241869909)) (lf 3326223)) (node (node (lf 4228112411) (lf 819749693805658136) (lf 4228112411) (lf 4228112411)) (node (lf 15369543813) (lf 1035953265466703958) (lf 15369543813) (lf 15369543813)) (node (lf 9445746397716005191888) (lf 7010528447911373914144) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 9150422815860589019164) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854107422429315212) (lf 7969849198544423469064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 101166882308138) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 954857688062918700) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 8486484153190006341676) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 8191210129628363997196) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185305) (lf 999913478834339920) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1261056276323049494) (lf 1026937272333533268) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 34638576148527) (lf 9150566947541339553850) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 1044939577221431318) (lf 14832804045) (lf 14832804045)) (lf 3440925)) (node (node (lf 1318945) (lf 1026920777309929496) (lf 1318945) (lf 1318945)) (node (lf 15637995717) (lf 765696606900404250) (lf 15637995717) (lf 15637995717)) (node (lf 15504007363) (lf 999900283084193824) (lf 15504007363) (lf 15504007363)) (lf 3244369))) (node (node (node (lf 1122439) (lf 85770966892568) (lf 1122439) (lf 1122439)) (node (lf 11068316684945203691532) (lf 1026906483659030556) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040730831) (lf 7453160222693544607756) (lf 16040730831) (lf 16040730831)) (node (lf 7449976913) (lf 15570763952) (lf 7449976913) (lf 7449976913))) (node (node (lf 10805715085) (lf 837769595309211702) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 7822338321638029361206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 1071984264059142156) (lf 66526963769429) (lf 66526963769429)) (node (lf 17181802716) (lf 8191327250706466537534) (lf 17181802716) (lf 17181802716))) (node (node (lf 120409073868947) (lf 1008926172627337306) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1117004865827684428) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 7453205266386399789082) (lf 123710025195679) (lf 123710025195679)) (lf 3522857)) (node (node (lf 123156108132496) (lf 1035940071326973976) (lf 123156108132496) (lf 123156108132496)) (node (lf 15638077577) (lf 828739306377019400) (lf 15638077577) (lf 15638077577)) (node (lf 1062977070777794724) (lf 101166882258980) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391835))) (node (node (node (lf 1663115) (lf 123151744958471) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 8043600165833586163756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 792721504742932492) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 972891880533196880) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1116992771199516683) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1116992771199778870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955624935450) (lf 792723704437309462) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3178761)) (node (node (lf 10805813403) (lf 1117018059967332363) (lf 10805813403) (lf 10805813403)) (node (lf 55531042021443) (lf 8265123246295321624660) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517712) (lf 936849887898239002) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803)) (node (node (lf 15235113123) (lf 1117012562409111576) (lf 15235113123) (lf 15235113123)) (node (lf 13893198019) (lf 792721504474497032) (lf 13893198019) (lf 13893198019)) (node (lf 135805726941351) (lf 1044939578160955428) (lf 135805726941351) (lf 135805726941351)) (lf 3195235))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 1117018059967332376) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 8191075019440519381000) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 1044957170347261988) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017446539126980612) (lf 125351036649483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7527109346167288709164) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 8781370831999322030092) (lf 15101206673) (lf 15101206673)) (node (lf 1728691) (lf 1071975470382039128) (lf 1728691) (lf 1728691))) (node (node (lf 14295474323) (lf 954865384912748602) (lf 14295474323) (lf 14295474323)) (node (lf 1531963) (lf 8412724203990356328502) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 7674593214670058078230) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 121506572230797) (lf 774704900767711256) (lf 121506572230797) (lf 121506572230797)) (node (lf 13758931139) (lf 8486511196778003169364) (lf 13758931139) (lf 13758931139)) (node (lf 123710025179297) (lf 8191264180520473935898) (lf 123710025179297) (lf 123710025179297)) (lf 3375425))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 8264961085922410414108) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 999895883427069960) (lf 114912724082829) (lf 114912724082829)) (node (lf 15235375275) (lf 127555698212902) (lf 15235375275) (lf 15235375275))) (node (node (lf 253963) (lf 981870486713761803) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 8265096202707324796972) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623812) (lf 127555161128972) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130743) (lf 1071964475802632260) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279848181766) (lf 1008918476045942860) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124061) (lf 8412670162993851039802) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 909828289865531414) (lf 6510321693) (lf 6510321693)) (lf 3326231)) (node (node (lf 10805829787) (lf 981879282806915096) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 9445746396616225063072) (lf 882802294725836832) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342663))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 8412634117704157593628) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 1044949471886704648) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 972878685991010346) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 981879282806915083) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 8486529189186280128556) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 8781541968785162420236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315186360) (lf 1071975470918910040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50031738724379) (lf 1117009264881107028) (lf 50031738724379) (lf 50031738724379)) (node (lf 860289795624386718) (lf 9150611983537613340730) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034775) (lf 7969930271034297679894) (lf 53332690034775) (lf 53332690034775)) (lf 3211553)) (node (node (lf 6509830173) (lf 102260353220632) (lf 6509830173) (lf 6509830173)) (node (lf 15638143175) (lf 999887086058979360) (lf 15638143175) (lf 15638143175)) (node (lf 59930162274341) (lf 8191210140623480274976) (lf 59930162274341) (lf 59930162274341)) (lf 3424597))) (node (node (node (lf 1677860873) (lf 100059182202891) (lf 1677860873) (lf 1677860873)) (node (lf 11068532865973856010252) (lf 8486484144393913319452) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040714439) (lf 6272586616372495335436) (lf 16040714439) (lf 16040714439)) (node (lf 24696946768) (lf 936853187909517374) (lf 24696946768) (lf 24696946768))) (node (node (lf 14026940553) (lf 954863182198259723) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 8486421108292781178934) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900403601495457816) (lf 7453178242589612261398) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 210014103650366) (lf 1044949476047454278) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 8043618172539877081226) (lf 1117012562409111563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 8412724216084984234060) (lf 13356277955) (lf 13356277955)) (node (lf 123160269275294) (lf 7010528444612839030810) (lf 123160269275294) (lf 123160269275294)) (lf 3391789)) (node (node (lf 3422871587) (lf 1026937269984591896) (lf 3422871587) (lf 3422871587)) (node (lf 1044953874094915720) (lf 792716006916276232) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407277777123) (lf 936845490522816548) (lf 131407277777123) (lf 131407277777123)) (lf 3211615)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 7527046286976412385308) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132727140421) (lf 7969732104954111623176) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835916005) (lf 936845490657034278) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 136347495104523) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 8412553061706957799468) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 828755799320117260) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 891817192172601406) (lf 958549) (lf 958549))) (node (node (lf 1745053) (lf 1008908580441292858) (lf 1745053) (lf 1745053)) (node (lf 11584834534455803985946) (lf 9150611981338590085174) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 999920078253867210) (lf 7453250300183650320406) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293453)) (node (node (lf 990879889489084556) (lf 954848888546885656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 9150621005030519259220) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961617) (lf 7969732118148251156512) (lf 123709890961617) (lf 123709890961617)) (lf 3506497))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 7527109337371195686940) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 891813890416492552) (lf 114912724033677) (lf 114912724033677)) (node (lf 129757540335786) (lf 1044939578295173158) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1187979) (lf 1035913683047514123) (lf 1187979) (lf 1187979)) (node (lf 11879694480) (lf 981879282807259180) (lf 11879694480) (lf 11879694480)) (node (lf 14832804051) (lf 936849886958714892) (lf 14832804051) (lf 14832804051)) (node (lf 1693419988264583256) (lf 999907981276201030) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100066162565254) (lf 1117004865827602443) (lf 100066162565254) (lf 100066162565254)) (node (lf 1564735) (lf 1008908577555529786) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 127555698081814) (lf 15101305051) (lf 15101305051)) (lf 3522841)) (node (node (lf 10671579287) (lf 1116987273641295896) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854511622) (lf 8486529217773582450784) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6778806307) (lf 999895885037682720) (lf 6778806307) (lf 6778806307)) (lf 3342667))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 8043735265026314502172) (lf 12550758563) (lf 12550758563)) (node (lf 7449731147) (lf 8781623031379431981064) (lf 7449731147) (lf 7449731147)) (node (lf 909415) (lf 7969903260431649685546) (lf 909415) (lf 909415))) (node (node (lf 1140957193) (lf 1008900883859898412) (lf 1140957193) (lf 1140957193)) (node (lf 1515685) (lf 7822257256844736544822) (lf 1515685) (lf 1515685)) (node (lf 1777753) (lf 1044946173620207628) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 8191237178713918963774) (lf 893021) (lf 893021))) (node (node (lf 102815008792731) (lf 123154362794070) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015575691422) (lf 8412670172889455689804) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338079) (lf 1044953870872805398) (lf 6510338079) (lf 6510338079)) (lf 3162407)) (node (node (lf 87046200935750735069642768) (lf 1035930175722176536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638077637) (lf 104465416757310) (lf 15638077637) (lf 15638077637)) (node (lf 107598678076771388835266596) (lf 8191327234213792120864) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359063))) (node (node (node (lf 106507) (lf 112159246352408) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 9150593952646429409308) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 7453178237092054122508) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 891820490170613828) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 981884780365135883) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 8265096208204882935862) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 792721505414021142) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 1044953874765119568) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 1026943869671735392) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624729795) (lf 9150611993433217990732) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051105) (lf 101166882177050) (lf 53332690051105) (lf 53332690051105)) (lf 3522861)) (node (node (lf 11476967587) (lf 123151745466392) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8191029983444245594120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777063) (lf 855785095276511268) (lf 131407277777063) (lf 131407277777063)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 3691307043) (lf 8264916049926136627228) (lf 3691307043) (lf 3691307043)) (node (lf 59928820162573) (lf 8191102041038283653128) (lf 59928820162573) (lf 59928820162573)) (node (lf 136355080093924) (lf 1071953479478394918) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552966797) (lf 819740897712504843) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 918828887755554860) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 7969759128750899150860) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 999903583229689918) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238247673875) (lf 1116994971229945914) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911211163) (lf 8043699252721969889338) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 891809493309505558) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244303)) (node (node (lf 4228128799) (lf 1026906483658555416) (lf 4228128799) (lf 4228128799)) (node (lf 13758931077) (lf 1026943867054456918) (lf 13758931077) (lf 13758931077)) (node (lf 123709622460577) (lf 7674593220167616217120) (lf 123709622460577) (lf 123709622460577)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 19864535048) (lf 8264979100320919928860) (lf 19864535048) (lf 19864535048)) (node (lf 8117504253868195217548) (lf 127555697967112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893005) (lf 1044949473899970598) (lf 893005) (lf 893005))) (node (node (lf 1695889) (lf 837764092583575559) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 1116987273641639980) (lf 1499315) (lf 1499315)) (node (lf 14832804037) (lf 7453340366678639755276) (lf 14832804037) (lf 14832804037)) (node (lf 141303956299961) (lf 127556906319946) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 48929945346057) (lf 981901273039798283) (lf 48929945346057) (lf 48929945346057)) (node (lf 516151) (lf 8265123232001670463546) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 7674701301061115166742) (lf 15101305045) (lf 15101305045)) (lf 3277083)) (node (node (lf 14966579351) (lf 100061329932312) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 96766419443724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369789635) (lf 891813892027105312) (lf 15369789635) (lf 15369789635)) (lf 3490125))) (node (node (node (lf 188423) (lf 123154362793995) (lf 188423) (lf 188423)) (node (lf 59926403964965) (lf 9150539909450900865052) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448523) (lf 828744804203675660) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 114361558761552) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 1116987274648551468) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 8412553067204515938358) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 8781623033578455236620) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105581) (lf 7969930293024530235454) (lf 2105581) (lf 2105581))) (node (node (lf 120409073885339) (lf 136348502523990) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926021685280) (lf 1008918473160179788) (lf 175926021685280) (lf 175926021685280)) (node (lf 6376054815) (lf 6272613645666841002010) (lf 6376054815) (lf 6376054815)) (lf 3408169)) (node (node (lf 1008894837821505680) (lf 981896874993221656) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15637979273) (lf 118759604789336) (lf 15637979273) (lf 15637979273)) (node (lf 1062977070778040484) (lf 792724804888477732) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277145))) (node (node (node (lf 1155211) (lf 9060401176) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 6863008545114027376684) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223377) (lf 1044919785340747788) (lf 6510223377) (lf 6510223377)) (node (lf 811059) (lf 999907980739330118) (lf 811059) (lf 811059))) (node (node (lf 1466515) (lf 1035927978913873974) (lf 1466515) (lf 1466515)) (node (lf 7010591510958326464662) (lf 1008906378532274230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 7674566193072293806102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 1044957173836922968) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 1117015860944044043) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 1026937269984608340) (lf 15235375299) (lf 15235375299)) (node (lf 53332555800657) (lf 855785094605422618) (lf 53332555800657) (lf 53332555800657)) (lf 3473719)) (node (node (lf 12013854883) (lf 1008926169741606936) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 7453178234893030866952) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526567) (lf 1071957877390688292) (lf 131407143526567) (lf 131407143526567)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 6863008536317934354460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 891809492369981448) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906660523) (lf 909828290939273254) (lf 15906660523) (lf 15906660523))) (node (node (lf 7527046286980775231620) (lf 954848888546885643) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 8486421102795223040044) (lf 12819226795) (lf 12819226795)) (node (lf 981901281160872082) (lf 855780695619387404) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974903) (lf 909834889216999492) (lf 974903) (lf 974903))) (node (node (lf 47832446984211) (lf 112155958018059) (lf 47832446984211) (lf 47832446984211)) (node (lf 102816283967642) (lf 9150503897146556252218) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241869901) (lf 127555161210902) (lf 6241869901) (lf 6241869901)) (lf 3162391)) (node (node (lf 6375596059) (lf 837764092583575576) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 1117018059967332438) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 7453250305681208459296) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 7822338307344378200092) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854109071898083468) (lf 8191210127429340741640) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 855780697632653354) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 954857684640038923) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 9150566939844758159404) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 8781505939988143390732) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185273) (lf 127557308973136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1261056275853262856) (lf 1026937269984591883) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4228341815) (lf 8412724206189379584058) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 7453367393773962166294) (lf 14832803997) (lf 14832803997)) (lf 3473693)) (node (node (lf 2214846489) (lf 1035927976698888216) (lf 2214846489) (lf 2214846489)) (node (lf 13356277897) (lf 909811794976522266) (lf 13356277897) (lf 13356277897)) (node (lf 15504007331) (lf 127555698163744) (lf 15504007331) (lf 15504007331)) (lf 3260753))) (node (node (node (lf 1237127) (lf 85763786211339) (lf 1237127) (lf 1237127)) (node (lf 11068532865973856059428) (lf 1035913683047989276) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13893198023) (lf 7674521151578461880332) (lf 13893198023) (lf 13893198023)) (node (lf 202317522370640) (lf 130854233178222) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 11879456909) (lf 837769590141796363) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 918834385313693750) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287332377) (lf 5903651740395191353366) (lf 53332287332377) (lf 53332287332377)) (node (lf 7449862207) (lf 1044953873557159998) (lf 7449862207) (lf 7449862207))) (node (node (lf 6862900449933387776138) (lf 1026940568519524363) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 8265123241897275113548) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373646) (lf 6272640667264605274138) (lf 123160269373646) (lf 123160269373646)) (lf 3195179)) (node (node (lf 123156108116112) (lf 1117004865827602456) (lf 123156108116112) (lf 123156108116112)) (node (lf 15638143113) (lf 7453115184498247565320) (lf 15638143113) (lf 15638143113)) (node (lf 1892455) (lf 855780697230000164) (lf 1892455) (lf 1892455)) (lf 3440987))) (node (node (node (lf 1155085) (lf 123154362794008) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 8264961094718503436332) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206735) (lf 828750301761896460) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 999913478297469008) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1116992772475125814) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8265123229802647207990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765561280206010400794) (lf 7674584207470803320854) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211529)) (node (node (lf 88521223397517) (lf 1117018061242564708) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 8412697198885266473044) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517664) (lf 972878684917268506) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473723)) (node (node (lf 8338730055520019054755) (lf 1026943867054456856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698537163) (lf 828750301493461000) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 7969930278730879074340) (lf 131407143297191) (lf 131407143297191)) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 1117019159478976536) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 1044923083607244808) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076843046387410583718) (lf 828755801064947750) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017453136398098442) (lf 126452897726488) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 7822257251347178405932) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 828753600296828940) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 135255098540210) (lf 127558248431710) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1745043) (lf 102263641784378) (lf 1745043) (lf 1745043)) (node (lf 34638576050203) (lf 8486511180285328752694) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 7969741119849947774998) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 10805813389) (lf 819740897712504856) (lf 10805813389) (lf 10805813389)) (node (lf 14295802051) (lf 9150593983432754987092) (lf 14295802051) (lf 14295802051)) (node (lf 141302345490641) (lf 1044949473094664218) (lf 141302345490641) (lf 141302345490641)) (lf 3408193))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 8412535038512355262492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 127555161096200) (lf 130305886871749) (lf 130305886871749)) (node (lf 130857723248842) (lf 1071957877524906022) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 385035) (lf 981870490002604060) (lf 385035) (lf 385035)) (node (lf 97318457409680) (lf 8412670155297269645356) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262509879364) (lf 855785093665898508) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781943) (lf 909835988728627270) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 1026932871938015243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 499757) (lf 8486457139288823463994) (lf 499757) (lf 499757)) (node (lf 6241820749) (lf 936849887629803542) (lf 6241820749) (lf 6241820749)) (lf 3408153)) (node (node (lf 10805829783) (lf 1008900880973791256) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 8486529214475047567450) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859683) (lf 891809493980594208) (lf 1859683) (lf 1859683)) (lf 3162443))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 12550774955) (lf 8486421093999130017820) (lf 12550774955) (lf 12550774955)) (node (lf 7449747535) (lf 8781587002582412951560) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 7453340383171314171946) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 981879286095626284) (lf 1695919) (lf 1695919)) (node (lf 12416606373) (lf 9150611975841031946284) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215151126) (lf 7674755338759085572108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 127558248497246) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85231410240267290920763402) (lf 1117009263874179083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192430) (lf 9150620990736868098106) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510338139) (lf 8191291199919214952470) (lf 6510338139) (lf 6510338139)) (lf 3244321)) (node (node (lf 2214797329) (lf 981886979388424216) (lf 2214797329) (lf 2214797329)) (node (lf 14564253833) (lf 96768030056484) (lf 14564253833) (lf 14564253833)) (node (lf 13134604257418382426180) (lf 1044939577892519968) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473749))) (node (node (node (lf 9739988966106397196292) (lf 102263641554968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 9150566931048665137180) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 828747003226963980) (lf 16040845519) (lf 16040845519)) (node (lf 974965) (lf 972881984928546878) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 100064618528822) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 9150503894947532996662) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498008) (lf 7969687076654419230742) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17249018081) (lf 1044953874094030918) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 1117012563684425818) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8486511192379956658252) (lf 13624713411) (lf 13624713411)) (node (lf 122610177917086) (lf 7453250302382673575962) (lf 122610177917086) (lf 122610177917086)) (lf 3440941)) (node (node (lf 6644097059) (lf 1035944469373550616) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874766020744) (lf 828744803935240200) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 128108608643239) (lf 972874287541846052) (lf 128108608643239) (lf 128108608643239)) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 7822194192156302082076) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162629) (lf 792724803009429512) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257893) (lf 972874287676063782) (lf 15638257893) (lf 15638257893))) (node (node (lf 95118293049477) (lf 136348770959384) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 8486340038001930223660) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 7010528436916257636364) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 909831590682116158) (lf 2023543) (lf 2023543))) (node (node (lf 1745029) (lf 1026922976333217803) (lf 1745029) (lf 1745029)) (node (lf 11584825526706189451290) (lf 9150620988537844842550) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 999920078253867162) (lf 101166882144278) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326221)) (node (node (lf 1302559) (lf 85767678558232) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1026940568519524438) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890961569) (lf 1044925284241145888) (lf 123709890961569) (lf 123709890961569)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 7822257242551085383708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 936849886690279432) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857051963562) (lf 8191237165519779430438) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 1187975) (lf 1187975)) (node (lf 11879678096) (lf 1008900880974135340) (lf 11879678096) (lf 11879678096)) (node (lf 14295916741) (lf 972878683977744396) (lf 14295916741) (lf 14295916741)) (node (lf 206716307161204) (lf 1071965575314260038) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 819742003734659206) (lf 1117004867103031372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341815) (lf 1026922976333447226) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 1071957876451164182) (lf 14832853205) (lf 14832853205)) (lf 3162395)) (node (node (lf 12819095707) (lf 837769590141796376) (lf 12819095707) (lf 12819095707)) (node (lf 13893165251) (lf 9150612004428334268512) (lf 13893165251) (lf 13893165251)) (node (lf 13060754226330580041762) (lf 127555161292832) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 8265096193911231774748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 1044957168468213768) (lf 6375989319) (lf 6375989319)) (node (lf 7449927759) (lf 104465954111550) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 1026915279751708683) (lf 2214731789) (lf 2214731789)) (node (lf 12349489316) (lf 837769592020877366) (lf 12349489316) (lf 12349489316)) (node (lf 53332287348821) (lf 8781559983183671934988) (lf 53332287348821) (lf 53332287348821)) (node (lf 892989) (lf 7969885257028256448574) (lf 892989) (lf 892989))) (node (node (lf 120407194837147) (lf 123151745466379) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 8486457149184428113996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087639) (lf 8781623039076013375510) (lf 6376087639) (lf 6376087639)) (lf 3227943)) (node (node (lf 123705863954589) (lf 1116994970222805016) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027366537) (lf 122057602801758) (lf 14027366537) (lf 14027366537)) (node (lf 13134604257418382180388) (lf 1044953871543894048) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424599))) (node (node (node (lf 221195) (lf 112155286503435) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 8486529180390187106332) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223439) (lf 7674539165976971395084) (lf 6510223439) (lf 6510223439)) (node (lf 974931) (lf 1071964475265761348) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 8412670160794827784246) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 828750302432985110) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 8781623070961850581072) (lf 3350935) (lf 3350935))) (node (node (lf 10478020867438799962124) (lf 1035951068658057312) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161600707) (lf 9150621000632472748108) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 855780696558911514) (lf 53332690018385) (lf 53332690018385)) (lf 3359031)) (node (node (lf 12013838499) (lf 125351037157400) (lf 12013838499) (lf 12013838499)) (node (lf 12175202411205714526218) (lf 1044917586049024008) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805324288167) (lf 891813892295540772) (lf 135805324288167) (lf 135805324288167)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 3691372583) (lf 8412490002516081475612) (lf 3691372583) (lf 3691372583)) (node (lf 51132458639373) (lf 792727002032717832) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960227) (lf 855785095410728998) (lf 16040960227) (lf 16040960227))) (node (node (lf 6346382602072256233604) (lf 837755296490422283) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 8043699245025388494892) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 8191120057635816423436) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 127556101013566) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238650343447) (lf 1116994970222805003) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155454634) (lf 8265060181606887161914) (lf 104466155454634) (lf 104466155454634)) (node (lf 1810525) (lf 936845489583292438) (lf 1810525) (lf 1810525)) (lf 3260687)) (node (node (lf 6375612447) (lf 1035913683047514136) (lf 6375612447) (lf 6375612447)) (node (lf 15369674949) (lf 1035951066443415638) (lf 15369674949) (lf 15369674949)) (node (lf 141302345441441) (lf 7969741125347505913888) (lf 141302345441441) (lf 141302345441441)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 19864518664) (lf 8412553052910864777244) (lf 19864518664) (lf 19864518664)) (node (lf 8707800064226900869260) (lf 1071957875511640072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892973) (lf 8191327237512327004198) (lf 892973) (lf 892973))) (node (node (lf 1302667) (lf 837764092583575563) (lf 1302667) (lf 1302667)) (node (lf 1532083) (lf 8265123224305089069100) (lf 1532083) (lf 1532083)) (node (lf 990910679573217476) (lf 7674701295563557027852) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456441) (lf 1071967774337515594) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48930482233353) (lf 1008922873824018516) (lf 48930482233353) (lf 48930482233353)) (node (lf 516143) (lf 8412697184591615311930) (lf 516143) (lf 516143)) (node (lf 15101305037) (lf 7969849206241004863510) (lf 15101305037) (lf 15101305037)) (lf 3375389)) (node (node (lf 14966841503) (lf 981884780365135896) (lf 14966841503) (lf 14966841503)) (node (lf 14027382981) (lf 999876090942701580) (lf 14027382981) (lf 14027382981)) (node (lf 15369789603) (lf 936849888300892192) (lf 15369789603) (lf 15369789603)) (lf 3178833))) (node (node (node (lf 319495) (lf 126452897726475) (lf 319495) (lf 319495)) (node (lf 33538124898317) (lf 981870486714236956) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448519) (lf 7010438364923710062604) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 118759605272664) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 1116987273641295883) (lf 5436088337) (lf 5436088337)) (node (lf 11437260579116744491030) (lf 8486340043499488362550) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348761) (lf 1044957168736649228) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105565) (lf 8191291221909447508030) (lf 2105565) (lf 2105565))) (node (node (lf 120407194820755) (lf 136347495612427) (lf 120407194820755) (lf 120407194820755)) (node (lf 21475344416) (lf 1026932871938097228) (lf 21475344416) (lf 21475344416)) (node (lf 105784551419033653416149022) (lf 828750302701420570) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424553)) (node (node (lf 123156108132508) (lf 1008918473160097816) (lf 123156108132508) (lf 123156108132508)) (node (lf 15638143185) (lf 936853183950094398) (lf 15638143185) (lf 15638143185)) (node (lf 1044961022799544484) (lf 828753601907441700) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342681))) (node (node (node (lf 1269899) (lf 119855827861528) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 7527091331768779194412) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502292496) (lf 8781343810401557757964) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 127556637818950) (lf 679987) (lf 679987))) (node (node (lf 1728659) (lf 1035927976698888203) (lf 1728659) (lf 1728659)) (node (lf 9076653869361651925158) (lf 1026920777310191670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625001034) (lf 8191075027137100775446) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 1071984269562069086) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606860) (lf 1035953265466703883) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8338874188302428700867) (lf 1035944469373567060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555735073) (lf 882806692369694746) (lf 53332555735073) (lf 53332555735073)) (lf 3522871)) (node (node (lf 15235080355) (lf 1026940568519524376) (lf 15235080355) (lf 15235080355)) (node (lf 13758980291) (lf 7969687068957837836296) (lf 13758980291) (lf 13758980291)) (node (lf 127008828350631) (lf 7674701308757696561188) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 7527091322972686172188) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082885) (lf 909823890879496200) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906463915) (lf 936849888703545382) (lf 15906463915) (lf 15906463915))) (node (node (lf 139275) (lf 954848892238331932) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 9150503889449974857772) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 909823891147931660) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 936856486981271620) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 981896874993221643) (lf 47832447049751) (lf 47832447049751)) (node (lf 855786745484361882) (lf 954865381355978810) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869853) (lf 1071953478404653078) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 4228112407) (lf 918828887084204056) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1117019159478976598) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191840) (lf 8191120068630932701216) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227975))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 918820091662532636) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 1044939576281907208) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 972874287944499242) (lf 1941733) (lf 1941733))) (node (node (lf 1433735) (lf 94567060389932) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 8412724198492798189612) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 7453376395475658784780) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956054201) (lf 1071971072872398928) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330573015638421454856) (lf 1026937272601968724) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4228309039) (lf 8486511182484352008250) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 7674728322658879438870) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 6509830175) (lf 1116992771199516696) (lf 6509830175) (lf 6509830175)) (node (lf 14564335815) (lf 936833392740794394) (lf 14564335815) (lf 14564335815)) (node (lf 1859779) (lf 1071957877122252832) (lf 1859779) (lf 1859779)) (lf 3342673))) (node (node (node (lf 1368199) (lf 94567060045848) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 1116978477548617756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972619) (lf 8781325796003048243212) (lf 14966972619) (lf 14966972619)) (node (lf 24696963180) (lf 882809992380973118) (lf 24696963180) (lf 24696963180))) (node (node (lf 14026940557) (lf 837769595577647158) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 8043699250522946633782) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865689) (lf 6125012669280108625942) (lf 66526426865689) (lf 66526426865689)) (node (lf 210014640652382) (lf 1044957172092092478) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8043492070650799079562) (lf 1026940571136852058) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 8412697194487219961932) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 828753601236353050) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260715)) (node (node (lf 2617548835) (lf 116554004594712) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874766020804) (lf 5682272789415183171592) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 61029808136231) (lf 882802294994272292) (lf 61029808136231) (lf 61029808136231)) (lf 3473755))) (node (node (node (lf 42334217805837) (lf 123151744958475) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 8412535047308448284716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206733) (lf 7010483400919983849484) (lf 15101206733) (lf 15101206733)) (node (lf 2023603) (lf 127557308907600) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 918836583665713163) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8412697182392592056374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 7969732112650693017622) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227913)) (node (node (lf 121506840682651) (lf 1117019160485757030) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042021381) (lf 8486484175180238897236) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944727638820388896) (lf 7674701303260138422298) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3506491)) (node (node (lf 1351717) (lf 1035951066443415576) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 7010483398720960593928) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 1044949473765752868) (lf 135805189808295) (lf 135805189808295)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p37189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ca842c59503ad163e2c785970db50ed603083b4a10706ac2b3475f8c8609fa39ac75f0e6942061998ad0a0ff2adc83ec54915591eb63c187ac8e5f20c4397507b834e032283cc1eb04211c5e05880b50acd02ae38b80aa80d300f402d80689e9f01047a7507780823daa83ac0eb08b20322839c335143941c614c82aca0df02d406382aca0db1e6c37d506b8d120d22834c79d0f5320cc3d44ff380f20a4c064482181ce07523cfc0b503b51c560558ff302451c4605587110e2a20c441086fb0f3e019c00383a8a0cf0374832c05f052a0322831c8470dbd418622c8566a0bf02d4156505d80620212801d0030101416e152834a8e371c6c0555059880611da82bc0530262048a82ac0b120a7030c15350518dfe1eea40fc71101551d4e41c881f0cf11c363868752a09f0cd4567504d8ae6253a825c0b101860ab2824c7210e651c4e00880ab0e261baa823c05d036a04a23cbc8210f2d1e963c187a4a08b03741565003a00602aa7f1c30701563f8c0a35043a05a0d62820c6ff0e1140fe28c84910a8a13e27e9c05f1fa540f60d78fe0a07740841198759105540863449020a0730c9c1ac5037864240d61998352a067211c3bdc8390ef540c639087468ebf203c3af4fc780b600fc7e3501b80b6406a3f5c7bf0f061c3a386c7eb0e1940be06e8273054d401e03a80dd04e6401a816c8270f1140ae14a8226a0531abc813c6d3104a20e441b475990321d627ecc0ab1fb2019a812c0b1017a3fe2358c689091a137c28d86b08deb1bd43e44fd3852a3f4a811cf710af9408634886aea03f211c3edc8390fb53ee680b87798ef221147dc48279052209a38cc719015540763e887f710991f0e41c87c2a037038c7fc4fa986a63ea43bc50198d361524371434f835e0d3a80bc2b3067a0c2a7f7c0db1fdd405622d80c8a02706bc1a5500181b240027ebc0b1016e3f5a3aec23b01561c4c3ae474f90421d3a808c1b305ce04b2807c7470dff208437f412d80ba04b2034c0d900d1403642287788e0f20cc383500b90861b8a796c6891f66210e3698f2d1085402678787fca00f011c04b500590661d72801c71110621c12800c075007a025a377c7a501561bbc38d4fff8e2a02aa7fec8210f3d3fee0778ff09ff300fc0344ff780f63fd622a80c89fe33fc4055472190421c827f9c72110421c527f8c7171ec604827f7c075030e3f5a38ec8310e393fb60558fd99fb21bea7f5c80f0e693fa63cd87429fcf0664090474d90621d32398c8330e613f2e0588fca9fcb117c2b3479b90621e6a7f1c7310e2720cc3894fe1852e0d2a7efc7430399058603b81608ea306a41a547238e46203c3a84fdd8e3a20c437d46ed8dda1d4a7edc0dd0555059603b80f902c93f6641887109faf011404b4fd580be0a847e9c1eb044d3f4602f82a103d608a27e7c84b102f197c379c6f3102d3f361968fc89f9702cc1a54fc98d221b8478886ac9f8f03840344fc580ee0592789c4630acd0d263488f12868f0d2406183469f870e443bbc53b096d1bde37b87769f8307d40fb86869f7f13b47dec6110d851ac625187c90d621bd637a882c9f7714940e1857c9f731e141aa4fb7811610f27dac14502e51be641186f910863ece34886e28de3209c378878906a53ec60db8f9b06953ebe35283010d8d3eb636883549f5707244d44fa98df21e127d3c57d0d1a122c3f987c509453e963c286f910863e827d1c1ed008e08427d0c69d0dc53e7e1aa86d10af93e763c2876f908a1dba7cdc0c70ac93e663e188390fe13e5e29886da9f2b046c16d4f938e761f1641487c48fb31f6442287368e571bd43954f91809608427c7c7e10fee1dfa7c6c7c11f1721143ec4f8981ce0a9a7c3c6f10ee60b6a7c2c53903191f3642287cc9f0714fc04581d103193e0635084d71eff046c2634f7d853a093a0e3c1c706b13dee29d8645073a10ca7bcc6410a620fe42194f778dbe19747bac843108a20427b9c6ad0af63dc641388290fe53dbe2e986d9096d3db634e833505b107be0f781ed06393dae02d80e300d13cfe1b68f3e9ed302c405a85629ecf118c0da855e8003001c0028001088612f41d481231ecb1e847b1c80f0e453d8615b82ce9ebf02ec060802e9ebb1a2c2e78f5b8da62004414883a9eb307bc0f886869eaf018436186a307693d5607b849c9ea714dc21c4f518d461b227a7c0e11e9b016c0344f4b81e204427a4c5370879077605780bd03b1075e0ee80b103ad3d1e27786ca9e8b192436d4f4381ce0ab27a0c2990cb13cfe03d845d08013cf62cc85910db53ce62c385810db5158603d83671e7115762b080c50ab93cee0d5858908b2158a79cc41f08aa100279bc6d306a620dc41c87869e6b083c103802e9e671924798c53f0db53cbe27b86d30fb23cb642288349e5707cc1274f298d121abc2e48f27904a1ffe41c87fe9e4b147431e8f2384ba3c863698769103220f278fc6490a6e1b6a78ec6850cfa06b40d782f89e37024436b86d509063c66026843c9e2f11f424280c89e2b1a24348860b0c963c4e35786e11e23208c787c84510853c36344869509b21ac2785c10102bd3c2634486970d613c1e24a8497005d3c1631b86649e070acc1978f0186420c22117c1f3053608ba77fc5190a8a3bf624884f6883318d429184189df718dc12e4ef9843608ca356c6890d59) (ReplayFast.packedGroup 6 0x24a28abc32d02aa0c6415e833511ed215e2ac855b0d9e14b4037806d0e721dec0bb88ad229e24440aa8856a29f01bc0388f7186660c3242bc85700d60adc18c831d053a03248a08f83031a24a4044863d11a50c3e196831882e33dc44a184db229e05c47b8894309b645ac8b0896300e601b42bd854322ae209439c877b0f621f0c2518677061e1b3c20d892922df14c41fc850c861f01bc036807102ee0c3c456891122bb14cc8ae51579ee2455c4a1516d8e7e20da8b5c4890946254c3e1854922cf1fc42bd4f719ee2043445681c3111145760aa850e9ee305c4348888909c215fc7b886ac82e305c427088889edf0e5c7b74171a2ba250c34886ad104a20b43fa817122ce45aa0b8d15d12861ce4037806d0ae605c48b5c10d115945a62db802e89f7151c27d515d89b645848ae8962a2cf3eec44451658f92458e41686aca2c301bc0399123091a1f748afc7c50945457626d869122a211ac3e184a906f211c47bc8928a2b71ab4348885700d6209441187c31e1e128c3718489065a144c18c80f505860ffc01751598afa15244a9515789b61aca8aac29d0695454e3ca87b8a2a32094356514f8fe21fcc3e18827094619bc356514d839215fa8a5c4710c6a106a8a4c5b70b6a00ba893c525224d451e235857aa28b124c28651238a36448a8a1d02d06a945060e881cf019144fe28e8845125144f631886daa2770cb41aa5139a01a1cda89bc2470c5144d63f084fca04f409c3565133848e0c5a898c247225f0adc18b512980e601b4894512d8c8224a2895c20104c544a6238841aa24f01bc0368329038a05d2892d03f0fba209c3565123891a13f21a7c29d062a0d3a890c073089a1e9a88fc07501b6032288ec5310a25446e0248098a2331c1c3ce51178b72189a88ac0350756444e8368066a22300f404c510f835a03e40ae510d8c9210ea2d1c5071e1516762d186d70b3942d604090b50399442e07f82b702b9442607981a502f60572042c0d10072104404250af8c7e42ba0b0c15d02c2040428651078352076a882c0f1220706cc0945101836e159287fc6430555423e2e0908ea1fb11642b245f9805603d407b83b50be717cc2fc8686a1f703c409450f989e6159a87bc53d0db543d60789046a1e70dc41b786869fc701c41448fe2a12f0a5c876427784ee425a878c48d09ed43be15a82cea1db03ac15650eb88c60ed2874c4450f4d439e2c481daa1cb00c420890e380ce43868208082a1bf06d409750dd8c8218b286dcf9d06a5436600a8f4ca1af16cc2e950d58a321baa869c299055541ee02e907aa1a3030c0e950cf852e3d0a866c0e703a6432e0618f42a19314ec36d50c786960d34862c2bd0639430e0ff8280a1830a5c1565075852e06dc83a50bf822203d416750bd8cb242ee2dc862ca17315e423b50b786ba0ea285ac7070e8942ce29386d2a163119c84f50af8b6618b2856c5b90c0d42ae80781cca153104404150a781ca3d32852c5790399428e2f583b4885f0b1c343418b81be062c2178098a143403440e4f599eb20842818c5710976073481881229fbf1e9c7ef509f854a1962824c123209205221b2c3650769427615b831ca13701047a6509986ba0eaa84bc4310135422e321827ca0bb1e3c36950578352074a7fcc6330fed211632086da908306cc096483f81be10b404d483d8da620ee3c7835486d70dac1b4868690730a941a64835807e3d32419c8370fea15ea418c63704c50bf60c3908a85eb0bd433f82fc9053035423b481f8326415a40cc06d20b9019e02980668b971a2c2e545cd8d1617320a3c06f028d02160368084847701c411d414980de05221d5c05907550206036808087df01cc1f743a980b20ea21d6c0590759052e037814a843b015c10e412780aa049a091c0550245049602a81248243015409043ed80e60fb2041c06d0105021e0368086883311c420c44a58d1a1292254c68d0951129e34684a689471a34251423d80e208f2357c6890d5d1ace34486b289431a34250480f864e3bea2e7c68b0b9d171e34585c68b931a2c2e4480d80ba3fe2405c82910151f3e41487ce8ee720a43b9475790521d5a394c8290e51200641488008fef20e441a47b190721ec23b2c8390ec91ce641c87388f4f20c440f479190621e9a3c7c7910f1d1e063c887808edb1e443b6475b8f221d6a3a0c7910e811cb63c8872c8feb1fdc3fa47e18fee1f823e8c7f70fa11f263fb87c88f6b1fdc3da473f8fee1cfa404c81910191ece40c87b2900720644014679908a19e23f6c84510111e0e3c187ec8faf1e0c3eb47bf8f061efa3ccc7830f311fa640787e88fab203c3ea4749901e1d222d7c8330b5d004641980108f2b20cc3ca46d390821b4a41bc83f0da520d641b86d2903b20d436947fb907a1b4a375c83b0da519e640e86788b5f1fec2d740118dd600427f3c0ef00aa3f9a815c05f20553efe3518fbe9efb01e47be440180f6100204ec0750139026e03a809a844f017c113422b80be08aa114c05f045108b602f822c849f01e41274f2b80f23caa097c05d025d026603a8098812f01d404b412980ba04a2785c0771e15057e03b815e82bb01dc0ae416380ee058a117c05f045d425609b81cca127069c096509181e204ae02e812aa11f16fc017508d8dd21b6a3b4c8190ed1422e06d81d2a113192413e50878c92)) (q (ReplayFast.packedGroup 6 0xb763eb870285af0b5c33882dca2e700c42038082a2d706640778146a2c30a5c1a6515b8fea20da8acc079053a032289fc6410c513e9e07f8fc48e2b015438a4f7d809e00ba7b8c5bb1e231a9c3434d67835a03e40974d57862a3df2638c32d04720c5a157c0dd01350aa615780b30551260619e8f091e221b8a4bbc64d0cbd25c678786de92c70ca451749538da2133c7d349438b521722494c48b099e128a3f6c5e10fda1ff2456c48b115924462be88d38fea2132456c4cf2032128c3e2884891131b9c29a86da8f9f14d425b441b8d221ac220cc0f302b905c63e7891102e21cfc0368419115a01bc0bb4171922222244a1868d02e21f3c41b4171883605c4319863512ee24a42d983930ba505c60b889810c26258a444c911083222b40b8898100de01b446986cf18e21334275897112a622242a481c31f7605d439c87f098e3234c638853b0c6a24a2638cc7112c718cc4bb48d392221f3c41b841b0ed6234a488c419115a05c44c085290a56149428f8943125225c44b184eb2345234e3e7806d00e21a2c4bb85b3122207fc105826311a524460b889810c2617523e7c41922c1106e20c88ad0c6218fc320897712521a2c29588370c860cac46944198f9e355c318891112ee1a2c20c89710a7205c44c086e70836258c89f918e8f9f355c318841912e214e43e7841b12c601bc039806d0f6a1f84891894323023f0c25b892906f2147420e4d5782e2260420c8971192b14e48c84911883225c429c817113021b9c8ad44198836258c0b8898100de01cc28c84fb0fbe1ecc64a891112ee184c2d985d306f20e4c20c8928992b18c46b349118c6604344a1868d00e601bc20d89630a3213ec3ef87b31f161f3c0368071103a0c8419391291222234c4948247012a222426e8c9498e305c44c0863f072e184c47bc4b70d02174a3e7c41b12c613340b8898100de01cc638897109d622244a989430d36122c2a791230fba1f843e7884d098e1b8c089811b065a0ccc47b89110d4a0af418082f898e3133403780730a32151c27d87db0fe2469c2be441b82e22604037807300da14cc7b886db0dce25c463884cd22e624440aa8d571286148420d818d18da06ec8b587f122b1355e0b889810a663dc436d86e712e231c48b9891102aa1afc03784930a1e144c444845f0aca07240d58d56a2e701bc0388321235131c68b989770c661a2c0b889810a663dc436d86e712e201bc03891a518e2244419083330da61e041864c7182aa31c28b9c171130214cc7b886db0dce25c4036807122e645dc469863704c21d9c3b587c50f6a16cc8d591a50c2644a42e98393125146ae0b889810dce25c426686bb0ba60de425991ab128545de8b98171130214cc7b886db0dce25c48d6891122ee14848d284ed128546b60b889810dce25c40378071235146ae29084a8a3530ccc186877b0f0e0d548d3c1c91111469629185211252250c8d1c4931f8545de0aa8171130214cc7b886db0dce25c4037806d00e2106c1238c6498e305c44c085331ee21b6c373897100de01b408689431112148426e841b18e145ce0b889810a663dc436d86e712e201bc03680710da20c9c190841b11a624440aa82b704163d840c68c6506320c040d49157853a0d327b8d1a30c863dc2896c493096d3dc646983270d1618c43208929225a1db47b886d2a25b234c31891569ee3149c8bb477986420ccc3bc830c9acf44a48964bbf86423dc220dc533030201bc039807108360fe432085130a22359c3408627053e119c32c441b8ad201bc039806d125218d4238841b0f6a45cc41b8bbf177a11548c6c0df090d45ce8c6832122fe24428b5c7b122e644a48b551a38c7e25da8d0c6470db5467e32186daa33b1fec8cdc6f30cc9466606f809aa32f1b0c33d85d4a32b1a0c2ec51938f9220da8c8c6e70db5463e3218837231b0c9c469518b8a8e14642be5189904a40828c3c155213946163e187ff0b8e19cc25051838a4e0df420e518180de01cc244849312c6254c8bcc54f09fd456e31f86daa2af01b403882609e5b14c434885b307f214347968626a29f082c2ea4f2d8c96150c36f473b904a1aca0b8d14f0912456c0b88f2d1286149c494852112e21cec4b19179104a1f0c252837908fe3de28a7c1711e5a250c29488ad0e76258c28b86d122f22094411877b1e1e453c488815522ae143c2a18fb2a2f31acc8adcf2d22b6250a796c691021a1abc4568f2d104945d61ce85d89e5b05c4368806d00de1ce40b781c111111cee0b8851f0a3645e20b8c06f00da05c4367873b02ee3cb239dc73b10af209c810417182e2215c8b0c3291159456e26f888882e305c44b1868900de01cc036881d106e3e2c39f912302ee45e2796c8ad10af05c44b1810d1286222426f916082e345d442b817112e214b43488f2d0642244419488ad02aa0434084850f128622242a184df22b545fe15b917d848e0c72796c689106e1cfc296868900de01b440e8177201a22b48a7891122ae0554796917b8a86143a8bcc8ad22ef04344a151758d2245d242bc69110ae45d624484931286254c2689165a2ca128a42bc17112e214b442b850d22e718d48b548578d22150c42b88470dc645cc1998910a2e7150c3488857108e1b8c19686df0c960adc18c8509062e45cc12388d2a2e718c431d897722e316cc313516b87f2) (q (ReplayFast.packedGroup 6 0x38225f6d115017a02bc0ed8be1126e1b0405f8611055a2fb49358da097db02f405781db00be01745f692690392046c93f8d0297db017c02e8d9319de046c93e493797c213b449b8eeb180a046c5f6813117c213346a3846b00c2016c1f18379240649dc88a88e2a4ef122c252920f8f861fc467b5203a22a23ba67bc5210af930165f68eeb126e04c45f084cd1a8e11ac030805b129a13b41f1893106f214842be8f99095124de05e80af1dd6076c5f084cd1a8e11ac030805b19ee301427683e3126e0de493486a10916483c2524c05818202f402e8c0499ef02f40578eeb03b6030402e9203180b159467b4bed980a017402d80bd018215945f64c059dd6301408d894d24ee4a02602c0bd015e076c060805b24f61594602527b9dd6480e88a926a9dd72f842668d4708d6018402d887d09da0f8c43a887106f2122c29084a10f8e200c030805b08d60f8c1bc80bf015e017c775839311060ab43198e13184e08c42e74eeb88e221b2771c03500ce0e0c3ca86fc9a9718ec9014bf98c6647fa5f0d277222a02f405781db17f22f8402f805d1a9638dc6e681311dea18449334bf997c2016c93b8c4897c7122c2504be197c62f846a3911508d6018402d8bf91dd604d47719266a22b1a94180925a9dd702f405781db017e01741568cec97f315e409b887c97c32f8c6a3846b017a02bc030805d00b649ec18081db17f22f842bc927f1dc718441f34bf99a8e02f4057805b03b62fe443e857924ee30125fcc0bd015e076c05f805b02660ab45fd4be39a8e02f4057805f00ba016c0ed8ee31dd62f8c0998bf89dd7017c02e8135026e33aa771c0af017e0ab405e81db00be21f42bc8d909b2f0d7488a4d8d8462308a6a3d2771a8d33fe19682fe981b33fc60681311b19354668381311b2d351e6a88d471dd602fc8768e809a8f017477192831a8d4a163ca8380a507017405f90ed1a3549fe477821b12dd499e93388629dc7018493f84bd1dc6018405f90ed1ce949fe4a6927f10ea4a0605e80af00b607240ed8c04a4ff253493f8875017a02bc02e81c903b633da93fcd51129a02f405781db10ea072409a8dcca4fb254410d88e6a4f7030405e805b0aca30ca93ccc3102662f9a391c21d0e46049a93bc0c1017a1592939c1311b753bde05e80af03b5354605e80c10aca49dc02e8d51017a03042b2927324ee016c62780bd015e04c40ed8dd29dd338e477485df1ded49de36083d71d7549d675685df1d9149ce939927510c6030405f80bd069a0cd42b28e94a4eb02fc05e805f00ba0bd435282fb057a0d2a939c87d099a49cc1808862a4e70cd47d0884d0fea15ec3689271866a3e84937c35324db1e3c427526b839223ba934c1c91299499e10d8886a4cb02fc05782aca4c7099c15352618a661b6a49bc871039224da92fc06100ba016c6918c2d026236d292ec2311bb54656323820b232a0b3a92dc05f00ba0ad417d525980ba016c6938c2f026236da92bc231188949562d88606a4a71c043d083a9000e019a928c6810d0a07f2927c2bd063149360d68128a49714f425b52498b7218ba3cfc0c50f3d491e32a85b90c014916214924386ce1002920cfc1044d0dd61ba8686a47f02bc0568367009a00ba91ec5091e7d48ee143821ca47301341d184b307cd48de0e49235a2861aca919c7c50f1148c60c6922f81e63f12916d141244d48ae41287ff0b8d1f663ec8174a45313b47e152278a721682912c1a922b122b629088aca4470634022809aa4430fe421d52078b62481a90fc6d70daa0fcc21c521d8a32151c27b521b8c92025413f521987120e6c01752178c760c9c1008264a42b012404e50bb80f601e485d52138c96197c2e4921190022052907c7c1241b1f34263520b817602e403d80790cf61a8c8fb52098a52475a903c60f0ba548162ea8683059d480e10085ce9a7f01ec03c862b017602e403d80792179317603d80770a66144262ccd3f18ba101462c4d3f880e102c69f5201850e1e9a8ffd15b0af947f623f85a4a3e301ec03a864123e147ee3e484a0a3f314fc21c51f78cb218ba8fac64b0dc147ce28f9028a3e311fc21c51ef8d2240a28f6c07500f2473632391cca3d713a425b51e9904a1aba86cc0ad21b10d26344833d0691479e1298c9ca3cb02ec05b807b00ee159428851e38d2e40a63449028a3c31bac8efc8270d65477624684a2a3b7135c2a28d4aa3b301ec03b852f23a93e563508f94a3af122c26984a28047008c00a8110a3ab124c28951d38db2063216dc11305b517962f28686902f205c3fd51d184fe473e05c80ad0559473610582808def0b6c37b86aea39342f4315484390861b82330c7fb0de61982820d1c91ae9360634b8d809f0f3e1c4244d8185b61ab437bc6f7105d32e66c08dc302d232e240cc03100ce410440c51cb8dea128a8afd15f0dd5464e8c984a0a04f1a2481351c9994e05a46d851c7853607cc11441fb852a470a0fcc1f903f61a1a8e2c7db0fe215f28e1c1eb045147062b280b1090d46fe2c28564a37b03ac24351bb8bbe0eb2177c2ef025d46e606e8269013546de34c86e0a36b039c0d580c8a3670a4c13391b183da093a8d7c02b1ee23c1c08851ad8c66250a8d5c5cf1e4e1aba8d4c32706a9469e1938f36a34b197c8c7c6f31055444e88983a8a303407c27c51778c5e190420047d789ce) (ReplayFast.packedGroup 6 0x4f4e340867d27a50e7e29d8091073e10f29eacb650a3a2e829e9c2230c154f462a78b94a79f1a0c18b53cd8a4629aa9e5c68923c14f261218280a78f0af41a08316a78b4f14524852314d94f16295852516d13e967d28354a7874f0c291852514894f0e5b2852b14d14f062a387dd109213ec187cfb302860c3a9dfc3351e6d4ef65bf851d169d4eee575851915d94ee6551851915494ede2488aa0a76b4ed428c851f149d4ed65bd852514994ece37886ae863f0af418f53b18c761fda8fdd1fb10094ebe29c815f06394eb6246848b17254ea629493a89f6f14fc7db5365a6ca1ab29d5c51b0a4e2d7a9d4c51b0a4229828c9c48d23254e9e1be9184a74b146c293852116b905e603f8178a6fb4df440253a38a921b7a9d0c5270ff54e7e2908a24a73b16a43498f28a2d3176c2ea83a122d14e6e15e93998d4e0bea9cbc78f20714e562858686a3271a348c95393838240e29c8c6930d5d4e3e023809ca5f314cc97c437586e60dd29c6c4d109b62e529c5c48909454e269c4938b147a148c527538b8a4a14ac5a553898a4e14842948a42a70f011c04c538594aa14ac5a85383838a20f29c0c33506a944ee3c781c5065244ec18b537f81be0262793cf270d654df63e484a8a6f70cb41a953798936056c28753778c7248aa907c549241e24a29bacbaf099e2e729b9c3df00860f9a41dc83b109d4dc619a8aeaa6df06940d4831aa6db12342458b8ea6d70af41a18316a6d30c5c0d7815ea6cf1ce43c34f5b9eb617229b2c8250fb63bfa9b1c1c5038227f29b0ceff13ed4d7e2a784f6a6bb1a6c2a7900aa6b7234c2bd5359818a0d329abc549171d4d5614e9012a6a74a641ac53518fb6459a9a7c63323c14d360148fc4a697050c0c653498726351a9a3c4810191410e82186aca68b1a7419a86e0a68705340c6534181d2063299fc4a7267b1f24402533ba666215e42b8848a6730e4c9035337835a03e40af4f8d9dfe3e34494533586f2129a998c60d0b624cc2945c60d25154cce34c864d0dbd4cc635186009cab39546d085731cb14cbe2a3854916e14cb62a78b96a657151c8ee53298186076a37cc6f90d594c9e1998b44a64b11ac21e532388fe13bc2cd53219e1e4c5298fc6110c054c761c985d8a637013c21e5319a2863c2298bc3a1041a1762982c69d066a4c1298ac64d236d4c4e3fb9188a62318cc369530f85260ab2986c1c502e54c2e1eb83bf0c094c2610d903aa60f1a64982c21b1015277e26a89de83b306940ec53038a7248c291bc4e1246d260634e8980a16b033c85a4f2d8c823cb2818c19720613f8e0cd8fe2833b113c0ce525381aa494a8f3d1e71bb942560699094a38311648e045f988ca17e2965c69525953ed61928fb4a557190c95552218a6248828ddc451237542a606890a8a37f06ac8df5179892245e227dc51909f544a631a9128a1cb034487251eb8a6a47aa97dc53325f54bb629792eca5b707d496d52b388824aca775c1b11dd54c060d8929e9a8f14fc6a351f18a6e47c297fc1a70251493607c924ca5fb0cd47d049298a4224a213bc0df04ed3d1e3738f46a2e318fc8b845a38362168a0c5c04503153cae14d8f2aa5f7055428852f982aa4bde287868506394bd62338de3853e032260fcde30462307a979c4710af54bc637a8f0ca5df13a42cd52ed82aa4ada975c1eb044d4ba67908260a5cf0af417b52e589d61b1a971c4e909261f3a970c76504c14b7e100863b12854b7614a822c8e231c44001800d22254b6e170822aa5b307ac11552d78c66171a96ac5b30c7e17528bbd1770c514b4e332918f0d654b4632592c0a59f1a1417d52cd856e0c622b1c1b70ac548ee0f1923a92c70c844b152c98a364b22965c4d109161322964c5290a4e29024f0c9e10a3e2632963c6a70b621802962c0e305594b0e5c6837d16dd4b0631985cf257f484432f511181b2444295ec9d11696070c51e52bb807e3d2a95cc1ed04214ade249850e883306c420c4fb58a3e3ed295ac5bd005d079e34881e6a5670d7c20283eca56304042858fc4a5234a447054eeb88be3baa957c6410b7e0fdc31352ad83660d32955c24704f9202e32686e110921dcc40582d90cea17823f6c5a9235a19343f652a98092025a8a9c41100720344221835d22a642dc3ce8ffd0f2a1eec1c084dd08ed454e208803901a2134c26b838122a611da377c4d309ae13645c3419d80de016425c819d0dde42da953c6390b8d48ae34985a924561aba952c6391e514a8e28d848d0941456e8ad857ea54313cc2af529f8a12057a94ec2311b294a6e1ac857f25331fd43c652978c8a3cc294ac67d0d0a0bfa949c1a10986048a8b1c53108711f4634a84c50fa2458a948c2311bc14a3e1368096a4034804382528d818202fc32c458d8b26163436d528b8b62174a944c6f30f1e197c3678352a50f193419a91b6a5071a543565281817e02f41a6527f89862532927c05b24ca308a8eec6f9204125c60aa924e8cf3146c8ee41e78d5a25c441141e583ce079433c527d897a21d293dc7a11ffa3d8c7ff8009024549de2d885d4a243448437d46098b52171a302c6090cf618126a9c1931aa549ae32592698d221b7a901c3f90c4d3bae28485629a8f192404a843c980b0ccc7d94bed86c20fb25f0c52f0db524de5f08bed222a24dc36080bf015e017c30882ad24ce)))) (q (q (ReplayFast.packedGroup 6 0x4ca2aa6c2c11f8950ae9ec942b1749552e70b82311855552601781512809551e0bd9545a59a06a48ab553d831a040ca9e5543856a3dc2aa0c1432a6d500ea018ac2aa7f3c3c33386e2aa7b01dc017553b80ee01e418e5539aa722e1c2918b50aa7314842938b68a69b4d3412753f5815a02dc9fa552180f6548271fc1b70631328671f8ca104a6379aa9bc239177d54d619a833314e954ce199830aaa6343f4288552f81ce076aa96c153299d54ae14982990c5154a61668ec2aa4f0cb4835552585d20c62027c04f0ba54ff69fe8daaa15300e48545523835e3f12a90c367005d547e10d8b84aa3b048c00487a6aa370dcc200510385f6440c17b54cd8b66533212dc32704b55466325906aaa2f0c9c1a954b98d3652e2a8ac2a10451544ea088512aa230c841998354aa1f0c8480b550d8646405aa85c3f5086554267498ec10dba3b12a83c14f0a1d54160818f34aa071a9ca798686aa03072481c54ff86662ca2a7ec2fb29f703f434354efa9de3aeaa7cc5d50b6a16dca7bc103005d53d615c82bb005d53ce15f94f2a9a7017c05f94d2907f012441f54cda99a18a2a79c2c1005d382e70584c31a0153c61518228a8c33a442bc8db0a65f4cbca304df19c4237c41188c30a0670ccc19086e320660c32a77cebf0dba3a42a76c105005d53ae2a18856a9d302548fc504f8666413aa71d34529c61b82780c3331e0151865b9854f16f54976a3089f50a9e27b260cce0924ba3062a73c0d50e23016438854e5866a538e1998ad8a9c32c7c2a78b2090931dcc42440f581ea03dc34354a98d2252a2a6fc60d0d46181aa6ec1ab0ac9443629f910ca9b714cc28654d98566086c7b654d79e1e1b92a66c643041653329a8c54726a153561999314a9a7017405e834b05e95346044818ca607450406480892605533e24d850ea99b0a0413e808920e1532e31a94c98a4e3cda97bc6352051431e2d98643048e18a4a6481550a664bdc18d82a5036e431aa64d4c90b66190c123862d00f618a404a853f262e486c1fb82810532081415680af01ce00bc0a8818ca99316cc32182470c5218b4230840106ce082c2ec485790ae49a2010c0130042016c03083a307c1531e23183e6a98b531426884df1345531655084d91341108e21186daa9873c3c9a254c1891a146ca1354bf95562ad426989aca6e70f9c9b98f4ca97b055428954bb9f8e0f82a5cc699173d52de05980b1069933fe34d8cfe9eff153c7bf54b58d4e180aa59c353065a0c5ca58c239295d4d3e345934e9eff12447bf54af8402203aa56c46b0cc9509ea13881ca8bb517413254ab86060b3aa54c69b0d3a2beaa53c7a90f71529635186e709de3ef28c0c69b0a9e12448c086dea3fb1b9c27791fca947528c28d851d16a1528e5c0852716c54ede24693b6a94312342488b78a93f120c23d80c8a93b27f426c8b94a937135427089eea93331c41a9549795da525628d8afca56b16ec95a5493a7ba00ba67fc7cd1e1e12442a784c70dc6044c67f549182aa0c62a47c4d913c5523628d848d2917153c18754898d36046c97e901da03a131a187c82510461f6c787830f09f11be634886f89e4f3c9c2e451dfa032477c424520da41a208aa43c32724e1449626a9124a90b135427089eaa907013c7ac5481864e2af2a3fd0191739512ea258352a8fb1d943c347eb8fd611daa3dd1cb0d6551e626f84d113d951de3e68822a8eb0c0c7b04ef9900e1d6c77c5473866a0d4aa38c0ab0fd2155aa37c3010c223d42a1bc7fb0ed20804a1b91a6a8db1a6c248854f23021b8aa35c20104b9244648886e2a8d34064a33c3510af951967cc92a2a8c714849dc507d8a8e41f2a30c5470a9227aaa2fd199031951763b68806a8b7148428c8b7ca8b3511433254578e5a1fe2a2acf0528a751141a95451a4221992a27c21b0bc151361d78376a8971e1c3b2825ca8930c9c55c534788f24d1a8eac53d02aa4752a23d0f307694cf699e85cea88b1bcc3c551258d2a449299ac51b091a4cd42ec54438da63cdc3b69437865a50dc12e544183922692a1fc0fd025550f6346942ea87703a40ed9439818a121aa1bc239225d50d63c39038a86718dca18c64d27d919861938660a6a314649a8542f864e07249cbd3970da550b618086c8a85715245c9542982860cb496654279f1613e2a12c5492665508e1bc92a2a8430b9418b5157863a455c18c45d78736175a831c7f720c5507e23585430af550762d885d6a83707241ac5419a74a50629a8d35124395066a0c85230a322d22a0ccb4b0a3a2deaa0bc5b11e21505634e86e090171a74405541388b20fc4219541188be1592a07ceed1b9e15cc77a540da7f20c5aa05c12905e9502636a85d2a80f0a4c7ed540586320c6c03c93f8a80726b426b8ab4a80301dc03c831aa7ff27ec26b8b929daf4ffc76b85791b894ffe2b8856f1b814ff62b98e7aa7f7370c76a85731db54fe616182c5005d4fde2db81fca7eb076c0c64ffb80aa3fea9f9c60d0d914fc693786e0a7df153c93453eda34a408299cc64526714fae9a2833524dd079e2a484d503cd4fa63fb93e78f0e0d62907c4cf241d4f962a48fbaa7c7011404b530d8a4a4c329abc54726ad4f86291851916bd4f7e19a9018a7bb1a9c2de8686a7b7011406e8096a7b3153c2a38b98a7af4f5c5d2851f14d94f5e28c852514cd) (q (ReplayFast.packedGroup 6 0x91c955962b8502037404c56299ec2012cb0856278c66197ab12c461213d588e500847113b9365e06a8d96a0cb419430151ab8c6646aab10c79b0fa541b6836957e8f271e6c3c940d987ca0f9c06c961f885a446aabac0d52ae92d5e319863516ad58760db859eac371a5c8a1561989be27ba06cc0df01b20f9ab0bc6a705fd585632196138b7218a2b08c247049a0842a27c69f289d583e0799300ac1b0cbcb05c3211e6d3f561f5911683eb0a847ea822703ea0b3ab04c0f5005d581e17b82fb036653f40945605a23a10642865185a30a4542176c6870c163f04176560384860c72176c2a105da089ab00c045013957fe15c82ceabfb0aa4afdc647041649daafcc6470ba957de07081d4abeb14ec1ce84b6aadb119cab65451a8a2173a97dc3f925f538fe233845f222d38560d88e3e9c27309c70982311bd50a2e14582871c2957ce2a39268ab3b1a542a28f72a03b1a6c80e86e2aabf14f4ace403d807a557aaf8c6151d0d57be13582a8abdb013425b55eb867a0acc1845395a72a0c72af4c6970d5d579e32285daa99f03cca674f778c9a1a647bb55e5973e281c2698b8c9ad701c40378d6aabc7065406b871a9f533c0c1978fa8abc3166c074859eabbf1a3429487f69def3bdc33252798066019a68cd279026e04c46944c23984604dc0988d1898472f940998c22abbb08b411482eb1f81576e0778122abb303bc0a442498cae092431455d788be14249214ce7835e0c540b04bf789e6057a5efcbdf17ee04c467355d5832a338aae9c4bd09c55746018806697bf04dc0998bde81fb03f409755cf80fe26b2ae6c2b30615572e0d8815cab9306d409655c780e201bc63255c59c360b5474647998f321c3aae1c6431929570653581c9132d4fee37385a4a14b035c8524ed79dae4feaadfca25043629aaadec5b10c1a175214dc1f30536089aaddc0f1204a04baadcd2eb008202cc7a655b7ab0a08b407e80c3025d56d622e836d07694a26326931510964a2442755b38a9256c60e481c5131d417e14c905f1e8155e631f9578ab5f0fe488e55ad854608b237ac6f5250547fe29291fea3bf13548ef547b89161344a3d55ab88be10029c0c3292701569ead389a709b62682ad4caab158613744d655a789c2137c55254bfa98a52faad2c55702921cc43f255a38c9a0d22ad0cb3d067a2c12acfc53b0879567678384b6ab370cb410982f6ab332024425559787fe1432acad315201246b2ac9c3250fed4c4e34483250a564c4a8f0c6890a560ca48f0518d884a4632ac8c6e709de1b0aac7cf8f09f123be26888ef0d653e1e34e8f871f41563631886269feb069403b80e91fe9562e0d2815cab13192415455878302057aac2cfc104554b6e96d83b5288e00b4175822aab07113c85b5581888612f485b557f88920d841d450e38816438aabec571032e4252abdc0f9260155e62d98628a56f14bc95b554f8b721812a73c69b1f0e4062a6fd0ad126d4fb6376821ca5e749b4a88528d9a42130c746527f8a461fda939c33511cd34ae69592731865469674c85df1d19463e1f58626a29f148c9795137a01e019a856c54910e93f662a488e69def463c3574e7780c2017c70d84c31c4539c660885df185925ce069835692df0acc19782d892d30af4899494d8a4e2f8a477c82511931f0c5f1487d8d4e496a10cc21912de018402f887d12e61a8c856487d90fa39c4477487d843225bc030805f0b72554a10cc8c912d225bc10c864b0c2225cc43e954f09b22532738c8c912d218cc10c864b0d2e39be8d286ae9cdb0cb489848c992de183c4b78e6d12e616c410c864b0c9e18fc8a788c89cdb16c4030805f29bd25be946821890ab18cc7e746638c0a091c9e7464f8c6e4fb2302c643226d086605f80af055a086402f80610c0a18444b9902110463c3cabc85b911de1a9c3054219815e02fc156885512de39dc73682191cde25cc30a86930b861abc4158823105e1bcc787878f0c9e018402e805b2666193498a8e791a3e30a4331819f0986113c09a94e69cdf018402e89370c9a39e493f8d1e9cdb25bc05780bf055a017c3268e148c9f39dc030805d00b6014410c8e6f1ce6307468a8e7907ae3bdc1e8864f1ce2369c73680d5032604c401a8fd89cdf39dc02e805b0bbe197c74286631a3e30a4367863507a203541ac8e6f02620d747714e7780c2017c7448e770bbe384aabcc2d1017e02f4030805d129a0d3419a92fd1cc2130c688557786420d4aaa7c633234a1acaa5ec397240d4c36194930ca64714dc99147ed8d321fb2929c44324a5443604a910ca3fb14dc8fe53b58a6652f29d4d3a927694c5e3249316a2eb19148ba52218c824882894c523225154b6299952ca5ff191caa7512d8a5e44b293dc0f125fd46be01691ae97f31a2c5fc4ff180aa3fc221bc05524f510d621b86d9086955d601a8066a22704c49298f63103e003c0029112a7631a2c9d848d38af6234c37155738d161fdaab8c51d0dd555be0ff85cea287450c357556d853246d2ab5c1c50a4a15f2ab4c5471f414fd603b807527e9559e19993f0aacb01d403d843aaac701dc03d8512aac30ba4343555f81b2026a8c9c51b232552e634894b8aabb17ec343555b891a129aaacc5430b3d555e19989aeaaab06dc1a555538d4e181aaa8d155035206bc0c6554f8b6e08142ea53298166) (ReplayFast.packedGroup 6 0x54b4a83812f04760cf418885fb098a0b5416981e525961d4c1b183ab0b5e1e72262c4f11392046c68343118a8608ec36e8e3f067a17bca9686a70cfa541c097811f09a219fca0886a309e2272408d8d4e847717bc299867d0a1e050c08f867f1c7e0454a088c15047619ec18884c49b03046c4e444c5a6722c5c29384c4862313447e4864b0d6620943bd82b3062208e4abc4c15967a5b1c4fe45ef823e0454353867f0bde2e0c5d0938d0a9e1acc37c8d812b4117be71f948f0476047c35185ef1f9a4e922f7c67b098b23bc1bc96bc847738fc08f81150bde131481088250ef619fc33e823b209214cca08860f167a45ec55f44c589e6157426245ef89a2183c5c144c5a042208c787854f1f6649a424887cd0cfe19f42f285ef0d1e17747bf8e37098a131c98583dd08a20b541e88e2f182a365c7195049822a183c5d04fcd8c8a5b0271bc4910a9e1be426382d51c6d36065c1948d174108ee81088231e1e047c08a8e3f0d464bf42a7823b16f62cf459a86470a6642325bdc82f0fcb1e3c81b423b8cfe19f42f2954e823f045471f8b95066a4084417878f06a640dc1938b2d218e2aba08ec63f049a486486b41158d1e47a471f81670d121a3c3bd87c32d7e2dec7e682b3067a0454268848b0d66360437c8fc90ea6208c08f811d0a9e16b43b782d9051e08ec368966a847757ac80b823b0e6a052208ace3f1f9a5afc5bd877b28ee045208bc0ef2091045671f833d0566059c347947913da1acc6c086f91f92208c08b811508a6155c3b795a50fca0b64188900503c7078c143823aa8ef1f0c28d848d28f2128a7e6ce3f2d7e2dec3e1867f0cfa3f34a3b94230cfe19f4a0896bb162d51dea088b2c9f9b51e433f9477155e3f345965477a8f21acc71f867f28ee153c55b8fcd166951de24588230f9a1a3c33f84c7023627d44e4851b061d2dee3478b732d962dec4f184d91e1a51dc7bf56cb96e619fc33e94112d932c8c4f196c7867a5436159811b09b23602a47cb7316f6523c34786b310461f347bf89e2a2f7543419e814322f61be2b5fce3f2d734084417878f292f0cd4a8b4e3f8d4e2bd481088250f865afc582810d15da38fca11c4d12d714d7e1bc956e9c7f1a9c57096bf160a38fc53e9021104a5aeca4b96b69c7f1a9cb5f8b05204220943ed87c315ea043457684d12d722b843538aed0c8638fc9af942315f94d7e32186a715ea2bb42458e3f26be44327e6d54f048e192c7e68316ad8b5854b61c64b0cbd5b063748f30ad7f408441287c30d4e2bd433d93390c1e2b84b5f810d15d94d7e57e949707d64d7ab5fc48b09a2149c250837906fa2c14b5ec63f0ba55aee3208e3f8cfa56bc8b7814f1c7d5ae6245837d0a4e1282a08d15d28224ed271fce3f0ac9504670a9410ad6f0c9c9d856b58c86091c31656b387f243729e4c20327915ac604b80df1ef15abe36b86d5086610ec06f8096a9831a34a6054e98c9253a2b56d42b0dbd5aae341867b05ed068e22281a30f4d561e0799586aaaf0cd4aab4e419c82094c6f550e981ae43a2b54c65908c218b2b53c07501225522b52c3f32d47190488b56a183d63df2931c26705511406280815e9fe749947f947159f8208a2021c0431e9910de1499262801b110c0c98133097a10dc0068714886f04cc0c984bd086d42662219098ad3f16cc2ec569d8c860a0a80ac0eb20295a6e3a386ff2d3117fe2fb85ff0d0d3d960938f652afd55762fa955ca02b0a6480a569981a648ee09b8066886f10dc1d446ed8dda48ea7d4c3211f515a5e2dc86230c055a562829176a0f711941da472381ce41ea005c44106be0fba004c00900161c8aa7dc0fb29f554763dd87b70e425472b49c05b01c603227bec36b1ef95a4605980b50cb120fe139883e8bcb17a42f2568f859e5a360258110ad1726a4b44c63d13b15a1e31c899ead0b137c2708b82ad070ccc5925681866a0ccc56a567f866a0ccc56b4bfd9b722ff409a8ceeab5333ec1298c52ab4f569cad455078a66541ab3ec53f08652066066881883f7471c0fd8280a5370ca4292929a8e2b1c5421b967b801e0ea26f9cdf31c4a08c461a5679863a06bc18b56778c7a1fdab3ac333066a2b4ab39c0ff02b9098e31e8262ace305b490b535383924d4c2be566f8a5214ac5a7566d8666582ab35c48b09a2128a4adc6450a760e74ab2492592b6249428c892092b71474291895aacd31b4cb33c78f2a21599603a80790ebd598e36b93f4acc301d403c86d50501597e0e4920eacbb1b5485e56478a4e1474b23565b8a5a1b6ab2cc6432175595e7c784fca49301ec03c9248acab18ccb17897caca718dc8d356519b6204c469048df8666237ab25c0b9016e592ab27c49109f159360e293e8a18b01e403b90c497b3305c5ec82531811591eb238948ac9742741a548df866a237a8fbc0bb017201ec03c91f6ac9305a40e6509d80f201dc84e5647a3b2259a8b4c64522d1591632285d2ac87590c51a8521145d590e29285291645572e0158499223a572c286564184d20a5c18e81af019158fe292852114a158f6b1e851f0a3628bab1eca330a522c82b1dd63b166a1494519563b8a3e146451a563989260e2c3e785932a1558de017815b280958d61f885590a1958ce291852b146958c62d9802b048e0b1430290af063a11840ad8400ac5f01e403d90aeac5b))) (q (ReplayFast.packedGroup 6 0x5cceb998b6d0c7a2b1ab99c63b0c722a7ab98c63510395cbe1fc96a2abeb57d4340917483fb09142e081fcae5b1a2c3199592ae570cbc86d94d89f1f3e3c27d57298c665b6a7dcc32f1f715c9e2388664ae4b0e4c86b572389b619e293bc60f24ed40b6199902cae431e3c1a9571f88c21002b8ec1c106a940b61aa902d20415c6e32b9116ab1f14a40a2848d2b1d5c66b8c8746ab1f563cae64fa5866a3e92839c33320e55c6639095daae2f57840e9859eaab306ecaac53838a4a4e0ab8ac333103a402c80686712a655c4e58b852514595c46156827aae1f07149c0570d83925442b21c3332c8547fe0e291feadaf5b5c359570b8c662762146c28d0512381a16fc2df068d5c2619986f8ab171064ac5859c82bb0574289570781fe058ab82c33d1f4159260c89648ae0718dc32f53a78c724e9aad0c1c92b41514e01a9452801b035c00653a38d364e8aae5c3f52b953dde3198f76a1cf06ac8734bed88922fb2005c405001558d622190b6ac3f19247cb4fa384da3e8aae8c463237d434e07590d2ab8f14b4b1a506780ea419a124c5bd0491560e06695d0a31b11548c654fd8972560a991c6e726454516297914481b7061c06d52bf82f64afa86bc63f21ad521603695c682cb06b40b251af81be587a013c027235d0b0616094fca8ab0c9ca2a46618c6e198298fc6a3263d3dfe34d8f7ea7ff52149ff53af8a5a4ebaa99c3212a65542e298950aa297148c8a554638ad2518aa09c53128254f7615f93dcae0315bc7484de38c4e18b42328de2ac93033cb2455db8332576a7f8c22b04520b441428ff08897112c20285732566529c41456ff862a03cca915159835e4562280c1b101e6060c2805031826640c2967c67d259d5bf629a84eb0dce166ab7dc5370c8a11fc1c98432a3270f6c1ea8d46a30b0a8411648378a460df426d9184881320dc8c987e1081213daad0d511205a5682b7cc3eb2cf94a6e0e2929a91a7152446956e98d164672998c32f2dd149562a496d4a047408c94142a38d464cc492a927705464baab7bc3e906ca0f9ab7ac4ed23455bce0588564ade337243608db6adab0714b6a56efa38e0c5a67bc1c909ba33dab76c22303f9466e97e919b10955bae326885526655ba61598f94a2bf1a348af526d8d360ccc81b926d0dc5483690686aca84f147c0a29426adcf065c3ae56e58c9a41aab71c1c12a214e9e29393a69b2f1a346cb544f8b52513ab70c32b2dbf18dc37556dd86523cdab6dc3290dd548ce9199510a5e314a4978966aadb3070478696d7a05a5442b6ad2fd24da4e02b69c4931eb3012c7ac5651aca230aab68cdbf1a5e04c461b56cf832e065437c4f21865601fc2958f2104c958161fc960509360444026804524415b3631686272b330a7c32c45fb8c9a17ea3aec0710eb95186a308e928bc3193498a95990bc13e062a48f80ad9709340fe471585f20bec1508714ad93364c681813118215a7e14d912f063a0a840d7834ca2730c048774fb5828a0c940e0832f1f6a44e4ae65321859e19fc36347fda6421ff21c7c38f2d3d5afe31f8495092e3cd4257969eaccf16a48245621acce5882b5dc6411e615886b1086130c222a9c55486990c9a21549d18aa0ad631494507569b8c7e5a7a3a9c2b30ea5599e26784dd134558862b495a68f3300e41c08799010556b62d3866d23ea18a2ad4d6b30d0256ba09fc05500a604faad2c33327961acc37c882f0ada599aad0c4e10d655536b558602aa0f135494154bd86664062889c4432225524e0c981cca91f16ccb5986452d3e4884023826d2d6152362f695aca9170e4caf35479864e0c84505415d82ba058c0d8850c9a7b316469e4d09ab523422a3bc01900520442868c0b321a151760848103256920ce227857109720ea4b1084e2881310142048832a8a75a6cabe53a5808a06329c6c2b52a86524a9bfd14904160c42985c0f302bd4b2e022937ea57f03cc0d2815e81b7036c04cc045013110be21786c4a4af126c24c8f34a48b53d4343523596c618f455e51c58a32151c8e284f8a42318b414084612489480e3209202a3d300b4127829f255d45ee2e096b29b2336245fd82311b2138e601480170421381631b864d257e4b7a6ccd45d0b91363e32182470501313e6278d8f1c0a15cc6ff4c4fa2f6313c1188d990ae638e2627cc070ae6313a8bdd2571c6941261be92a68baf16c430785d69e4f1b5c21e4e4183820d543c78e3f8a561b4a71bc1c124691d6e100863b0b923c9c403878f0eb640e409b82369c67514c32f4e2f86520c845194d978a52457a6a7d4450cbd2dce5618471153d1bbe3778d4f09be13845b94ca59c8232926a7c6ef1a9e2e626c0c47f1e91353e37784dd16f12e465c885491745277e4ef8a0113d2133c4f94d19857a55324efc9df28f2278a4efc4db13bd341e4e889d709b62772626d4f10c5131260618228982b312462686dd18752ff692682f88bf718cc2d4865d2422171a2f7c05f2d4116be2319100898b34645fe4363857a5042188c6470bb10b4e31f94bc8477192cabc41e58922522a08fc6410c4d04560868e3f0cfe19f408f85ef28225b2433e867f1c7e047c2f794110d1e134424586b310463c3c3e681151f42131c19e8d80822b047c26886b310461f34412848b0cfa19fc3538e3f022a17bca0886890d461a3c2ee85430aa6) (q (ReplayFast.packedGroup 6 0x22c602e805b098a133402f96c905ea594447c82d502760d44375472b8e4e23d405f80bd00ba016c8778f6111f20d1448a832f2ca109e603e863103fe09e446a832704c91c9e47a88b112aa23d444988b1128a06ec02f805d0e4e046c47c82f510fa0cb44bf872b0f92475c368883a8e57213498a472789a606ec09d87270e561f0c3c691d70da20d62458c8b105a202f405781d302f606ec44980bf069a4b34742811b1262241c26f96d6916302f405781d302f6061c0ed81bb112623d402f805d11620bd492d82b510fa43bc196868f29a622ec26f84d9126122ee3568825105e1f0c3c7835523521b3c36888bb2cd645f445f48bb83fe250445d939d041624ea458cd6b11ce238c4df86ad0916209441787c30f1e59ac252852706f22384179903911613a1602e83351a41224e05e80af112604340e9489391ea030405e805d00b6131492f84e9021a08640e48cef1126255426185651a55224e02e8219039233bc02d84c5099a497c02f96c901823a1444982f524b60cb434786ad220220bc695878f09860d5419488a0912735ac356882d0fea239c44984c31f753a1608d82d511420ca498c4e798bbe3f226fac34d066a594249bc05d126e348425e8e9291eb445447a4def9bea37ba49bc06100be01748c948f5926e184405f80c10cb202bc1568e7911ea193472e4e79817e02f41a680af055a0cd47274d1f9a3e39e425e8e84926f02fc05e80af00be017402d834d1e8e086449b8fd9215a076c0e496c92ca20b546775193ab8a34ca7fdd611225d37d62ef8df49fe314d49774f858a6a166a7b7c51f2b253bc6901868122dd3b9e2688be29dcb017c02e8303056a585a770c4231a6d3b46342835b1d9f093418e4e75848e45f418d8683057a06dc730c8390c09360e2498f0a9ad71a5434b88e69a8b376c3608de69a870e4cb2248f78c260e5c27686c30daa1b5c47b4d418cf619f42768f6e9a7b29842a78a589a332ea42a38bae98db374c2bc8ef082031424080450580da01cc63643ad80de3fea090c50508be546a080cd19062e3f12020c14528d9009e16695b900823d3405991c30d4e0394056907702023f1c013811303d6016c09083c90c22179c2f682cb05f20eac1768f07075a33ce38b859c875b17dc72b412180823d34072810102420eb41ef410180820484adc8f4d0166470c16582cd20ee1a9c013811305f233cc83c902500d2040413f961122a9040602081212b723d3405991c307ba0b2c16686a7004e044c17c8cf320f21b5413786c502020c747e54cf38c7e481a62cc68b0d1a2e2a4efce67097a3982377c6352c1517de37789de8beb12f425d8e748847108c26184bb1d9d108e76884bd1db5108621084228b4312e469143ab8d0e0d6e24d8499005d009eba195b900823d3405991c30d4e01a483b8121004e184415a830105f21b147e586d5240e4ebc83c42f186e6550a013c2cd004d021e62c8d3d05e2316a013d5b900823d3405991c30d4e177407280cb016a02c4056806920ee3d3c09081eb00b60eac08083dd0792183c2f385ed20f2094415a82f901e60bb40178f0706b6009c24c837302ce464cb7f827f0daa31542b39227010d0406adc82b52b7201047a680b323861a9c056805b05f2040407992b4820301047a695b90166470c35380e5016a02c40568f4f024207ac02d868702023c1cb0483b109320dcc1ef86012dfe3f1438b84f12cba16821d5d5b900823d3405991c30d4e039405680691e9e04840f5805b075617b42fe85f507be0ad4aae8f0701ea04447c284f087570eb4adc80411e9a02cc8e186a70bba039406580691e9e048402d973920f2094415a85f706b616ecaa180270c0212541b981671a8e06341ee853918aa021e0438c591a7a0bc62088d42810f021c6688d4505e20eaa668c6ef1a0d0eae384870f1ffa1efc1d584771a8215e467945f7ab7201047a680b323861a9c05681eb0b7258221d6d5b900823d3405991c30d4e02b40f585f707625822179c6491b0104861ea812085e3110c22384411dc104861e983bd079e5d0417882f3075a04847768ee5097a03cc6c3806919a205a4081898e875b04cca94412185e603cc076974105e2064cadc82d107a60ef409087210e8e0eb47738d830af259240348cc2875b03b40c982d102421c943d280d701e607ac2218d6b0bba0eb425e90771d0535ae8e38d6b1fe10bceadc80411e9a07ac02d80ad01665d14b9f42f1ab72016cba3880d01e20bc417980ad2d415d1e1668d2cae8b1a9c8e1574381e2409409457419f8e41dc6d7573f85963df2b92c6132e495cf62d281ab0b355cee2d9971b2d995bce2578f549aa75ad4230860499d702d4b794cdf99be06440cc8cea99bf354c66f55d58c861704122862899bb33740cc8193033e356266eccdd0322066c6784cddabaa33729d7c2470ebd16869d785a0ae73183c9635119ac6a446404252f580f24bd2b9bc4bb2bb5507e7bc941f22dd3726b9b8dc90ade503ab04c05b007e5822b9bc571281d274629589d0a70b4e14294852714915c1e1fe9706937f5cdcb9c89bf09a226d2b9cc4d309be2beab9bc9b315d213645795561a9e65582b83c52d0ab21442b39d6732e0e02f429895cb29e93246038806d192141a65f690692afd4df6293837d26fa412241dc83b26295cd625c84bb1a654aa621c92a90865) (ReplayFast.packedGroup 6 0x4c0aa915d02123b42441c53107f25acc673851090fb004c1ad9597005d21de34388758026423a431c10910c521c681c94452e0521b611c823a90cf19047cb486380264be48ae824306b5217e0d2817b03a5216e1c5877690b3130c88c485380260424a7b48518026190c9d782472d6a18ac3419679202920de073930e8f47088ca5a472ba9f604a2376c35d07011296245915e817f082c3239204817b3aac71085df1d8902be31c957080c315cc658405f8ffe55ba02dc69d067a2442028c325284d0086192958e803f190c314401d89a62f8a009c01d00a20084360805b1dca0cb42ee830305a202fc057806100be004c00f80bd07a2183c4bc82ad094a2354108951728aa08043c38ddf1bc237543b29099295e1bb43d144a580a2007401086c1017a016c30789790c660c0c353806100be12943c586f30cbe192c2dc860a894b014400e80210d8202f402d80bf015e0ab4772832d06a60c8416692ab122902f602d85b90042016c028801d0d823b9419683030d4e018402f8f1480bb082cb4d405b803a0b34028801d00420f44360969b0c29008600e82cd0042493c93284a4804302fc010872b1e86129405f80211e86017402d8be5017e00847a1805f00b6303c05f8021017a1cac7a180af03a6061c0bd8051003a018402d8c1d17e212f441b82d104360c0c3088950906f03bc0cc805b00c230740938f650e3e1c9460f90050f4a46ec614862317b2078c60b472b859a0072010c01d059a4994010805f00ba016c393cc231b211bd65fd8ced026a36aa252c02100be129409a8de70462383a252c05f00ba33ec153c2311a0108665ec8ca1026a3422028c01d00be016c05f80af055a0b3470940218042190c10c8051110602fc057806100be017402d8013003e217c15382110402384c6a28cfb24fa3782010c219094a007410c887500c2017c02e94a500424994705830124cd008610c84ef10ea018402e9265004217d674085f51a35008610c805109de464479c85370a6a008210cc219003a222c0288883204220943ff832d06663b944338887225e4b7c123885e8433222c810882f0f1e41aca8b864b10be4a2481b88872a9e219a028c0510432007402f805d094a222c18182b510ea42b4a8384d523be5c24416832d10ce1fd417f92cd2ad619f40a1885b224a0d8c43b44a5a9be0862028c01d094a02fc05782ad00be016c1668e130c1e221c0288874894b007426684ef09d221d444588710d2a122c35688250f860b3425283792d351a8611c880e8aab0adc8ab455389e61002263c4df09510bd62118d38850f13548114279812a192414141dda5320d5a0e5cfdd2bb506fe31c88368183134437a85291dcd014606080bf00c2017432686591a3d007647a806100b60074028888b10e21a240df84e910ea1a540e583e1225a11fc43b886d0d5e18d428e88272db6043442d41cb91ea0074445805110e20de41cb8391110621b49bb8887003a014443881bf10ea13a402f805d04f2218c9cd94d2837f00740288871021a23d400e888b043221d4a83882d0fea135434a885b038a072cab54051803a23d4445801d00be01740df8051065a0bd419a886280a321d42689283105e1e3c028885b06520d4a028c87509a24a0c417878f10463c3c0ee885100be01740288167098e3ecc7e482870aaa154c4b98fdf051e1a82263c5430df107762689283104a20bc3e1878f1f5a59aa0dfc01d037e017402f82f5065a477c43a41cb80c207746da805d19de130c4508329208506fe0df84db0ad2007405e80af00be01740ed886319de364c78482d5098e20ba0dfc72709b600740e581bf10c63c2441288230f863c3c3b7801d10c6148405f80bd00c2016c2518677069a4bf49a2854b066a3db4615828f0e223a32393c4db0a424a0c24591ca8d4339dc681441b832e0732143c06100ba016c5f384c3185909e605f80bd05a20cd41a68936803b02fc05e805f00ba016c4498727098a5b2492f84cd04f200741438df511c50a1e02f805d05ea21f41968e7912810076393805b00ba0a1c13c801d1126004c08884c5099a1be402f805d065a0bd420d9709066a236c475858d856e5242143c27900ba016c39384c5099a224c47a84f10b1a1a846b586ad104a1f0c35892812ca249642b49273066a59ac4298527050d163602e805b0e4e131444988f509e2163405f83d7015e43fc72d46a18a8609e400e889300261c9c088925f00ba017c02d96c901820bd4967925b10fa534c347909f22ba1ac4b6885df12c109e6393805d00b6131444988f504f213c2263c78f06ad09e639388f51126251442c801d0026044402e805b098a15a429c895504f2146c293892b08fe49641438d2b0b062112143d25f0886017402f805b2d920144261855517ce33bc06984770f721edc3d487a717da194c1438d252da2188c685427991ea017402d8727098a255492f80bf015e09e42c18d2b09860ab468742799126007400981110a721b6c31888f511262514393895523ae1f2c39687c11e1e1f1c3b487c5003a004c08885390e561a3413c818d11620cb426388f910fa4c544bf44c7865a23d444989450e4e475c3e5872d0f821f34245868d10b20074009811102ce017402d84c5099a497c02f96c900a20b44350811b069e2f9c09d8c55098e342cb2980d3037a00c4040844f2401))))) (q (q (q (ReplayFast.packedGroup 6 0x40e2a4acb210a322c8a9ddd3bb0a425252b2ed45b170559161c39226ac8312dcb1fc495244d52761908329146d4e2e9c58686a937526ca4e552782aa455a157c273055d175e10785d6aa43549c2959520ac6f149c4c55619ac3214842948a6aac332e142928a52ab3b1464521539bab3a59bc9cd561795c614ac51356098d2a1a5c57b4db7866a26ea6d9cd21026a30aa42ccdbb1b6e31f46d98db510b233baae6c1af107157161c8843ca6af44bcb3c834ca5eb4d5c97a55c182a200baadcd2cd225e55860a6824b019105660ac95610a221a1470a556182b2144a9d5ce1522ad2a3e1938321151d4cb69d58b4d0a3a2df2981cb250a4e2c62977d56126052e465c88547265946d68da92ef16c94c0e9818a50ab3b59bc5295597ab2e28641928a8eab2f0cac1918a38ab1f0ca41938a18aadf2c1c26d8af0a68f5a149a3556daada2b842938aecaadb148c2908adaaad70b3c0848bf0aab30c9c1908a74a73f5564292852b15c128869cf8aed0a4a2882ab0c5290a4e2912aafc2cf1c725a32aacca1f0a462892aa9d55315b614ac51055538a52149c50f5193ac7e464c5c1554d89d2468aaa4c1c52071550e537852b16d54f3629593cca70f4e1c13e553d8c9657caa79c5b129e554a6295851f15bd549e531851d1489548628f8b5eaa0f1a4437055058a5a05729cfc529273d540e1ad8157223953ee19083271519176e323820b0bb5518e74f859ca773518c9dc851b156d53e61c696448453471c11454f781ea0442a7ac08d087153ce1ce9644a9db18dc31a8a9ca9cf0d6c286524f8daa493a9bfd37f16ce149c5c254df9f8e16942428834a9a75aa4abc54b5865a545aa02c5b528091c5638a9644a8bb031c1da47158cf61a0c340871501e204a406181b328b908a6114829504f9527e05980c7090d51e628f852b16c131368e38c4ca8bb16dc11496aaa88b2c7c26a8b22a84f56d421a540dab8207040e289fea0b706bc82d5387a70e09faa02c5b7244d4fe6a098564a42b4854b0c8b74a7a30c9c1948a16a79f4f3c5bb84d913cd4f3e26f84d113e14e6e2938a46a71b14642908b7ea6ff14842918b4ea68f27f426d89e4a6330e1c5fd527f8c7249fa987c02d00360842981c52b16994bd69e88ba0a5df149c5c152cf892614bc0ae80f30a2528c61948a30a56b124c343529992623492940c399007e0fa2464c8c9108d17fe1d8849d0bfd49f61a08343019149ce1938a8aa4cf49349665227821e489a932c56524bf06c42894d279462153c5194c2f9a4e04c46174bfd857a2ff418c525b8a922ac292cc32928f1495e28d85211669493e36c85a49ee71a4428c85471ee547fe19491fea48f06dc06444cb81e6058a089c3a50226132a922c54f180948b61c284329e4318f47905227820e00ba6cbc48b1b2d489629685a50b3e156c49b52198a3e010290ac4d909a22792900c5290a36298a8fdc6a7052e0a64aa651d5857a0c6492682fea397088caa951bb8b7234928dac5230a422d328d4c35b1bc10bee07882faa33318dcb364805838a20128c9d63f0a5229a28b4c3292bbd45760a1946ca2b303cc08851519262216a8a4c3f72d5d450619695aca24b10346a5511f87fe5ad288cc64b2a4d445615b810922fa054447c50b18dd25aea856c155056e163443181b722ad423e41e9559201541d629b85a4a0470c8c9d8501587fe189a802c0950a7e06327c3c11b05660cf47c38f949feb0cf4787900d1fea3e827fbc11b29cd3e1e3b88f870ef63fd62a195cd02864ada7eec63323dd3f6e1818e969fb3195432b80c89f771954923845d222d3eb669b8c3b0262370a7cbc63b285d0a1e2a18286900b135440247d98fb213f2758c6d905053a7e05a80c503a532a674f8eb1080e10146544eb19d3a10446554e9f995a3ac42058e9e9efb46642d24f65a95a351a6d5cc231b553cd623591629e2f1464ace4f1584fa41141404f098552396a768c2011df24b7a009c0131da13c1e00992f48757004c1d5435b80260d6a773c0132ac1378e0098de29dcb004cb5f4eab8026456208ec01302393a1600992569cf3004c9bf4e77802648b2720c0132569382e009945c9beb004c9224de180264e326efc0132d4d37560098ff69ad7004c7be4d4580265902692c0132a05347e00996369a37004c8a44d0b8026557a680c013281933b60098ff499cf004cab64cb180265522614c01329f1307e0099520982f004ca9e4c0f802654125fdc01329d92fc600994f497cf004ca4f4be3802653ca5ecc013260526fe009934692ff004c9fc4979802645a24b9c01324312586009922492ab004c8da49518026447a4a2c0132281250600990749277004c79a40c98026032249bc0131e2d00be009802e9263004c783492b865224560e08358920f0ca472048f990ea1812402c54520451f2640287c9003923d61008efa82c3058428848eb888a11da0dfc52706fa06fc336866f23f64a9a473d3a722a11cee26f873a91c71904470c769100618cc40785c90472169c31448db8c920254140473ba74e1cea46ac247279e5ad245fc625063922ee12683168637124c0aa91d51176187c18d409d813a4854023969a9177004c2968155276a49841ff858b274a5012458d52b1fb5228644583152b5d224e2338564911719041fc96b30c5616e48584883a2de4bec3408882910f) (ReplayFast.packedGroup 6 0x2e8e5d1851b17090e2e84e810f244e19041c5583d838205cac1dc1c114295c763c7971cb07318e436958378c7218ec54c58358472050cad45833838207245365831864e2aaac17c8752569567e1c8959eb05b26642928a00b057149cb055829864e5c0c81b94730c9a2b5ac13d5df0f0d3dd67ba9702b04b19349cd58238a8660863258ef0a67f0df499f9048a75705549d58886b03f013402297e2b03b0c9c40b45019c2a14048ab4bff8a5601fc9744be997fe04dc0998be897ff2ffc09a8cf0b03716e489f8f2b0c0560661bc80c0b02f2d6c2938b78b02b1ba44a2818ca69b190429f80b101163e0c21c83f92699030683997e9209e0304a7258138be6445ac08c1311a75603e2a18886a10341cc28f83352101603631b8633158d5f56bea8998b01714ec42257b1864e5ec2c04c4850b49601e1e685a4b00b5cf40e985a4b007043cbed46178b82185a4d4c6370c6626a2c00c5b92e3646c431657ff866a0ccc565461790ea185c03c8d4c9ebf43cc7af944698bb3174bfec35b0a1d5fee3268a06aff30e1432083f708fe59f2bfbc321139d5fd60aa853309320ffc2895359818e4d62bd8c321152116ee2dd97b10c015fce33e867b06ed5f2e2df91e9a3d25f2230bc8750c42185c05c97caafe316a42e557ef864e0ca450d4b4d969a18e431d8a92afdb0ffc1bb57eb86da0ebcb66562bac5609f25a6caa70c7a2d32bcfd79f1702147c52a550580565412bf4c333066a2b32bf3c6d70d8d4de62969378afcb281caca8a049b6736cc74957e388fe19047a456898c765a22bf0c68b0d1a27925e0c1d717815f7e4d089a7115a268a5e0c68b23f62f02beec6350c662db2bedc9312d4d5f6619a939eafaf02cc04b57d5838a280256ec33515b95f4e37386c6ae1718d4b855553866a554a8a4c52516b9432615b8bf123d25f4a7adc68b1eb50e2e1c59149219121066b3884106314b3e1ff92ceafa71a0cbe48bf0afa3572c29891e5005d5f3e1279266aa0b0ffca8257cd88ba18ba1d9c0c9126e0ecc1f349e193c214a428d8990af9716fc6a68f5f0cb15f261fb90dcaa27544c2874d2d986a36f40988d2caf8f0ecc2dc9176af8b18dc31a863315355f0e26c84e116a95f06ab597bf8406214abdec2bb025d5eee1fb90ae9aa3270c0e18a2e981b30341188d50af73086c4cb57b7a4865b32bdac22d1c2538b61008f209bf737ec7168231187d5ece4f9854f13f55ec633e8376af5f388409a8d02af5b4ae46a65267ad5218a2808d01124cd383e6a68f412d5216fc7af4de78a865baa6a6c6290c5601ec43a4c4b9b9e312c0988d4c9b1b383c6c68de6af570134a7b42539bae321c1298e06af5300ac00d8110a7170b249c557a7a13a0adc1d55053a0a60752bd2c4590b3d5e8e5ce854f17515e862618eaeaf3f14a428d8a66af3b03a4243579b859e012c7a551958c9a3b2a85fd195041642faa2bd4570281468629991a096a72d4c28f8a3eaf3351e452357978a4614742958a60af2b283c2958a92af2725149d25791af2214ac28e8a12af23283428f8a96af1f5e3c295851d14655e3e58a851f145928de58c852b146d48069008b7d0a3e2942bc6d1d91156147c4af578b8a3e1474521578994d6147c5d157879ee23904692534988fe4d22a94d529143e14745115785ab6a10cabc1ca790a4229f2bc0ca250a3e2bf2bbfc07923a301d48e8577d82b60c72b2ec7ff0f86171c33984a691cf13444735273864249caa2dd65d28b6146c5d04925a3b22492bbdcba10a3e29a2bbcc52715315dde06a8066aeeb148c588439b841647b48ca82cf07120e6c5f85773ab6a0f82bb8c2c3048653e618e9679261525e6a7c893b12f13f9628481b11fc95dbe4b98310aedb0ca41938984aed71aaca555769864e28524c7c99309aa263abb3c39726c55d963559474aec720bc3c79472aa170cbc1a9438d8c8a0e34a85576197e20b3a0dec1bd06ad5d7e10394aaaebb09e441b88da9c6f0ca471b575b9a8e307ca7457598a4a4f2ababc321064e2a12614d1ed0c8e30a2baac089019158de2949636aea70ca41938a0e98530424614575186520c8450e574d86520c9c5045405838a07044eb5175a2ea256ca02559dab3a29029b1c107021e39e28fdd3632e99438e06690e2852b0a548fd5115a13a4452443cc5d110d218e62e8862837f136c0df4009814e0022b4ac45f2d2958e629696389e2f135478b50b981ae42e2889c0d3222525e6a7c89788f4716f43d156f38c6618226a0c6131a810da61b496f2ab9714c4ae550e781d2439aa7cc5b529f11416037850498b31a2462c5211a42218a2b02c5312c09366631d8d98ad1f0ad4b47551d80aa54726a2c0751a89438e01c90e285471834151411d80f20472004c0a5001143a60cb90e8ad2b0dccb4a56398daa58e268fd4011a3d58b6321962cabcb4f3caf250b9888642e2a66c643299939e68f68e789a035004680574f981e55aaba6c995039229a285fc04d217d28c61908a30ae970c9c190899cae930c9c1908a86ae8f0c9c553574586520c844c45741864e0ca4506573fae7e134426f89c4ae7f270c26c8b1eae730ca41908a2cadff0e146c053e1826249729ead3e127a95b6e1b596bf809a0e8ab57c3351d2d5a9eb2291eaad433a7c841568d8a321494531568595de1484582566f8572489ab35cf050aee)) (q (ReplayFast.packedGroup 6 0x18e477b840d235528beb1b852b0a4e28bcc3acb7b20415c763259614943b2874b8e984fae826164b9c571d943a1aacb8e947506520c8434b9259113241cc810906b1046192c78795d5309e258cb1f98752d4e28d2c3ad2592baa0ca419088992ad24b3c717544f8c9a513ac27c8e714615c76ba698592ea1287650e984f0d56287c8109475105e5ffcb8e89b0b0af13cc79f4a1dac6e14ac50e984f8d2e5d8ebb186ae943b1aac8109475105e1f9450e580784723c02b1bc63923dd2896512832515a52d965b2863d157d2746b1b89d113195f264c2852b133d5e56bca85270a52283218dc31b25d93fee1058ffaad971704b654c5d8a663172aced7972b39540e00b9502ae7718fcb9d5673856e59ca15fc5bd057d5e2e28c978a9853082c61456958d025a526a0c5bf2f91216e24a885a91ef350447b490580ee01e418e89048e2b0e7438a571586425c52856d09d2159365e2698d968fb3147c3ec55a586425692a81c0b72a0521f6b43887c9143228444143ad83320eb2b9dc0c72e7559ce03b967291a71a6c469558b81e6562a6e4c5431b91351606e8d44af6f28dc8f18ad4a5a75ad46a984009eff38542b24b35966a61f45698f7f139119b6336902880270adc0848155002621da683c6ab09be341a3ccd3e515291d8620680d50f3108f6810882b0eb220943b2864f25a63bec11b86510ca608f441487bf0ec15a2e1be85cead1346148974a8d94fe568c546568780ee01ec28854e7ad165a24b434857983e539a114c85704515e96bd285a4aecb192c8c756ed8242189ab16c22305fd57e62749886857f0afcb76421f843e499aa92c3d1300d534e19e956894ef18dc31a8a76a83b183ca0e53cf8c6a18dc54c521186562a620b0c3f9240614c4b5a96cd08ce03140b051ed848e4842024d62d0092363a85fc52b08393c56c2b9528982b0fe490196cd2d22116c9544857a38e087c78a42b98572215c8f683118b6a0c440818c1512e535462da931c982b0914a664857ad360ae40268857056e5d9c8ac917c90af16cc15c95f90c1e0ae4bb386910d5e208c78788572e7e53549e748578d560ae4bb390bf23da013408880f7073657e41c48ee70c8e4c74b15824107a203c434886af105e1e3c41287c3238e45641ea837930ea20dc82f82ad016a5edc42b8543299e62a460a8517181a12a4ba28d5090af5d9c34886af104a1f0c42b98250952258c8f797670c6a4cec5a742b9ad361aac15c94d32a4a42742da82b729561a9c1b5885304465b2aa92c2b929a6040c7b0909d0b6a0adca9294212d9625caa92d76529a7534c2ebc60f25a916d62da85b710a50ae6a9285b105721a9cc5685d6aa4b62b415c94d32d363d8415a9524a843471ca1054d3ad3662b4c2782b90b664b5431f83d107aa0aa46c691c7189a087ca694d518d22410c81b8d511645549602698a122b25492c56c3972d3562aec5595172f2162ae199978e85731aacb1782b88baf175ca7b58a98a5a143a9f2c4d727c90aee5a8807f15550ae6a5582bb057225ccb4d5713af8a47bab19d6332e25552e31b8635150937b6aa58decb14f040c15a820310a635ac178910ca3a301e49fa86d923a150e60589438a68302249a058a59e9a384a906c695241959968008e12817302b405c82ad2cc9628e7e383e6b14316ccbd5969aae2301e403a80ad01725c42c4fc64310ea01e4b155879ac5e24ecb4d531d8c8a4c72a01d87928056276034907704fd626ea4f90ecaabb5574a784c1da52230729c1c329270562660239220a8970c9ca255897ab6a41ec3155895856e53e2bafc2b92ebd624e291852115250abe02382aeb12318d45b2588f8c6e18d45494fb986423ee2c46c68d2ca51a4e9e586932051620e35889ba8def1a5c15986f69493620c533851d1491620e295851f16c5292ec418a4b09222932c45c60f2bf562268ec9645225961f6596832514b15f1e1008f5aabff0ec4be350bf860642fa4c7c22b25b257fa270c98f09c261f2c43c9370b494dd69ba8b8ab10b1a043135883891a122c52b588187265a6ac3fc2cf0406489ac3ec4d914b12016b468b05144e2bfc4028af6b0f756d41ef5879b0f2138426a89a2b0f3269c26c8aaeb0ef2ebc0e28a70b0133f1cc048f4cb0eb5a6c1e883d51b1961ce79e83e0af5b38e4bd6577b8c6e18d454f568dad1a5deac38cb8706fa2da239ac6330e69607631b981cb0df2f9c7a9586d848e53e2c35c37508754eb69d684a68ea3404c3a8818ca98f531cb7b586994e614ac5b757edafda00bac33c2452c5561961bc91eab0c70ca41908a3ab05f041c087982ea53711c494d58618c5218ac2df8400b0bf03d4017585d856e45f4c2dc1811b1d6166b1680451b1d615e781978eb0ab01140885151821e454491357ed86b65fb28f4c87523d200ba80acd4d00f221d480a802eb0a718ec5065851a3b24b3e96792268fdb5654acd87ecb09f1aacb9f94bf2bca53543268f74b09b030ca05583b839260eac17d1d9305d612e33c9746a77b4ef428d852716c119b63368f5ab093119cb6658478c6e2b12c20d8410a52147c5515773aee610cac22c4f71dfa610e2468b74a88b18cca22556faa1e60d478154458c6e2a32268d44509a2136c59646938d261a5cab747358c6e2afa0f1c19101de052439a81e2b083283c28d8a12b07f149c591538da71a) (q (ReplayFast.packedGroup 6 0x8f47ed82b7110661b27edcfdb0d560d1c2e1861524393f6e11e869321021aac1a385c30c2a3f6c7b9d75120e60ccc7b950818d5619040b086810b8245bc2a18f3923ba3de4c2898188d271aac34886af1056202411e90810dd2211428b91f7242208f435590810dd2211428b980b0c661a4a8fbd74d1fb9420635585c323ee423435585c30c2a0d1c90e925923ee1a44357882f0f1e208c787882b0de63f748409829262a2a0290ec3032d5d4846a27958ea3ef08f429b86ab0c82305434085bf0b8245bc2a191dd065a11fc7c08f7906f20e5468f80c0a3e75d4419483211c5e0cd4ab48a34a2830c0cc3f508db12a330e18196289917322c2ef8cc29f03468c274888a9a8b091c9558d8f1a8201d4049897f1a024d646a24f7395a218cc34891f29e534d14c1192fc9e2b091c9ab4f0d849a3402730c5b90c8214c44418b3507f2572cb8d96a32d66091401795031fb226fca7a4d079ef2488424093e2994f08fc0644b538a525cb259ac093072a4882535c64b2a9d28f6af99765243928a6bc085251451222e1fc864109260e448a295af03624fe2441c2472262222c4414a37946e146428f8a14946f2adc2928a12945314645114a1fa40645bc32594ea86934084412877b069257ac270c64b047244fa11ec23d0c86170c51b828703fe13843488b5320422094411877b1e1e18cc79486752b5a296c11c9739061258cc336479986f25fc211ec5c3050e07fc2708a372f8a1a4479486af0ce6208c41687cd0fea08f45148a1f06561e644cf4a1f931628f450f423d850e07fc2e197c5146e1a4435788230f9a3ca42d6867309c219b49cf823d0a4a262c51ecf81147d08f654c89d716aa5f0cb63823c945348445214a25848e553c32b935689c328dc5128a29147a0a1c0ff8639273a1a4481092a51046169c7878a5b0652138251ec6430d560a1c0ff86390cda145c8464a29946e0a1c0ff8639204220ac41786f30f1e28a4336972706525da2514c5230a565f64a8b8a14944b28dc31c828703fe4e243368a3d0d2218e495286af104a208c3ff8f0f0b9e0df452d896289c3408441687f510461f347878691050e080c514965909c24b3c5359797144a4bda535c471229e3dcc52bc54914ad28962708a2530fa2cd4b638992945347dc9678a2894b7190c15b9133048e4502514ca6b14522994a698a38946f28dc14381ff14b6190c348902116a6341c412882320d61dec787864b0c66329c9ce8f292f3256b4aa782391e29341e1438a5b040608242968a370c862d4c83591dd0c96150ca679014994f0a1c0ff869123de3ca4b9c85a7145d2d4e104832d1ff65ffa52dc28703fe5f1451b97410cda1a4481088250ffe296c5a997632a512d4e0ff98a10b9d296eaa993b2946f28dc14382090172080cbed8287041218e40ff869120424a9441285a70ffe173c1be8a5b0cda258c15b82471ff659e47304a5b850e07fcc434a37850e4e3c51e863903fe1a4481088250ffe173c1bc84e9225a012c16692b9312a496451b4a3d8c720a1c0ff8691204220943ff85cf06fa5d4cb1b840d1ded28de1a386390cda1abc295882520e61ffc65384170b9d28be15b824722fa4b4cb3c802b02bd28760f28aa0942358a4c4a428785720a1c3f28a4506524084417878f122a27623f2c2b9050e18d450887e5278647ba508c2b9050e5274c2c93d08fcb0ae41438a1111ea4bbca9090212e2220bc3f28a3694231aac31a8287057223d4b0b852b28ea0cd452d97b72a1a265247ac63523dd226616196ca85d72bdc8ef8b04850f0a1cc2788f4850f226484e88f5143a0ad4517810f020e0ca419390ef0da26164bb68a111e1a0794509852f092660bc17596cb2d4e21f4c1d82871429226647a8a2f2e8a28c4786882510461f6c7878321065222645189259021e041c3688643313e58ac12292cf1c5e349c9f797651df928be47a8a2f30b25db439d9752945f5d1439d8962924b1a5447344a786fa129a47ac8f5124a18cc81091ef105e1e3c5179859147a149454c939313ad28f6521898b2a022832517c9250c6647bc28b88f52c6628f41998a43246e262a492c925145e61643198a1d204247bc41287652e226254a589790945f249429a88f5145e28f6319892511ea47bc28f8a3d021e190c36d962b2cc20914967978f16a65b644ea4a3da04220bc3c788250eca47bc51e902d02da070490b97c8947b27049c98a84945f61d45164925945e4e248f78a2f2712249415c9021105e1e3c51e98591256539a51eca2f11ea28f458892bd205928f63488d07280a410a492ca1d056a23d4521902123de20bc31d878f141a249451695a1131528be47a8633145e28f4c2c902123de20bcbca89d10f1e4e4a51ed02123de20bc294878f206e2c42517c6330ad223d451e91ef30ea28b4c2c97951316080426f875b0b5a08f2492d37b226523d650e88f52c6e408441287ff145e5e5c24985230a56249415a922b30b2043c0838a152f0e4b7c9e6522ba04220bc3c790372c6523d65179637245628bcc2c851d0a56287481088250eca5c44c4a8a13047223d2b88d09d1ec20ad4c1782eb2d96600a915ca1d2456190c087962b2e220914c01522ba04220bc3c788250ffe14ac15a86393156628491585cf0b8e169c95a86a704022862c50c37925c528be51798592c6e5e543488201310f) (ReplayFast.packedGroup 6 0x196011947721220b3416486c10d7a1adc3098611068e019480d883500d20f6c7e380b3016a5a44b4e824f051633ac2c89557209e59d4a9a84d71941164692c8ed70e6a1c442c88e671a12479c0998d9a8b2328545578d9715490a2e9fd9075244a1b64c304065868e51dc1158065079a5b6cb0288450a6e075c2c8855d0516160676b871080cb008c032834728ee08acbd481d70b220a2c3888995078216024cac3e121d63b5a388d28913fd16460eb90732aae413cbf496750386134c6068c028b03075c1458581108a4704c4d8df91b1a3644b9a857113d916062c885170a6216022c8c55d24ba37e22c0d745178211acb85919c8517075c61d4065af52019487583b50782518a032c34728ee08ac1f0847f0b021b6c31880652cfe555cb40904f2fd216a4269819da6fa5ffa032c3e108fe11f42359477233e496403297e113a24672032c2a91876434488490e70cb2093c6c68e3d183637e4145813500ca4a44698819d19c5160623f92cb068e51dc11597a90db214b42c8858109963d540dc8687126e169c142985105521c4439395568e230aa466e8c3b132a32e460d8df91b224a44b9a80d3089e1c42c28c2410501613e13a82a89497570c1544431886216924cac9d11496262c4ca933f1319140629685010b3a4afcaa24219843254d2c24c6331b2d5a2614d9688b05f086c50c57b9af72261a61dcbe9181a30ea6fccdf9187a08c471550cba19654bac14c6e71e3d608e1ba8400b0330c5c14b9356afe3041c43b57ed82864602bf5d25d290d442e058910aafa71a94be94c2d80a6016461657d988b619627d5cfab157d55ae33e956aaf9b12ac1b483e0af1b386c2278e22915722ac294978d127d3f868aa8fe104fd5f2630686c4af8f0a94abc57c3a13e5fb2bdbc20b21dd312635282b51892081c8774041a64e01045a257978a865aba7ddc2b50d4a3eec0838fd121dd5e2e4b9824327ed54568e39515062d295e2a38a568b6f191c2db82050bb1462ebce83e09f33462c7cc86788bc31a642f04ff188fe14dc2748ff12e7a11ec2b356f986f25be2afcc5352bf15e061cb91eaaef31a9437386c4a5cb1a9497257698c8a16cc60a57658a52147c2958b8b175255345b6575d8b66499a0aec53107f20572b6ccbd12339581e325959d8b66480a40bc6370c9a205aa7ac637102d51460f58c4ca23f16fc88f986ca7331a9c9cc527f8d1649fa972c6e725c94d0670582030755440e111959c9f770ad48818c49040643ba13cc8db04f20de414990ed1a8d17fe235945086e71a9436286d70daa43bc1018209056a16e47dd86872c0e53dc07a83ab0bfe17bc01397c1314e0f8c1b984872d6a02c47e29340a38753d455285291429440e15a90792db13f468818fd123860be40618128a0f30ad48778109020641e4881574d8b4e44fab88c57f2b6615eab6cd47718933124a8a82fb85f6440a624c2f905ee312487d56c78b723f6406497cd0c155ac63678fcf236d5abea5c86e2ad1f4b3c8a2566187e659f2a26c3fb070e5132a89d24d2a2511ee32080b507e611ec95456379762148c5b749eb93da14644f5559d8d4a55ae34086852c0d554e1fc986e8ffb1ff4b794bfb90b6042c5fd55298c964202464c8c92745402680496f2aa1b624cbbc8aa4a38b12448e24f07a2de480cb5995af19d606c47835149af2e4522a81c64122de0fe496754f58a425ac28a4d59d2f1645229ccd39901e2440aa75c64107f23de423c96cd0d0256bc8b781b121f91e4e7ec913e8be31e4c37645ed848a48422f3d87b210d0bb635382b52d1e5e6c07b939905f217b42f885e705d9539e32182f1222d534e049839505e5513eb0a862d0caa546aa02c7ed26fd4c6629b95632b8e0322685d3191a154fe632083f7070a59f29e6c3032f814c6e29f809126353c6629f80911e314af695e80c10d564f3405c83032ff25f029e6c0c1021a4af48f886ab06060aa432080c10b865fe4ab58e3900965eb443a90c925725acc24e88770d5217a472d53b5848a236a045c6411ea6189c86e808b1e0d4ece0a8831ca71f5fd4be552d38d0221d40a995aea59f612431352bd8c82030435596c0a47f0fdc0175237812a190429f975d11b609e40c68241048a43b407982ad23f248fc21e522b82a23532449cfdb0d02224a90ec6410a7e559488683f72f814846299952d10f912062408fb6a3ef182c1e28602a3e719041f9845b2cf9427e1d897eaa11b24c443b5081a55e44fc126802e9fb70fe49da48938a7e0fe490192fb02b2224a7e4c1ff065a3dcead685c89e1b3c346584a1f879a0f5c25b49e18c765f1a215cfc930461be21a4c2b714490306355823d0b8610ac060834921191a4e1008f2286931aac2dc8cc32d650306355823d0c8240844118f0f01820d2437486db0a2e42021a4c0c12042208c78783492ea20ca41908d2725f90d26060902110463c3c21585b9047a1a4c1a4833525fa586c2a181bb08fe349c2ce81c1099a13a44f0934e8d270304810882f0f1e3dcc1a940c1a042208c787842b0b721aac11e9203143e192c249906b0182413c1bc93a31ef211fcb3a442b8d5608f432086931fb61ba47a291f3056e44c41238f1526b2427c315829708564eba8f9c693047a1aac7ed86e91e8a145cb0f86910d5e208c7879081a10247cc31991e2a1035d447ee4fdb8d26)))) (q (q (ReplayFast.packedGroup 6 0xd24045815886930c9404e8a2b11260562192c3f917c9037e0458892813b2c3404e8b090e5a059c4ca8349064a037c1bc96f3161e16e478343258c661a2c396880310021fecb7083251506220c56c45cda0124cca06fd5af22de06c42a183f90c8223f4a09948f1ef24884586846b01be0324b8d8f77161d0d262498af315f6152426793a3119221341bc87f5228e3de204ec3f90a6223f41a485b92d6602740f685cd0a1a19f4342849b06b635acc4c45cd86920fe404e81ff0b725acc11c96a30c961904b8d88fd0ab626d47ec986f108e01f4046876515060cac418434982ce159c34085b322de0d2458645678a6219040b08c14869318cc345899529521cb42a1832920c50276396809d06922c34345863306521b4c3c087fb0de6351456c8f1f0f962c0cb6281452a6d02765418637065619042dc809d161a1a2c1008f23047218a4325981c813b059c1a4853708f62a0c195809d05522c0c28f85cd056e52ac15b8b030a3e16e40ff8afb0a9e1c445e78e150acd1c4631b832b180613862708f228b9b0aa4541863729ca0d1c5e6935d15f50d261a489df15cd0d261a485cc8ceb45f434196b48b9b18d456c8333064217345258af30d1a3cda1d0c67507411736295851d1456056458143a1b00e56b20accad90e221734541408b8a6619041fc8fdb25f605643408f390115027612882a9187628ac1d0834729ca215c573809d00fe327242bc3f92df50e862d98251055230ec515852d11fa31349bc8c5315ce5acca47824d0742215a629c63704a2100c295807f013a2ed465194f50dba5b72626c2b70c7e16cc61d855b22ae14240ad85a3215e45c496785e5023930ee2e68ad9056e549c2ad8886983b42bcb9d91b08e5b1cb458185290a4a2bccaa68b0898070caca7a4be587265a6c2d993390c8a5b348579171016a11e48f98435008e4a3a5e0c5212746211c3e191d694970e5c47e8ee523d528f634693a08e2323f43888b0d2ebe191c10581030b6a25cc2ec4711a15a2b6419094e50a661a2c319919f0dd21f2c3888f36882f1a2c31e87ff0eca1fdc6a5841704c9173619183332a2e1e1c3c287650ef63c3c2e68f01147a0c341588671161a050ca5586e32ebe083c2a18c5c8b9b0ccca8b87851e1e1e1c3bd87650ffe0c141288239149652ac0ff8bc1028654cc33a867129c61b8c32585432af23bc4586973315ce485c81184170b992f0652594ab04720c141a383332b522b9c08682cd0c7a2bcc5e9982a949708e419995170f0a3c3c3c3877b064614cc47e8685056219fc341830b2d66050c573850f0a2618f42a183ff0dc637d4333810b2c16149c5794a3d840218ec191825c93bf082c4ef947515b1277e199928926722c3a4e8c20b246d26d62a194a90dbd1f2e4ca86330f962bcc32f8813102245a47878a2b29521b7cc0794e2932b192c326972f161d1f2e2e188fd2c7259bc18182cf30fe012c95c917b244d1c4657385270a561c42396c51b0a3e1c46579810d1455164621194a725651606b1491b2889f209441187db1e1e28f210fd1c7043e3132211c441080a20a2145c71d0f36130c227967b2525021e01a80672aea034c6ca40658d821af4309861105924244032828b203620d41ed83c907aa021a17ac5911a2a345c62991531a25021e059803f1f8e40940348063296e455c9ab915902aa1c440c1855d2d761b6c043925d136a3a0417a8db7027a133cb7589e6827b0cd44dc4087a832157421180870b023a0499791d70f961cb409e84c31ce5160626b84d3170a26545c140878aba160456e861f010e16449fe8e808b2304cc2c84995a65e5baa2c0c33515e90a2e0329091059a0b2436086bd0d6e184c308969f0b020a2c081810919422654b658f5f13a12656650954713bd0a2eb4f89951496075c6c68d9123f64aac1458e052819292e4ca81d713bf5a7c3934995855241bca238d451805160616480652d3e424416686c10d7a1adc309861113be0f042428581132a27466c681f7136b26d419a89d0932b42444ca49df8a0230ea4cac2c92d3e0b343608485054e1c9c2c0c2a9212e0ab411f912e854f217caa241f7983a12f467d82a717c90196032810921220b3416486c10d7a1adc308834703ee018c41a806907b60f241ea8fc70e2233ac4ca95570b0126561a38423209e5fa4b3a84cf12521f2c39681c90281108e76b8995084634cc69b8c571a6a454c6984995a5122e5a388c539301107de1a386130c2207dcaab8a4b0e2227445e08ca113be0eec87983c113293286154906f1e66511c601d6db31360f825e0c1890f3e1b6ca2394dd1782108cac48d109497555c1a386110a72300c52589df93be2742601c3bb07822aba4efc9df1a2127464da930713e107de1a386130c2227440fb8c0317d2413cbf484d31b552fa65f48fac9807061c3cf944717823ccca6e8c0297835b6c8c541f78c22184c4e885391782167c393829b291a08acac281f72d2a18ba60dc4d3209d2f0629c8187178230ec1e090e718070d1c60d8d8d05363284a9a8ee11805306e1a38c1b09a65fa463dd73505e9306e1a3904f1a2204d460d4c3b955e2114b6d4c03a5122aca5e0c1872d392abe1f0859b08c6511a4e8c2a920de3ccca2396db07c2570c8de419dacfe5a04bf485a9033916466d48c7b1b4a454c6d3428bac42269a127d5b113d9) (q (ReplayFast.packedGroup 6 0x1af4b0c9289065a590c15e884925cd08ee8638ca082bb08ec0ae8b470d26260e105804884772ecc3458a070d2608ec539832902ba2d1c5d986331592220c6a28bab0a3e55cc423898295932ecc0ae8b47057a1a4c3198a07047629cc194888322662eac196851f26ba2e7a503c693140e1a2c7398bb2940f2dbc3498635047661a40ae8b4714e60ca4b988f0f30b2091c32189831dca16cc059952b270d260e0ff8693047629cc194815d168e2ecc52d8f5a8d2708ec53982550a522e3428f8bab092661a44c1810f020e21d4a814255959208ec539832904aa2dbc03f863d05521a4c3c387f70e2358045da46938476281c5394255959209545d9823b14e60ca415486370d2607fc8ba8b8d2bbe1e1c5034693847629cc194815d168e19c45e582cd178d19c631b944284ab08ec53985c30d160804790871116dd08ee11d8bb116a62dbc238869304aa2b241938671176618ccb744b53847642c2587ce7525f11a4e3388bb304761ba4b5d8693021a4b0a349c23b176219c45d9863302ba2d1c37496bb16de5c9c4088f0f10261ffc52d92a68ce305745a390c7159218dc193863f04762ec437490f70db65aec5c6851716de1a343fd84710de63c1212ac23b176205745a396370a32224c5d5423b82ba2d1c4c182b70ce2042411d810304160e6c73c94ab28425e2a11dc15d168e19c44c18ac90c6e08ec5b782550472471c6a881ff28960cb419a92cd161e05440a68309859a502a12ac23b16de05745a38671056e0c740a883932df60fdcc3c423b82ba2d1c15b823b047244bc18e832d02aa545c5d587851e1e095211dc6370612545c3c28f0f021a08ec5c6868d234d0c260ae8b47065a0c249668bab02861a4c346810d17191a4e28e8637064e55c4369881d0f8a1db47c5810d04c22e34770955a8ce32ecc345867116de18e45a982390d262b24193820128963c941848baa96a719c45b7815d168e0adc897831d065a050c0aa8bab0a3a51b45cf467197665aec36a86330ce20cb45a98ac90402545ca2587870f0a08e45fdc7ff1e1e3dca5a9c15d168e0adc4c1810902061a4c46d921b2cf2080c14b8cdc8d2705741238b468ce305745a38bb31306163489792cd175608e41268151029a19c45c6851b0d262b24084823f19b91a4e319868b064e1a4a338c98309d22fea184c32d02ba2d1c4b88335161d09565cf854f2d5d08ee0ae8b470a3a149c5d58b8d2f2e4bb20aec98306663c540ff815d14e608ec5648201176604342da8b8d0d1a594c293931d16dd08ee199832104761e1c1a9423b9e2a07fc0ae8a7304762ecc319868b06660c843ff877b0fee0d4c3c587850de63c3c3328643246e0e845b7840d0b8d08ee0ae8a731e2a07fc4c1831082bb059c0ae9869206e1e1c11d8ac91f425cb45d9423ba06e1e1478787870eca059c0ae986916de3c541998321040218f403f8bb32b260984333823904761b820aec33306420d4c12a8bb30d16059c182878706122e3408386331ede2eac249815c86131e1c12a8b531765095612a8fa11591095678a81ff06660c8481b82010f0e1e145d9877b1e1e45d45c695df04aa2efc18481450ce22eacb0386e09e2b3c547938a7306660c841a987870f0a1ffc3bd8f0f1f422ecc319972d0b9261a432083a09f430ccc19083530f0e082cbb38b8d2bbe18d4c408b6e9e4f0ccc1908f151e4e3e847399767171a4d24a658b6e9f430ccc1908f1506a61e1478787870ef61ffc5d986330b92190c1d04f279e2a0ccc1908bb10dd20d4c3c387c31e4e2ecc345863324fe3cdc5b7851710893c9e4c1864704165d9c8d085b5171a4cd45d54f15959240dc3c3876506660c8440782391e2a55e432594b927e13c5681b87870eca203c11c86370f161bcc3ff83211766305420b85c90c965d345b74ee58c8e091cbae4ee18816448a739c68d2ece2e32716c68b1c59399e0ad89788e2318dc1958bb304023d6c2d38710940f24ac5034e3d9e2a44cc15291149bf3135c8e24df59d925e846974db7a9ca4af4b404daba1763f626d3ce951d1a12e47494d9b856e4d5a6c6c2b7303107de0fb8d8c98f731ec7704d33897234ca6cac6cf28e534de2a4935b274534cea7e87a10faa139a698c5092b55345622c92469a2713bc991847f298d086610c8be89a231d1439880ef02923426279855c99c7042c4984cdd97ce5d6a27fc49127de192c36e917107d613fa65cc29b2af132862d993171106091c30296b52f7634044bf962522fa59e45128f0b237521269f996ee8093191c2d990c7048e5a6c8f696b300910b6634e82d910923e8264ed2f32979314e90481c12465313610582b898770af4a1091d49867204c32f4c158c76197a1b4c2b50d4e16c4306830121de5f24103820f282e1b541d583690ba5301e2dc86a72baa539c89c804b30bd300ea5b90c097e71a1433e962c96cb150cc544b09841a08140174afb8a9249b24efc1312ae926d680d89b52e86277a4dac3dd1369292e36a8f2693bf399c0998d1080cb0c0403249b5a03639aa17ac30113be01a4add8835203603944da83c907aa0bd473349df860242445f449b59dba04dc0998c3f2b7634ea4cac1c5157d23f64b0818c90af01d403d8438906330cc27a8bf28f972eac10d8b028e5b04cc09a8c06869360dc5b2432580964ae20acc4d526c90276192809d1456) (ReplayFast.packedGroup 6 0x2c437f87509093389c70480e301ce01643298d9300da2ec470f80b121d21bec4244ca18f52002a2f9c7231c4632842f98ddd982235ae0718e088be7382407385f29aa342acac145f39aa238745d88e1f088a032c6c98d6b0e021c0c3a487bf08ee100c2088f3f1c32194cada83b91c4e17cc710850b2afa36660b48d5e9ad7018c05887509aa32ec470f8445016235143dd86ff1c12037407380e31092321a6a3c3bd182135165d88e1f019611dc2028cdd97f63862650c0550e47321c0d0c0dd1c1101565d88e1f1c461114065806d0e46340c02a81a10f4e1c6c3db878308ee100c20884071c32387479f84f30aae12ec5e3c3b91c411c8e05a80b3015a2f1c6c987231c112fee1dd8e24978f01b45d88e1f1c4611145e390e900a630441e48e24978f2ec470f80cb0df61edc23b84111c320ee471083bd182200c491d4bb396de38725d8c0eb1c112dbe0b381691abe03cc94f4b47a602357a510ceeb1abd25be87a96c891270f5c712484998221d46ac186f7a1f65b2214ac96f2159078e5a386410dee078c14a86d10ea2224c19a869d1092516c5cf835327e24e343c3864b0b721d94a58862890930a545a392972e4a1ba23a8c75110921bdc3688a2128b60cbc592c69d1f5225e643693f090931bdc16883470ea2288419786f7168e1a742e1864103c60944368820105524fc46ee864b00965eb23a8c6f7168e078c42494968def2d1c0f18251052a1bdc9dd88930ea20aa4592968504022dbc4bc864107f260041a383331bb92c9614a85170dee4fd45a381e304a24eec4498645252e5b049c78b250d7a5d3a5b7c1e30dee2d1c9dd86cd0da246b42d487ff1b32204c03e864107f23cd433249798dee2bc42908b068def2d1c14a8b6f0dee5b045d88a21052a43145a383010212040c43a90810c962ecc30989789767078c368945b2c523054897881b065a5c825d8c6f7168e078c12882950a2e1b34182903706665f2c3c387850ffe1dec78783a127ea5b0418091392e9e07fc2e4945a96df145c14a8b4723ca17fc3208b6e964b2c9496a4b6f90ce5b025a3cb6f2a72078ca0c8295176255b4810882f0f1e545c81b832d168d2ec65b795390d221b44bb14b6f83c650643688bb103fe08048da91392ada2dbc1a9878b0de64b5430697030c9a4dfa5d8c1e32832094414a85170d9a040c9fa88672ada2dbca258239230e0aa41a38bab9bba0b3472748678d4a0c0415a90ef0096219a5d1c2bd02aa25c418e832d0472512a5cfc69f066a19349f84b4792e22e7a592c3f918391d46566852115a51bde32094188b8f192c60a41e3852a171c3a88b252a7250640f186f712df25c419691dd0a86218a37bc5c7164a2e7c19995390da21bc6378902083c72c94a0c84f30b8e54e43a8829502ce1b44ab686970d5e2094411877b0ede2c3c5cf832f0dee3c0ca87896f03c6586a587c155048e2c3a592c5c70ea21924b608294940f408419986f08ea3171c3a88295277254344498a0706662c942a1982120d52c962e38751052a4ee4a868893140e0ccc8ee47519556148456145c78b8e2c94bc186d1052a1d44a868893140e0cbc1a987870ef655ba592c751052a145c35293f522720ad418081090206219e7e88301056a5e1c88191a88bff054c24d95ae8b8f1d4428b8295168e47944e885c7215a2e8c2ff8bab0a42219c5924bab93a22cf4433c1030c9248dc43382090406192c80a4ba3852a2d1c28b91e50b8e2744b4285ff852a2d1c3668095246e0fe491081ff29d20de42ff45c782061a9489c82b50602080c6b597c107ea443213cc5c90b8e07fc13c4b6f852a0cb4197858d173d2d1e5a391b50c8e2e8cab68b6f25164c149bf480b866a202a5b7cba32ada0a543688bab16de54b25d5cb47236a2eac28b91e512e52e8e5a391b50a2e479415a8ba29757184c97f4ba38d4a2e34102804b0b660eaa5c6c61325a92d1e5a386a50a2e479414a9139056a0c045c681ff28092e7e5cf983f162d2e7e2909774971b1a9489c82b500964d025a3c6d12ada2d1c5b7c54324e12d1eab68295066a2d1c9bf869d0a2e47943668b6f10961bcca9696c5048a214c00d887c96df145c8f282950dc2192c32185b92baa189c1ff885296a70a6c1ff96970d7a5f025a3c64d10aa4a1a564c1ab2a5d17b632182832116023c2f64a73836a43f23a8d3b90ea229cc196833512d24eea539c29528322744a2d80950c921b343688d8f048e07fc1a9878717f61e123a8c517052a4ee4a0c86490db6025436686d114420ccc53985210a320d4c944878b16fe1bcc32f864b246e1d44b0a4a73a772288414a94190666145c32486db012a48dc944875117465c74539475184821d448d98e4f0d7a39aa539d3b9052a5064510833313a2516c04a86490502486c0ff9595174616e4a95829528322744a2d90ed1a8e0de49604a21a4ae5252503ca870a422a2a433c69d0da20cf437088470ef657acc1a9016852b0a54510833527524e24368835310931e147878f288d270d6c6924295852a4e249d482ed8dd2219a14ac2ed0d26464c35293892752145c18088490d8a396c36a829521da41141fc843885db0c04349919305da2126b0c8a0723862124b219288940f3814b0c4849a712220c9d44693a7121a4c99c83012c321934765905f1cb51a4e28b93890c8a1b6c352860d0d76))) (q (ReplayFast.packedGroup 6 0x45acaec83211e5d03e694286fc810b0a3407c912d01090aae1e18c1081f303e425584b1010a0aac8a240f981f210d601b82ee810b01542ae80848663411c711428d81f200dc14682ef88aa121a146c3cf182203e401b83b71c3612cc710849f1c3a0a347118459090d0aae92f90fc851b0d8402a84b91066066c6c981d381b6321a0d9ce1b078238920d1ca731c45067eaed8d5e833741b4ac140f9880603e46c9819b072238643bb912d01ee55ac0958d03033e052e0a58c10833f3884201849f006a5a6437d86fd0e3a1e541c0800f103e12ec0cf419b893e0f642598c111c32034c01a8055077e019c70d86fd0f2a1bb207cc89300aa468c79d8085a4ba388a02ac0551b26066c60880f9010a387c02a8d930b2a432c704419b810a066a0d0cfc71b25067e2ae8e228337387c0a5c3db1c49021601b814b00aa364c0cd81d3010a01a402a8d93034e021460897af0b2e036c78f8fee833701546c981d70297021402a81871b2504a63f38c10820349ec6c94085806e021470c8043182201546c98e2507a203e693d97ae810b321c208837908d601546c981291c120214867814a810b01546c980dd1822104407c8251010a1c3c3df88290ad2432a07cc0551b26433c70b80dd1822014c068806d006e06840b390a90e0a1e441559055050a0a4c3d381a3033e066c711800b1a06357c70e80f90202359a0d0c0551b26433c70b80dd1822014c20880d100da00dc0d087b90f6e1ea415582850f4e068c0cf819b1c46002c6818d5f2af638720d0c8290ad2414a0a5ce1700ee01e403d94011abe381c21a8307120104a66438e2507ba0f2471091531c35037622384451c4e339c7114055806e0154056c8351821021e01b8f4c80ab06ec03181372d923884078896f1c460154043812b025249349cc80c51abe0d94ada8e191c3a0efc27a844b1c3d021e02a8063037604dc710896f1c465b24bc68087015a0374bcd84b31c3200d40d98e171abe01bc0cb80d300a64b341678e09200e41548d98c8704a20a340b4900281bb06cc06180f1059e043406e812f825613c435282f681bb06ec29c818d205e3822056c06303761bda043c06303764934b64405580c606ecb6482b5212100de39180871c4621246c98bb11c3e15cc22280cb015a11dc3dc870700aa020c01b80311bae304483b8e0880ab21246c980550162059c0b48732815b2ec470f84111c3201545d88e1f016a100c20392431c390156279805501ba357c0568c8702d2364c07080e7025e012c60c412f866213cc02a80dd010e4adc0b386830cfe53da056c08706621a1427980dd0a2a02b402283ff17e10376198805502ce442a02ace730342321c5d88e1f010e388c2228331019602c40dd8573032e015470b80dd1a0603fc70c812f0aae1e0c3a581cd2d9204cc0a5412f810e388c26184bb178e386a07fc4110fd642a202ac0871c46065c5d88e1f0ae606ec0d08c870662032c0588055039a3824071812f2d9101560438e23032e2ec470f857300da111406587430e961efc23b86dd080e389c70e8623051a01543d380591c35037607d82ee810f2ec470f84a501ba38646b58c111cf2021c37e870701fe42a439140ff8e46037470c8bb1094a35ac73c8c11010e1bec3c88bb31b260cc470f80b102d22dbc6af8e1d01fe057c27992b29a8b03bc6814bb382ce037470c8bb11c3e35ac6088e7921ca1c8a0a5c3d31c4103766ee84a51b262ec470f80b100c639e47658d030326052c71085791dc2386c1dd8bb30e021c0c3a487bf212a351470e8b6f01b935165d88e1f08823512770c4bd2225052e2528d9300c60ee470d81a102953b2e19880b1025f03ec15a812e9cf3129419886830cfe02c439596c8894b02b405a80b309492ece608958301bb0374643433186621c8a4aac3bb1cb5104e2208e1c866302b405a841301660cc46c984a592aa3822198cd6b182200c42528e2108262ec470f85792d3204dc37e87010e061c1c3a487bf2c92357c73c8e191766100c203833097672ec470f80cb0162020c23b8441176539e66b58c11094a388401896990e061efc37e87071762387c2bc8413016242a42118bb28ea305a42798733a616357a252c4130be6386c0d08c870e661d4470c8bb11c3e1044252475187a61cca252c0e11b262ec470f8443019602c467587170ad213cc23b87b90e621ea438384a517da001470e850916de43d46af8cdf02911cce0d085f31c36104c05a814b237e364a0a5cc87182200c45d88e1f0886133406581bb0ea225bc38487330e8e1eac3dd95830df605ac70c814b08ee59242018407082b357c198d5d71c39052e0368bb11c3e110c02c80cb179215a42bb8f6909e6129420384151c3a14246af81690322052c3d383312c15129606580b101062fb45d9416bab061bf43ca86fb0f3600c420890e5010a58d4376816b02da18dc2524e759c320f4471240dd81ba396a2f9c3c51c49104e5d88e1f1c46104c2b98e728827388c2f98e1b0342321c2098e739b2621260738e08908749ec681441380da01645d88e1f088a032c0cb841321d23ffc3db875108ee30442088e190fcf0f5471244139bba065c424864b1762387c22280cb016a2f2401887510e121eec3f384770806101c20984150822387470c92430c4613cc703828d0aae1a6c421825702d602023a8c0630376) (q (ReplayFast.packedGroup 6 0x402a80371a0638941eb83c107b6388470d8c11097a00d4005819b2afe321c3d087a501323d8c38184032bb65a648348d5f1b2613cc0d295868157012c6f9400f98220154ac18e5b1be6401c643400b800a386401a805502ce438c64381870302364c6af81cb2d310016000805507960f3c1db8e211822386c0028d03097a002c70e819b2afe321c3d091af1ec606040cf400b9822386c7108d03097a108c21a4005800200dc002841f05dd001604280f1009a0444000927b1b260edc70d8e1d079e30441e58e2102ce068c25c828d2af9000670f800b1c4200042bc8d9324f6340c70f800b1c4200042bc8d93025e388c0558e1900aa048c70d84bd000a0f5460880f924a613cc7b195db1abe142470e90690336100c0e94005801638840918e1f000215e4c518d92800302ac70c8e1f000a49ec68180010886110470d8e1d077601ec06e8e5a800304bc71180050016388400084bd1c36118ca6e4001800a00dc0918e1b000206640074125880e321a091c0ab19b9003e6af817b03b100060058e211c3e015400080070df6003cbbb8c10801f3f1c002c0ab1c321f9c00240078f361c741d4800f0245001670f8d9301563864026800b1c4230440028007024a321a003c0d7006e026420184291c3a110423b87bb0f721bfc3d49699000e0fba002cc111c3e364c0978e23015638640058e2100aa059c0af8c870302357c0c890a5000a3444681415f81ae015401895830dfa1c043838749010645ccb248403082900160b38c11025e388c0058e211c3e01540c08d5f032242943a387450e921bfc3989699000a05242798f671c3612c4929412f815638640058e211c3e015401b856f088a04bc0b3815f1a06203460880d5067e364cabe81d50e8e1d2c25c86ff0f7e386cac1927908ee0eec6438dd708060abc72d433f82be210a0eac0552afa1d249298bfb1c35057e0058e210976129470f412f9c3e002c710856f01563864026808500aa3d2c68184bb13d90496042805522b236644c940ab8016388470f8055006e04bc711856f088a07546c980ab1a062034608957528a61c0c0b387bf01da20a2055c19701ae11142b78055097602ac2ab84f3024a357c077973720621c940b387bf01da11da092c05501e612cc076815f08ee06bc3dd951d1c2e1c8419f81248967059c0c080ff190d02ae06b80550fd21e0c3de874b08ee02aca4941d5825e388c0058e211c3e075468184bb094b15bc02a89ec83ab00dc0d3880d03a904be0978d931f8e00dc0978d930356387c0eacc110abe0752097c379001600dc0978d03036a20341f084630ac904be097816b881e3042097ce1f001638842bc80d700aa00dcaba87010e061d243df949302ce03b441484471c4e41c470440ab82ce03b2005ce1f006e17c405680ab1c32364c06b80552aea1c0c3df812f01da002c711857311d5002e00584a481db00dc20184110132321a005c055049e064c70c800b02d603b4643416b80aa55d437e8707099a05ac0b48e1b1abe118c0d8856481db021401197a9008a2fc416790071c11002e02a95750df61cbc042898d132643946438045022245640768d5f0292002c7c6412f80aa02ac70c80631b26059c8728c870302357c0378191096502ae6c9808507a60f4437680ab1a0603c46f982cb220a04ba055c3b91c36110c1e98c2d18220f4406b80550326444c2618e230dee1c04ac18067190e000c72d8df301560a1481746f78aba13cc0c9816700aa3facaec8d5f01e606c40aa8fb12816555c70b46ed8772386c22183d3185a30441e8804d1b26035c04280370222456407680f701e2357c66f8d0300de444c2618e230aba13cc3768feb029205a4643911b08524472376cc1100aa1c0405582852b06321c72d902f1be517c670f8e750be23f1c60845f183ae157e02a8167030e157a005c7910015157e8728c868967035c02a80371822014caba86fb0e021d240e6846f0f4e0a141568e08885b15c43eb969888470154216841f190e066c70e428d9fd255fa07cc05524a63b847b18d932bb64afc6af408581f238840428e1f093e38942af8e19225a0a3470d84b1096617c4643428d80aa0f2460895750e061efc14684231c3a56d479f85eb0806389c22388288be303e42af912d1c32389471080851c3e127c02a85f11c360f2460895750e021f5414684e28be3157c70c80f91c42021470f849f00aa0e94b1a83e10f421f5427185790ade364c71181ab030e57da2afce2501f238840428e1f093e01541c8838707aa0eec6088e1b0982321c06d8d930af212c44f644c180aa560c38087030e921efc26084b9097a388c681927b1b2615e4b2490b91abe101c6988e1c89830154ac187010faa1bec38e819b09c638742bc856f1b26388c93d8d31033e340a259d635007210442f844b1897212f471184a5a1ea340a146c5790ade364c71181ab08c6157a07cc0851c3e127c01b84b31c3203e420180ad00aa00d4aba86fd0f2a1bb42f98e1a81f303e42598e19010a387c02a803713a61044643810d013103e62598e19010a387c24f80550be6386c1ae828d081e304401a80f92ae9103e01b8834851b12cc70c85f31c3600dc2068411080a103c64380db008a02646c981670302357c1468f4d18210a360c880d700aa2f24aba86fb0e021cbc3a481cd0ae6388c87a8d030982) (ReplayFast.packedGroup 6 0x38743f38c110962066a01dc0110016387c1e78c1106ce107c03d8005235e321c5fd8e1b009a388402a95830df61c0438e87490faa00ec24f83a3079a4b5449d80f101e6340c6af84bd2bb500ee0088e21000a00042b480552ba6138c68184b901e249ec71193010155002e5fd8e1b000a015401b800b0f761bfc02c8e1d0076321cac180ac807710a404c400b97f6386c01d80a900223884221846b009a0014000856900aa103c60880d50016021c23b8c871c3a100cac183a30e020f9c3a487d50ba20a1c27384b9097a388c6818d3124f602ae6af96491b2502a600297a8810f00042b480d50016049423b4059802238847fe84b12afd00ee0088005006e00ec015836710b6387488d8c87080e00e4094403b893e386c0028055006e1f9c608803b0f761bfcac18c870722026201dc0d50022388422180010ad2002c23b8c870806130201cc0552b061c0c3df87010e92033400280010ad211dc22284411c463874980807b1abe3824b2480dd1b25002e00291af1c3e00dc04c80010ad2035400540118be6386c00888931c3d004601b88351822110c73a8007800a00042b4805501da55d48288828800b00042b4805502ce00146438045030e06046c98d5f0322001c70c80111c3e035c0e687470dfe55d40438c108023001c70c8005190e061c6c981811abe064400081670ad201540088c11006a034c89b81cc80230f0c0008e1b08fe001c70c835d07b2388402c8005190e06046af806f008a000401b809b1c1209dc13991b91e72375c7038e2300760784a7e879d002220346a24007800a321c0c38d930302357c0c881670002001c01c83cf182100e62b4805501a607343a386ff007249e46eb4039907e3822003c005190e061c6c981811abe06440b380010ad2015470f80d7039a1d1c3a586ff0f7e001c60892790016375c1578e08800f387c01c8e1b0886001464381871b2600042b4805502ce035c01b83d3000e388201ccd47000a321c0c38d930302357c0c880010ad201540b38e1f01ae07343a587bf0e8e1bfc93c8dd700160abc4aa400b880610a42098476800b00040b38569000a38640058c110072364c0548e1f019a0154ac1815f0e02388c3a4841a815302a46af80391b26002c60880051c32000405583cb1c4102ae03b80cd02ce15a402a95830e021d240e6957d032a388c70b89411c1102a601c807d000214e49a540398016001470c8167000205ec0e78d5f108601540cc80390b1216547118e212e6e1c7c39895d909e613d42b08e1c80733044066805300da387c71280a90072110c1dd8e1a8153304402a86fb2b0500e60cc80550e3a1cbc3d38fe722d60a1419d82d1060a0d1470b400b834200e470f8001000a3864005803707a638840b3856900aa0ef470d8443000f001c4068d02800f064ca4984bd000e1d0a01cc005079e3862005c0d1079e387a002c005019a033c0d08c10800b059c0008569000a388401c8d0300160f641e38e1f1c36110c07f400b82ce15a402a8c1121ca387c2ca8d930016524a01cc0051c4200040b3856900aa00dc07890471c46203460890e51c3e16546c981971aa1002e3a386ff2b05001601b80051a0600e400580a19abe00042b480552b061c043a49649020100e60028d0301e2059c01b81ad02f6364c01c84110816387c70e8dd5101a3044a298e230a123f1412593c7025900e601c8055006e048c005c80d1821001601c8167000215a402a8005097a12ec70d8e23001605ec6c994930e8a1c1c0418403081648f470e400b88c600e40b380010ad201546af819901de002c20180a08017357c077819908c6000401c81670ad2015400580a181061c14385872f0e920524a4984f32106364a005c07d0822102c70f8e1d0b12161c79f91d324c10016000803902ce015400587a10e16001485480831c36387c201840b1c3a3cfc27980a11abe066408b40a182ce48f40bd8e231b26514c155400b82ce00042b480551ec61d24aed94931abe05ec6c9400586ba00e42b480552b0253f41d48e1f1c4602a422885891c4e364c85a825121a63822000c055006e00040028e19001602ac0b380f9080610946438039024630441ec83c3101a388470d8d03097a028404187090e0a1c8414595db1442388a050c00100aa02ac0b380f90806002c2128c87000a386401c812318220f0c70d83d91c4200dc4068d03097a028406790b71b261e840bd8f63033d048eac180cd21c103e60008435001502ae0058001006e02ac2128098815700dc0568c870002002c22a80051c3200dc05583c11c360d7407c848703fe0154ac186fd0e0e03340028e19007202140f18bc9080620640418ee3065618ec11987570dd503e60668055006e375c24384031032080477140ab990e00040058455015603e400b802900aa0014000800b08aa00dc24384031032094486b82108157018c04280aa81f3321c02a8037090e100c40c825104a6382482a8ff2815702ac088400b8016388444980008017389401b800b101a30440028e191c3a0d7c00080550782386c22480f9190e560c205819b0df612e43c88e2307da11640da92a081f3387400083c11c3611240028e19006e002c4068c11006a014c039807501f2059c0c381811b26357c069969928a6064437d8e230f4e11640da8285019103e602280851e96002e70e80051c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8160879803005a080cbb041e18a163c2a0ecc5b32d6a0814106963107fe00ba0eac3330855074e246844e839b61849ac86628397120c7db41598d2a3c5c0ac846b07d63dea0d9c46b071906b610d8000834716c42e983b90545067e352942c83370cb48989680832318cc31b86310d9e064446889a92f8a2a9c26f86910d5e209441787c30fb61e3c8218d9506a640dc4958fab14fe0cb4a228a17056a44bc18c808b029a092c0a18ab917ce448cb7c92a2832318d431986cf03221a44357882f0f1e0d4c81b832d22622c620c8c1910336067c90e8633127e067c1c297c0833f0b3491b419b8322067c36686b3104a1f0c33c86330336068c1bc88ef171d068e319895f034344341fb921d059a4ed4429419b904a1f0c04a86cd09520de491041918322066c0cf86b3105e1e3c0d086910c661ac453181c10d9e0d620d0c6b3105e1e3c31986cf1b2a0d4c81b89bb065a25a44e5419f8c661b3c26f86910d5e20bc3c7903706a639b44e5419b8c661b3c4f28a510d221abc417878f12290646319819b0322220c90a96830855066e319888313960ccc90a842a83231b3426f86b3104a1f0c251866f09be1ab441287c30d9a06441bc84a88323122426f86ad0c6620b43fa88250e721b3431886cf22de56bc7bc9221283e3ce40a1807d02ee29a208ec60f023905ae21b8d8c8297023c13f41298a6e4642011d7b71f76008c30883728047474401141259ce230da06ec0dd154a04a409283012f6e2e0c15a82cf040607fc352893903c6052c13a906f04ce09cc0af832106522c8c5278317278e214c93e90ed06ea0dac7db8ca91695057e31995730eaa1e1c119959b06a504be4c7800082532bb409280dd154a04a45c18647041656f4097412995da0cd406e8aa503c62bb4319868b2c1a2c8c094815f04ce36320afc1e315da18cc345960d16460adc094904b02be406c42089e32196458461f98111b8d057e8258125056e0b3c360901b1082278c865916117d104a606e8aa503c62bb4319868b2c1a2c8c955812503fe04a4308814b01ba2a941058b8302be0b1c72d415f8c661a2c57680dd154a078c19a8e6b2dba0d1c71e8a4e829704940948301024a05263088e5a825f2e14a8f880a82532e1406e8aa502524a24196833312d22c8a094caed170a0374552820b17063be48d64125824a2e0c5c380f9257a2d2c31c8aed066a030406e8aa503c6478c83583210c9644545914125970e03746268aa482470ccc83540f9970e048c59180f9140d048e07c80dd154a25a419686f081f3037455283290642293c59180eda22a44644b440dd81ba2bb40768b23065e078c07c8b83022f1a2cb2940f981ba2bb40768b23065e0c9c59240ed8c6e03b431b80dd15da0c9c0f180f9277e2bb43458b830c1a2e7c5c240f983c60c9c12882a901f22f4433840f983fe080496a8b8281bb037459180f903c6040618080ce81f318dc076cb87064e078c8f740dd864e078c31b80dd23de2e1a06ec25103c60c041548bcb2331033e19382511ec20aa40ff8bcb0ce102b619380ab866a4fc2054cd672b9250fc287408781ae1c6c7ef87bf23c211da02acd25248100ee7e582fe80733724636940e806f119422d83de80235fa426e9556801f02cc14c906480175a648079094800f014c0698fed010d0016932855c8003000400280110016386401d8e1b000e340c078800f1c3e03b401b92bb182200e4c2a8c86806f44b493d859d036a3c4a007c03b0365001e01d8e1b0022388400280010ad2015401b80a901e6357c20780071c3e0f0400786fb0e021c743a497371c4611fc2c480991b2659246434007881e3044054803b1c36002c70c8007088e17e471340a98152357c055816b1b26002c70c80111c420014000856900aa00dc04387010e9259246438075008a4f8c04c811110b659bcc3f40ab801638640028001006e02b4711858b0b12387c0768fc7182200e40558c86815b02a46af80111c42015401b97371ec61c04056800b1c3200140008055006e55d4ac18e1f190e1664055d3e31e3e0262054c00b0022001405492bf221244b405040a98152388c0088e21097600ec70d800b1c320014000856900aa364c2ce83c3182200d4043842d0e021f54271849f014204440b1960500960a1a054c00b0022001400085a308321f3c050c11100963d82043c0352d3100ee00580111c420014000856900aa00ec24f8535096e03dc0438d03097a574c3e9879b0e3a0a2cabf95db1c462d1c70e4087800200ec29a800b002212dc07b849f1c320d74710805524f6364c4198330807700ec01b80010022002c1d2847f00b320d41f0403b802238840058e19000a015401b8099190e00ec70e840b00b2340c95d8c1121c6560c0cd86fb09721e4493d8e2317da364c0da875080b300ec70e8037000a026464380111c42015425e819b015900ee01b80050132321c01d8e1f074a004471080010ad201540438d03097a0164bc685891b260284b078d5e81435c64b244087802238840058e19000a015495d8c112b061bec3cd94fd1c4655ec0504059806e001404c8c870076387c0088e210016386402a84bd216e1e943819583029500ee0088e210016386400280010ad200dc22180ed01a2001c23b8c110f7620347fe95811a05002e0088e21000a01545fd8e1b0016387c8d78c870076) (ReplayFast.packedGroup 6 0x16e432584871396120c41287db0f8627144e794231382480cb5189c707d6153c1f341138a9e273c24188231e1e3ecc19684a705a2129432689cd0ca6192c3e688250fb62714348886b09220a2c08a84b9022612ca25cd3dd2d4d12ce498804b303e338c1434113a7a6044c5f944b18a6a5914b2044a7939e121c4e584a50c96120c4118f0f138a26bc95e89c12aae0d1c49293df25fa270c08a854f0a6a271c05483030a86348425d80872a1112962418487139620ac3799626890f273c2438483104a1f0c25389cd0c9a1292253c63f138a273c1699339240e270cb9f89c106f22532252c48310561bccb814487989a2672241d021139d11ee31c852708df0df4b2e44498c96112222cc02f04060a0a228c20b2271112619e94148887190c93086a32c2a2d4c88b40238602008a220c1a921a20d3221bc64b222910d63688549099e51a2216c61323fa522c7a78412884b042468d442386023eea20fc4670009106e0e48c9c88330ad418b92cd1ec207b48e3815b009646a2024d62f0091105634e80ac88275294689440f8c866142205c4952899101e29b847a87df149c253439f864e0e7a1f6c4992a0904ae1048ffa81f703ec09543e78a3643c21ecc5bd239506d60cc95d881fb06d407e43d38caa5a921e5c4832699004e84e801282c3190c0b043c380c630321d6d4f30e290e9631a972687470b84a1043a1865260f21cfc63704c10e6e2df909e871b149c99f438b8b72185a1b9d09d2b710db67fb867729110d7ea888f9d26610d7619983a0868b1decc03433f8d4a0c0483c433ba5a63c1a198c66727e10cbe0a29657177d0bfe3e1867885df5b5c08a42e383fe4a92163c69f0c9a02b20d1c6c10c7e068a157c6af104a20ac3b286f304790aae1c49206854718ccc4841e9818e10020ecc3210da61e04b8a9533177e15440f4875c80930764024420d872211fc8f584e9041a292c24993e31fde33ca13fc3f90c826004298972f041e432474285e51cce144a12ac10d071505b6a8b832725c21e1a0b4c32b04fd04560b68255167a04540b48b40822b095459e816d0d56030495e8115162e2cfc9bb837d021a037212ac255189a082c5c68b4084ab09540b68ad3151649cc31b91ef168223dc06e868d277d09560f1810d2c76222cb19416d84aa2d048108825105e1d943c782a3167a0ae462681ff151649cc81c863723de09940f1816d021a28d2151c25516824084417878f0d220ad43199431167e1a9c2dc8687091227244958a35021a03740f184d122c909561808255227207fc15186111392396c8259077219643ec69642a3967a0c0435282b50fda2cfa12ac3010736184c784423d901e21b4b8141b38c1a57ea0b4c1b302d1079e32f94c3102104565698b41022a2cf462696b9151504565a085b92cea2b4c34b890d257a08f4357906b022a20bc325878f2a2e2a2c321801f0c4e0a6c305836d279906ce56989c9165a046c0d9416995a62cfc10d85a902d106ce3089675068e39ac69d904b025905a6b3a85e081ff322c66d40d181a203fa043c10d010e13b44f984e91402152404384ed099a13a44cc8169140a2804319868b23fd05a627484ed010e28044f981b313f60e5cc168999099a4d8c2ae89ad0c6e0cac0b489f30d3628044fd85450fe2211c8a796ad13ba4ce4bfd41698a8a1f6c3fb903f179e4f6c82a8821176e05a45e241b3872e021c27684e9305a28044f981b30fde3c3c9b1854926660b4c12a41b3810e13b4274982d140227cc26681e70096223c1038107005e15248a7857b036627720f3c08709da13a4266982d140245d4b11971082b3100c3f24087899a13a40ac89ed250620bc3c788231e1e20ac37981e713fa18cc15189ff05560abc04389c9058e497460242c789d23e044eb810d2626264a157c5b913da1a54440906b0dbe150c92e8493228a0ffc0258d2502790aae4f6928310463c3c34a82ab0dbe150c92e849322de043414342ab93da4a0c417878f10561bcc04390371391021e32986510c9618cc43f887b2a9e269c81c8f052d9e021a151c9ed250620ac379864d2c4d079e26684e902b227b4941882b0de6220415c863f0b660b4c4ff933b0c9a150c92e9703256e5a3c1ff89a701e62c220acc2ab072e133434886ad10463c3c15190d70c1e0abc2d981e7284a192c4ed920302b227e2157c4e913a627c47c0925d26750aae34884cd0d5a20b43fa82a309d20aac31982af13a63e0492e89eb0df2519c9e542af855618cc26686910d5a208c78782a3284a0abc7c089db0b720b1c9ef89b0858f133435392b52b4a0af44e042af899a1a4435688231e1e079c329864b284a15241558633104a1f6c15184e90aba0b1c95e82d105160abc4fc42c783ce194c4ea93df05150abe92485b9099a14ecb5192af0c820fac77f92bd0d4e47dc1119299055e0f5c1cf95c51322024cbb69758855f1a9c763860105c20e9434384890fa10aae26686910d5a208c78788250fb60a8c4ec89ef03ce50943258a032d463e041f593608547133431a86910d5a20ac379972685330ad495a428d8da646743c7846b06b206ec9fd428b89aa3c5c81f8545092211bc23a83ad24190a1633e8685092e3f42095c2e30255013e02785d484ff14ac31e86ea84ef2774ae7899884eb0ccc5484253846237ba04ec09d1605083627491a31fe1)) (q (ReplayFast.packedGroup 6 0x81ca8a82fa823f05a40f29021104a208c3ed8f0f023e09e4171832d259a16340a18abb09fe2aca171c27902d207948ee8543110e2aec2a78ab284f34084417878f296a05a408f82b903fe40844128765056a09e20f2c1e520410a5620194ec84f31a8418b41e582d2047c15a882f0f1e05a4ac78353065a0c5c11c82b9104a1d940f281ff101d05a6348816904f20a1c0ff82e30d5e208c7878c4d052a2d6452d92a485c705a413c8c4d0e6109e6396816982d2408441288230ffe3c3c13c810d189a0944355872514062e2426f82fe82d3313414a8b9b189a0a540b4428b8d22296c171985c82d327c45ac873b021a2dda08fc169023e25c4196980f23b907964d5892b1431047e08f8ab3204220bc3c781e514064e4c53741e5a04220bc3c78825037e29720b4c11f15664084413882f0f1e0ad43998169023e209419393b10a36147c0f2810d14b9079641586f30eb220943b287ff13ce1d6c6a58201242e3c142d58761046d05a63448ac514060c9c4958a6f021a2e2428d96de823f408415a8295023e05a439981e5277a1474086979882d3047c14a9021105e1e3c41381690e8a1d0c26c828b13551d1631c863b15391d0e1458a9d124a4784554810d14310a2e810882f0f1e209481c832704020a2c5d18417148d05a63448ac516d6545c0b4832d0b1a29ba08fc29520420ad408f958f0e861ccc15a864107f2159c340867b0b8222842f88c3b2d551d0e412876509e60794c4a86cd0a3e08e450c946b14dd047e14a902110463c3c41287db056a037c39993ef0a9e192c8ee832d062e4b348e3814323aa45e433d83eb023d1cce417878f104a1d9455d8ba7064e52ca14ad02110463c3c41287ff0d56094414a87330e861c9413cc63314b609e23a1c8231e1e10dc9f74733852a1cb644182b530d90a5614a872d0e6329bc5b59543065223d214ac2b52042094414a810d0d564ef40f28b7f16c22494392472da042208c78786910d56091c52d91310c860cb48ef96af20d6150c2a7864b222a0a1c0ff8209254a35345b0937916cd1c960ae8ac5052a2e9a33ac2470c86235433a95cd0c551c8e24b8493092a1834085802e886b030408684348e3f0c84a8544358d221abc41281e3086a121a237ca930e062c4221ac1e3257a030437c83210d221abc4128823105a3c3c3fa843508de037438f87032fd2406458f471f94f24f7c5504435864210d454c8703022910d6190871f0e062c4421a8b128e3f2a4c21a8a9488df18e4237471d8e062c5238ac5ed00964842387c2b72d3d1c0e15b8e3c8dfb553c08a46f98dfa1be42e18703204220bc3c782510d5605643838a432a02262a383c6e930150a9615291768e07043437e470189265fd4a08810b12fd1bf619381e30c7647ba21ec53f0c8259f421e80910bf11be68108825105e1e3c0dfc28b207105660df815903fe1be41939021082e20920dfc15903fe1be406086ab0c724e7437e8a1514321a448108523037e1a9c814882d2ea61fd4b69829920fa500c2be46fd8c7205640ff852b065219b237cc40327a24f0c37c8a17132a100c34483590f0e5f143fb46f98c7a100c26ad3c309a91bde23f90748ddb604c1da46adac5e191c5849867005d1a7e374919e8c2f5d9c30a460d805a190c2e082450be5182e017897f2c0517e603d923e8be718a4b8f862c8be3471caae862a8bcb60ccbea455798961cb42ab45e184a604922eac5a913c1174e11681f68b4708b406392da8b33184c8cb457b8782509a13ec29b25ba09f22afc46321d618447ab455797de04dc67c4551a09219cc1f74037806e5662273c06921360a0a271c37d267a0fba020cb9d00822ea226ad3d123dd134603480e100863d22260c5350a6e5afa25cc9872e56265a259c0f3221205ec05044a78c1a57f2252cc490845110e194905d1255093e6c881f7049d0a66c1d8985038a269a145c3270c761d94b389572810f044c0cf86a3010d067e0cf97450d9e1294145811510d60a6442586f3074a197c4e0864b06774abcaea88528533067cba284a5010e0a2c08a811310d60a643258c07135e555c2219569138d0a6614582990229067e252819f13961a2c043811310d618cc19d8487277e204c4d7865f0c96301a252c99d0516045425389af094a521a253c99d2e96067c4e58201051604540898301056a0aa40af8ddb03c61464b6989c686770a2c08a886b03c614642918525138e27044c4849302160cea0cfc087051604540cf89c10a4611c431a81130c1a57ec154974b2db1067e99c8087939a0a2c08a84a5033e0a2c08a9333108e1f0c04389c312522712241c6a31f79067e14581150226120c4c4852503ae5d140e2819f06b21e1c24384a71395067e0cf9557068e371a253c6130225121e3458ff88907129c2418487133a0a2c089974b290e26bc08686a506020ad489c81e303fe057c30989ca894f0a2c08a84a58a922712243c99d05160454089819f2aae0d1c4d794871dba39ac2b890552a5e371a241c28b022a044c1f389cb090618444e6864d10aa0a62241c11307ce272c1458115033e26bcaab83471dba18cc735904b2a5e371c2b8857923350f9e3098c2885334e8c4e2428b822652944e684ef0dce3ebcaab92888227129432689cd0b72129c353828b1386044c14c89c682270a2c4e1811313890a2e252864d139a) (q (ReplayFast.packedGroup 6 0x1c481983330d321a7434d8d65068e06dc1a582a11ac63574173800919c1002e03080a300e2002c07580a500da325c0be8d9f030a0724434418580c203ac052806d00e2002c64b817d1b3e0764199818483b3232c0e4886081d70184037807101d6232c45b8bbf0ef61e1cb86886081d701b403880eb022a151c485839f0ed61ed489483f911fd03ae075818580de01c4191830d02cb1dec0a9c787206d03ae00580a503020cd4075833311b903ae036807106023232005c0a500c2188c795862501d6002c051815302ca4c7c0b895b51dd1059630f81850db61894458817d0d761af47408dbb0af23aea0a9c06101d601b41548ca2801703ac3128623231a01b40308f2b19ae01b498f83c1001605c2075c06101d618943118f2b263e19340b840eb814a01b403080a30c3e188c0758bb902a611ac0b28c850ada152433088c082cb018430f80a301d6054c31286231e5601b40bf8ced2aa2527c65e9203263e0594ada82de82a7188c0368cd30ade15cc66a8c8502fe1b6c35d8cda81d7018405186250c3e188c0c2817d231a1b6c45880eb0ae615c477786bb1de503ae6e58daf0ade1aec6e840a5814a188c052806100de01b430f862501d631cc4588d7281d703ac0a9918d00de01b463a415380c2463430885aa81d70294312861f00c201bc03680eb18de22c46b840ff80c2028a075c0a50c4a0184051857308e203ac45c92030a8e2312075c06d00e20b8a052c07100de01841548d60814701bc0368071022a232c04fcbbf0efa1da41cf406182a6027c051850500da01cc0388c9301d6018465a8fcb1d55018603980a300da027c03080ff199d018604f806d00e6028c075850520b632d40a9806102ca316c0fd8ccb014a130c65f81d900da01cc03895991925076603680730bd6333207fc1fb01fd054e03080eb013e028c0fd806d00e6031c282816518b6332c8098cb502a611941348cbe82a701cc0368152814707ec0758061013e01b405180c7018a118422e834b03b2076c0b28fa72562189434386a50d4609c40b8822f05be002a051c1fb01d6018404f80a303b25214036807120b6323c170921b209648ba170c07100da52140b28c51192e3cfc6488269898602920ecc09f290a03ac0ec903d0ebd076604f81fb03b1028e0fd80eb00c2027c036862301461a94351834702e256d411781db0016059413441db83f6027c037806d18e6076c63b40a38c4601acaea80a3255e214a134c2df04e1028e0fd80eb00c2027c79f8401304600ac13481652a4609c420980a285bf029403686dd198a130c62f427180da32ec6598c570986253c2a3894a84d307ec075809f00de01b46398c770dba31a416f8c6683f701842ae41db8dba31a20ecc06d00e2326c64b86dd191d054e66780ff8dba332a075c09f00da01c46c78247059a3232030cb0f00c2027c039806d00e20fe491b8c932366327a030c10d0a66027c037806d00e203ac030818d18ca5544634857b0a0a01bc036847107fa5e7463740eb83c601bc0388923022a037431a8321177e1a3485040a386660452030c643013e01ac0518ceb00c21a042df94db0c4a076a030c0a319d602cc299919f0c86054c0a7809f00d601b40ec94db07fe544c0ed82450c4600bc884803f009a1c5407580ff0d464c7c343924105c22f6c6568c7d18aa04c4030887e81ff190cada81fb01fe1aec1f041dbaf7e0a020ecc09f029e190c7f0807300da142c65a8ccb014a43ec039806d18b6130c25d8cbf19920f1466640a586662422051c09f029e190c035807300da01c405186810a0e142c6498ccb1bc6189c1208cbf1b565f64663924d03b6316c64084c32099028e32181530a66027c03580a300965efc101887d202a0ffc20f40a38c860a0c20782ac813f0254128809f01460294053806f00e601c413482710826248c4ac81150c6a14745df81d90efe19a489a441380de01cc0368071082509c60c0917e84d3060404a8533084e142404a806f00e22c3c13886a11ad235fc1368269053a55542f646a180de01c423888ff177e1e0442794bd123909c604a827108e215ee19988fe84e301bc0388d6904e249846bd86bd1b0d14268c694392a6110c60818866884f06040478095124618d45878533084e01ac0378071022a0c845df83330f02213ca6a817107fe16e42188c5d06b6150c692970511e110c6321806f00e209141248bbb1aca555436992b703c5109e035806f00e62ef428985110936124c24c854303c6182cb8a811488270bf43d7914b11fe247c7c78bbe85fb01bc038900d05fa2efc48542fd9f1601bc03984fa83630e2cb5a40db977e23fa001d5c30005002e6448cd90bbe3302001cc950dce002c277800301b61bdc213817b0a09036e29c81870861002e29c86e7294a13bca6f800308fe1bdc209973d07c20bf42bd40038dce13bc29c94df021232542b4816701b6002c0bd85a50b3e000c0d8850920c1036e06d8f7c801701bc036807118ca187c282400380060294039806d199232040058bdc8b5705c4037806d00e231942828f2b0c46318c63b85df18d60f0463a44ff91661a7481942ffa90e2372171c39f04f351f481c41e586fa25ea0d6c1ad11e103fe0b881e500da01c464c862301fd0796039806d199905a6441892d0c7201244bd411f823e0574211811f02ba44e43528301056a) (ReplayFast.packedGroup 6 0x14a424584a31f2605d2030c00b0006218402491270e821fe49f288c080070124194806f00da01c4001827904c21b340ba873f0f1a40e2001c00300920704432806d00e20cd431b816c80070124194800b0012000c035806f00da01c4352839f05521da43c58353065a0c0415a8d6d05f20bdc8878419266d0126001800b112201b40388049112a0cd403086cd02d90126052800300162244024889d0d1a0024039807106020aa40758e531c76078c30f9190814b000c024889d0d1a002c448851701d50186001800b1122012444e868d01d5012600180491152002c448832700da01c41cf87690f16506c42e40498006002c448800900da01c4373853509d63ebc44a8335227a05b2005c061009201bc03980a512b2002c39b8f8b22f2253a005c061014a012400589590a3e0ca4037806d02ea070443f40a5814a002c094819f02c20024373919f0a6a24ca0b0c1290a3e0ca4037807300da1a34891848d1f161f640e09731030904a619480090c861b9c024800300de01c409489350d1a14a436d8537123e5cc48068bbf1216082cc2c412991120022052c00b009202944ae80490652190c00486e7233e04a429a891f02d224d2052c0090dce002c037807300da02941948161233e14d449e848d0fb2070444241618652147c037806d02d205843a08175233e070429a8872833f01bc03984910a3e01b40388329065e51b48c087d9065a192c0e08663010d029628f806f00da0ca405287e30e8205d40e081858c860024094886e814b01bc03991230c860024373919f025214d448d400b830a1f84052800a830b012400181771149002e00188950c860184454804900121dfc426800b268a091c3258129039906069ac9860814b012400188a502ee1f84052417780de01cc8bc88a2814b1dfc0bb40618092000c037807300c2229427d80a50fc622543c0817780160124004800302ed018619480490012000c0378073224e071439b873f1f160bf43c684fb00c205de228830114210186030835482d301cc036863906fa28f43d990be82c31a2cc1c40ff856e022e123864322fa44cc281832d23ea18aa024c06f00e2022c07f91270e6e40345df873d0f661d042928329000601cc036914b02ca0124441890f0b664ce40b0404991fe012449341658d164c4207fc08b000601cc03680ff1106226c8a587af1e1e44c419680032032228a07fc08b0006225c005877b0f0e54440e4885c8117190c004800301fe220c024808b124625ac31c88a9065214ac345806f00da1b4c3a0817681ff190c0048165022a022e373965a8017000c0378071177e225a004c00b000622bc0048529128e14ac7c0892c8013000c457832900de01b4038808b11ae0e7c3b5873f0011022e0058003115e0ca407f808b02d2245c051877b0f0e40d207fc68b0d1a25ecbb389468117000c457832922da000c457832900de01b4004400b800622bc037806d12ca147c1948009000622bc28f806f00e61cdc7c584fd0922255a004c17503822232001c00300e601bc00587631f16002407f89648013002c3b4878b0ec64034001818111ae0c9c004806f00e22efc48b8637011624b451e894726f60c6a005c0030302002c46b4181830a2c3c001819f125a0614004806b00e601b44b281810a3a1f7c3d990c7048e18344bd81ad0c72023c20e837d128e07662748d0a835b06043ef87b30006067c496851d00e601b431a841d021a47340f28946833f06140018009012a27444bd819f12ca06043ee87df10021bcc6c781ff0c6646b432f8a6b02e1067e04a806b02aa3e0c8028505290a073c1f88ca6830b000c48b816582ca028a0c0c00300de01cc07fd17912ad028e0378071177d002600180a311ae002447d897500d601bc038888d039203fc4b2817d0ef2245a0bed1870212090c1ad836281ff000c4ba888d039201bc6fc895681d70c9c036807101d5028e001832712ea01b4038888d28361e1c3b2839e8013000c4ba800911ae521c2a489568013000c19a80a312ca0b4403790ad122e3ee40e4888c8007000c00440eb8c6e4ba2052c335014701bc03984fb203e55a2030c33511d90026052800900da01c415b80610d4a0c045fe834301460c74ac38c8c81471a941808bfd00de01cc18a80a31af1018600480eb029a0adc0528061021a551cac3807300da01c42ae80ff02fa072463c8c8319020c543118c7f0dba32120bec865066a05f207fc8cb11e2253c4ac854f290d03ae00482b710825a7c052806100d601bc039806d259a551418e9157065a4d642b194b7049a0434081810910a64094075817d01fe356c63085f9013505f6bef97eb10c903fe351817100de07245ef86b9035903ae037807306ea33945fa8d5b27c23612052c00900d610c404fc2b72755002604f8301001201bc039806d195606046bc409f80120184039806d00e20d1c04f88dd066a391c65a94071cc5027e030806f00e22efc3c0884f013e23c4a5e88e8813f01bc0388bbf0f02213c3be87690016232c9ef88c0801701b4038839e80130024005854300c201bc0368071014a027c17f40a580de01c427f88b6801300240058eeb01471a94035806f00da040c18082b52272319c1ba893b1f4500260058eeb00de01c407f800901460d1c46e83351ac9028e03780710d4a067c0e48d5515923582004c54300de)))) (q (q (ReplayFast.packedGroup 6 0x5de15b804b09664ae418e4175a6b244020b5c347296e05aa0b8c3f717c905be7b08581225d05b6345868d15dd05a62a3854f15e90586a208ab6825707040e289f4825359345d24101816602d45ec40db8b664b5486b8d4303fe0e5ca518f22819f2e9ca528ba0814f080c111824524a102961e28e50810b09bc95c40498c2a17441f0402380d6008c590804916e1008e03581e300460404551406b8dce13bc7d7404995f60372002d62f072e041c002849530f100161cb91eb000a50ac002852f0a8614341ff8397020e61e2002c107072e61e40838049021e346c1cb91eb0a5e043c03583ff06ee0ebc002406b805a14bc43e4049872e043c68d987905a662b41cb91eb0aba0b34165868702ba1aa431f840b043e0e6cb6680851d5a177c76486592c4a6132006c04913d2003404383332fee0d4c035878f13ba18d405140498092003404383332fee27cc34d928906a64fc40ae926d0f0e192c2a197b30ef65854aa092b680930034035800d010e26b481b878f0f0e0cccbfb89dd0c7a012450280a313d204344cc82770a56564c0b6866712f1028e34690b2809327740068087135a40dc3c385c32d6e012429389e880e30c9c2ea4049940a04344cc8049135900360388a050c660adc44780a3135a38140ae85b9014a029c7b080db019e607c181800d0d4e206c07a95290cbd036e0388a05014626b4702815d014a16e410086330d160c9c27094f4819f60b408681e2814f028c052864100e228144d682010c661a2c15b8327001a19c4403881b0a2e352c32f8f050db60de4325846b14960114bd640a580e228144d682010d1627747908999021a27a4293806c814701c45028633056e44cc196807303fe5f94aa789f30c961a6c7e786e080e70adc8998247211661746c78297055a0234c2c407180e2260c4d6407180e6277403885d703fe0b34051407180e20adc447815d2ff6197c4088f0f236e0cb48978319049a02940ff969b01e625ca052c65f10223c3c8db832d225e08e44098765101d028e31f888f05a60aac4f4974f0d1a3c844cc407380e2223c11d89ad014a266405189fb2b3a523c325839d00e627a2051c88f047626b403880a5133216cc322851f0146033c4f482cd22e902962d98645021a037c4f489fb0147146c34683270dd619c43e281ff266901ce3468529303901c644786370c6a26b411d89dc80df0df4b2e8813074901b6193867080d727cc34d80872fee0ccc93693f10a866084bd940499c5a2772006c2010c760c9c3c7876d206e0d4c12e8c71010d002e02b80530469002618180008007000c8c4800b001a0024417878f0eca04340368071073e22444958860801b0034123800900061aac0359131056e45f40879679009251d4c2e8f61020e0ba46c18876809300340048203056e01ac086911f244d0036004873900061aac037806d001a043444b8113065207040b7400d8ef6028a004c003025200240068049189a24f2024c003001a04a448d92bd10463c3c004877b00de01c43488bbf056a240c8998247014900364118f0f025200243ed877b00de01cc891804901b604ac006895d000601ac0378071040608245df92bd121625a415e8247065a45f46a0802f02a221e445284df1c6d003632180030d5601ac44182030412587c1ad95af22de0584ae5910f2ce61ba48b783f9014e01cc03895c70b06161c2c586ed1ea63e8c7268d0d1c92392c0068d9c82c30fe432180030d5653a479c96c082571dec001806f00e21a445df88ff048e029409540db80e601bc3ed91230ef6000c0388161050e247c58780da82c301cc03787db22461dec001807102c225745df92bd12160af4123985d29f1058644192372c0901260048c4d000500263ed806b00de01cc0b085b3001207fc0b49123009222e446285312b3a5acc14f91b101be09fcbb4404983fe1d9402441698eca01b4038825b117905863b2806d02c205a490b88bc82d305843b2806d242e01cc03787db22461dec03888b9118a2efc45b80df112218cc8b441618eca01b4038839f119d04a64118f0f00061a240b081710a4e05d409482b9119e0c9cb3b41298eca07fc0b488cf00e601bc3ed91230eca07fc0b488c50ef601c45df88b70252224431a9168825301ac094417580e601bc3ed81712246100c3bd8175000601bc03882b9050e25745878bbf121d05d6039806f0fb605c4891877b02ea000c035806f00e23134104819b12ba541c5df864b121e23e412382b72ef905d6037877b000601c46268691177e243c1238969014b0cb405241718eca000c49e82b903fe05a462688bc82d301b4038832704c5058620188231e1e1ec43bd8765000601b4038863902c205a406088e51e064d14481864b02e222f4193912a82e3190c1238663161e06020b4c0030f62058431c87db0ef601ac0378071177e240c15e816902e247bc295889d2fea055418e824d10a505c61938329117a2c3c44e4169800618e44118f0f104e1a2449a9571064e0ca445e828b02ed0586039806d0c72460a094c10301d75fd449d40a58dc24c54325961502e1018635380f505e200ba024c63700da01c412f400ba042000a004c2b90007000c0058049065201bc03688610382002445993810f0e1ce40b740098092002c001886103820ca4004806f00da0c0403088cb25ca5f4c45e84cd1182) (q (ReplayFast.packedGroup 6 0x10c418082b50d4a44e4101842d0bba5294a3780cf2d1a13344fb92f526a510b65d39289065a0ccc17b9515166d04e609483690272298c5af842d08632bfc2188443a60a2e9a218c5dd019e49545c7442d88461774a3780cf099a4a6a09cc12906d204e4211842d22921a2c20c8430885b04a4373842d0a6a467a216c12909de1b9c7d7868b083210b4218c633090e1e1c1a98e6d04ab59b49df8ad0827304a4a529149083204e45208b5d038a0cba09cc1290d16529420c86390fee204c1d28a6103ca27d2094c25506d22ea43458a67083204e455e863b04023c845b18129041a5e7c08b8f23066608e4c4a8b3a8253095409c8abd06d22ea431d868b14ce10649eb812882730954006825514ce10640e081390f120d54b7184508273095453383691752259c09c8063086212cc10284e90a6a0c0c0f28a490c9211fc1c884432ee512ce12a8b930d36299c0e08ba527ae50ac9ff8c9d122211467368b3a88630954533836908a22ea209cc25502720cb41999131167504e620c825514ce07041aa87851e1e1ca409c814108622e4a228d79f03c910c634d84bb0dc50e3e100823686d30da41058647086245d4083838f021e1ab2218c3690416620412a8369041612cc2288430896718d45c68b62886309545268431170111461b4988b085a095420c868d0fee211c228861314ce05745c993331b2e5eca228c20b25a90da612a841906d22af453380050c6e5e7c5c0868d0dd6205c3e2815d26722d8c79081ff283a0de49d64369ae4a23dc216841906d22a5c5208b490c6e609c228436991ee106431a84b3114e284c526868d277e205c511836914c912ce31a88f70862028c3c7845191ee10c4346861312564efc1ac81c5136e0c04bbc89f48863008c5b8937115d6495494480dd294a2dfa216d2c9169214ac526428b8d460a2a20ed037166d095621686410862107412a8691083240a4319863715720ae410782070b664ce41c997cf157602cc99d80971b0241fa218c431085a114432282b9040e083c20e82552f9658bc2d9922726720e4c0f1845daf9e5f5c6c04451885a1074b46820d240110c6216841d04aa4084417841f0f1e1be410690372c7910b612a8691085a5e3c5bd86ae885b10b420c91ee885b107420c84278d9a1a4497b8637152d107620e863308591076213841d189a0954355841923de145c228978f2c7a11fc2748391088610c2228c419140d110e23f864910ae13a413b8fc2886318542f3442d989a298c12a8b37204220bc3c796e313ed109e62680c107e22bfa20ed021105e1e3c41687f504aa1aac20e812b2a22045408993e5165510765198a612b42264212ac2b730da408441287650832625411c8255083a1b3412e841f946e5e441069840883b107481088250832121a12ac41d312a093481088250f8610640ff828704aa107c8f796b70b8a26942638aa2883f0804c20441d8d22107453186af105e27dc3c7892a883b1a44357882f0f1e0ae40ff8c4d08320abc1ac8a130382269220cc3290832299c20e8a630182408441586f31c5e0c9c50996270542192caa7811e8833107c20c8e2f056e109c1808a24884f10745088e2e883f107c1948a64883f0ca420f93051445107e20e832914c638bc15b830122721a940ff87ec883b38bc4c1841986520c9c5094413962a1544590440fb0a62912205c1592e8110062e08029049a0b0c17e96b326d10fd60f6828687e30fc419a82d101821a5c357906b105e192c3c7835327a25274194954f14dd0fc619a96e4875f1194851439da68e4dd21cbc2412a561d7a1b5c3212cd10d8e2998649012a0fd41c2843a86974f94006433dae1e4d9c986432f86b21e3c0b242d9890e15ac332408f8b520cf415986990436536416c87710eea1d4c40484bf0bc50226044808f12d20af493e917d1aa6054443a431bae0621b477d430d8c6a38fa17fc07900f6437217ec2c31d9d0b9e0ff82b885c7147c3fb42e186d661aa16fca571a7902eeb4397fc816f02dc05d856485830b7c5cd82c1189a05741058b8c85bf0b0416f90371662047c57c833506a60ca43818a5c85bf18cc160868b0b861e243c587850f1e209c3798f0f204219940ae864305be0594b3683291662297408f870285bf145c8c88b970ad6108c97e8af885832acc19382d3173618ec10082c10f0e1e2c3ff87652ae6105c37985cf04ca145c5ac866506f201f4320932485a72acc1698ab313e218dc16f8b9711ee2ddc0f1943c85bf18dc19382c10f1e23dc2168b7701462d62169c2cb02b90b06a4b903705810b2e15c81ff0d220aba160caf9023e2cc20a4c30102910a863199430853f151c7bb428b8b6232e4301427f8606396a13ecedf0ae2371a13cc2b9059a013a13bc0a72c7d001e46686f912d9000e001800684e3000c7ef426f800643a2134c00328e1098e00195e284c3000c389425f80061c6a12dc0030f4d08ee0018ffe80ab000c38c404f8476013c30785b10d4e0ec42fe82c12c5e24ec96a404f8c1e16c43538603258e1e8c11283b10b62183c30193390c7e58bc8b8804f00aa0d6c79f423b8c1e16c41ec86a72c5e435c07a8972846b152434d85191bf250a4488422f9ada38ec1838e4e83f7040c7e841e58c661a2c22141db8bca073614c86f923f506b661186f4833f0ba48794185a5b209f20c0d61302b9) (ReplayFast.packedGroup 6 0x208c7878ef708d6111c2b492bd15a22c5419a92fd08e60d5c2a181bb032e167413484e911ce2c820dec07d0d221abc41292bd037a29ec56f832703d3080420b41bd80fa10d434886331cde194c357882f0f1e208c7878ef7088e15a495e80ad066a4bf4a8b8357032e230c54b80d704d2239c09cc10d154504a6076807d15fe57a4417878f02525124a39412995fe01f4af4882f0f1e04a438f8b3682531c0c05640ed80fa02b4810882f0f1e06f40948c4d206e03b459b4129837a01f4810882f0f1e209434480ad025207a415c810d0212257c20e94492a2e04e432787f7065a192c99692af1e1907a60de812900fa4084417878f10561bcc412876503fe090c03e9517064e0cb4213825d047244bc0f4424383fe06f409480ad00fa4084417878f10561bcc41287650c825b0469f97f908fe4c6ca8b832d1e1a07a611e841c825301f4810882f0f1e208c78780ad1572231c81b8109151209e4556811f284a5b94a188ab7065a04a4bfc8f0c837b01f4810882f0f1e20ac3798825015a06f40f4810d0212040c81b826508f6090c3208d3f0716080454495292c4d09961008aa28487080454b41e9837a02b40ff923703d1076608581d883d307fc056807d204220bc3c788250f861ffc086985d206e104a0dec07d204220943ff91ad00fa1a44810882b0de620943ff8633235617242d696270cca1944329807d204220bc3c7882b0eb20b4400582370466035410e874f0e9a08ec37d957502cb0ce40de40db8b6618fc2f991b103d2307203ec07d015a036c08694a281b7090c55e82bf16760c8c06d8ba9040201f45b186390d1605947ae919d0eda104413242bf815a0b1406d8ba904862af4100807d16c618e434585272902510a121c0ad057e090cc2e42bf815a0afc162c10d17010afe59d807d16c6036c5d486390a4e1a2cb36424380fa2d8c06d8ba90c7207fc0a98b8129460df40068b930f92173a0a9c10d0159036e03e8b6312ce02b406d810d1702528c31a868d02a659b459d4153841616d40818647056e3d84c45976f04864fdc1d1818481b7036c34680051701036e0a98b3b157a0c8c03e923501b6057432686992acd036e2d9863f0556183c2f9823901b5054e31f80ad00fa259c0a4824d02a6481c0d0c10312e5054e0ae8abd00fa02b40868b8129461a34a408816829316cc31f90af2af217cc1559625225d01f6056807d1752274455e86370c8a259c2d9931d26720e4c0ff815d09020da4326865f102a206c3ab878f04661f2c04890371675024615e927d062e558418c407d858e2cec0a486d5015a054c3b28967034212041b482bf06e62af4162807d01221ba41cf97f9047225fc786967924fa20e2162c2c502910afe056814903420afc55e8373812a0bcc37442bf815a0b1c59d81490daa06841b48481057e0dca1b4c4792cc10afe1638b3b02921b5405681a10902054c3b2896724fa2c0c3748ed11b02057403e961304720e7a0d0c2c71676052405681530ffe14fc4b38379072a0e14b79897f1e1a05741e98369057e093418a81a10c965a8c214841f11f906861ca81530ffe259c1638b3b070a02b4786863303422af45c9869b065a1b8442586f318290afe2dc81490daa02b4b09831d21ba195c0a88c1f057e4d5a1b4c63302a61ffc9af42c782a61ffc31982c7157a06860568967034207fc91b41a18b9e0de40d042c78c82054c3b287ff0c6602b41918f310402352c132837900fa0b16bf186e882a70b140a98b3a81eb1a9c07a42c59026259c05681490daa0b1c1628369012210a420c8d4121ba25fc9d9838a8833259c056824d070a214a1b4c2c50832052436a80ad0a7e259c8fc8431243e0da412580c9029a60521b4c1490daa363c1b48abc8863363c55e83f702921b544b380ad083e09340c08c14883f1ba478d95c11f0510661bc863308d6158432e85fb0c965a8c0ae42c5815a18cc7b28abd08320934b81864b0c9a4abc0ae83d3295a052436a8967015a292c7db843d1bbe49f416294aa8833052436a8369ae060606325864d03010b1e02581490daa02b440985c312ce0b1c55e92b91a8225fc18e81510b8e3532163c1490daa18cc4b380ad048e35044bf865f22fa192c9154149ad7602b209cc6330c6e2ae2095c5171e8a4522094c6370c6a2a5a056c139025205240568611294a04ac0eb82a91b5d02b61b4813908620b1c34581490832107c5808abb0c661a740569497277e0804325878b11c651e220fc13908323814326841f09650b1e55c8ba7058e2bfa218c13902520da4216c3011f760ad4180946f09da557a0a4c13902520da45318a13085a288c1548e0502922992216c13914260da45318129290e3b4453294a505bd04e609c86492efe04a422894a5086204e420c842d09da4544bb884c3025612fa261c431025211441a394a5085a15740eb8611212213b46e98dcf19f2371c25d904e885b10b40948451294a1064261812b03c60cba261c12908a252940f1842d0c6610c43458419277e288a25fca2305be49c2228c129086210b409c841908a2193425984bf26465a848fe44bfa60a28a2259c633090e30ca228c42d0c6610c43458139025210645328b01066a49c49df93830a864c8cbc4443182520da42118129227207fc35282b5060210b420c94a528de13b40f1815e885b04a41b4841914c6))) (q (ReplayFast.packedGroup 6 0x1254086909104aa4c8c0eb82650906184436a8f5104860d1c26582210d1618cc00781152cea05140eb80511b8a0bd44c9400f807608f447b96f509da043412a9323072248a424a826509061b5412182212122008c0dc800e84430d1c0eb92f523f65a046e241b9aea228c4ba2811b23b5003e11e96f50046151c11e84ed04aa4c8cb7a80230a321a2c1c8810d04ca18447a882cd0c66075c01d90912452125424186d50486132c1a381b90a765594b1f86810cfa122479783eb086610ec23c89bf00d208840078e1284cb08f42768255264600ec1c89091021a5bd4914849511ee09943208242850b075c8fd8dac84cb008c26582650a8e0d1c0eb82852aae41cc82781c309ae3732142c1d71dae371423591fb053e5032132c34703ae0454b3a81451b8a47ecb75940c828b008c92e82df17d205144da8d5884ab08f408684ed2dea14ec2ae87170dce11fcc02423d80760a1412a8435021a3e0411e826512b65d9c8ba82072f96489a12ac285021a0952142c6410a760e44ab291eb0d0a13a442d810d007645041064269868e0c0c6db8e9484cb04341c8870709d2083442d8649048509567c0855d007650ac18185e503ae36ea121c53b2aca1004913423d87e220120edcd391b8a04c461e403b821a08f40ed842d007611fc383423d807608f416683912bea0f5caf3423da67200ec1c8853b075a0f5c25b82852be9076e01d847f0e0e025ebb384ed012751bc211403b80761924acf8069072214ec0499773047a0f8c2768616812700ec324959f012614ec1c89565012e09dc25b4097820e0ad42559786807700ec1c88f7880771904acf80690076025c1c8853b0c8210cc1fb922909da1a04be68255227d025e1c8853b0c8210cc1fb959f00d2559404b8fc3008a46ec11e83e307ee14ec1c886412aca01148dd8391020e61e430a409780760e4429d864108660fdcacf80690d0244fc255826480770e4429d864108665594acf83f700d201147f7803b245247ac8dd91c7021a4f6c913810703da61e40ed8d9080771904acf8045072214ec21986250c4655941fb82430cfa125c498908103e6043402280971fae43ec01d4265af9a09561d783e8848701145f1423d872214ec1df9784847707b42f941bd8a62008a0d9c2af1525066e15c8e851e59055e56d94970e3e11ba0a9ca2702a607044dd415387e24084417878f0d22289c19491432072066c53f4129865a5b92067c981165d02fe35286c48177156c0ab80ba815b22ec68f40ab936a36c203ec0bf1e11008e03e80ab004602b42ee812915fe5294067815316fa2e3c9b692f5099e52244fb412980fa02b4a5288f7037a0cd434e81e3036608ec0948ab684770cd40f19487311a4cba0dec02300fa02b4a528afd036629ec31b8aeb03c61a34a1789b6815b008c03e80ad037a08ec11e83e714f508f6011823b00fa2c0432689b7037a02b443881c915fa18fc64a423b80fa06f4056930504760f9c55d423b80fa06f498280ad290e18fc64a8b90837b008c055844315fd008e056807d02060c0415a91390d4a3f44027807d0602008c3088fba804702b405589f700fa043401183010d4a564436492f51742078c2668b8f26a607244a9415f8c265af2055c0ab00fa02b4086802302be06f489c82090d4a0ad4180823b047a18cc08181ff017221dc24484e2847b02b403e913903fe0c0415a86a512422c54bdf87ed22624454123864306ea2d841a08655217902ae0de815f015a02ac3818ad0837b1a2c05581bd14f618ec100832702be2b44a2182b7015a08f41968319225e054411c94af0ece1db4400881b0b9e19941bc840d08d6093421e8ade847b02ac0de8a7b00fa3814580815f15a20adcb4f863b064e38cc32585b9263d06f6056807d0b860cfa0afc07d0b8602b40af833f0156057c1998305068e29ec10082a91755057e056807d021a06f4180815f03c613bcbe9415f80fa44e40ff8301056a1a94190815e847714fc32480952b860b849fa97c0837b02b403e810d2b86078c3198321060a1a2c12a41618c86091c4b480891f920a0209cc335082a521c32880d0815704e41938633066a1a7405680ab24e2114c0b380d1864e0d4c3c38765242e1e2c37987ff05b2352c0689454827304e431982d100fa079c326864b157616e40b082b72d3e4c7a0b0c13900fa18cc0f3864d15760aa419a82d1068e18447354139837a18cc09c80ad066a0b4434592892cda079c32581612cb21c7419d80ac837b02b4086807d037a02b209cc07d015a04e408681bdab86078a09cc1530c7202b4168868b2cda04e41be8703164104e61688335251218e4345966d03ce0584325813882c302b43818b38827301f435186112b2204e495387ff10260e9437e413980fa1a8c30882d10b4e4c7c300829b2bfd04a62b489a5155a41f40b084d7122102461b4809081db02246c7407d80fa04a407680ad20422094415882f0eca1bcc3c7903702722b448638a7b05ce08f209cc07d204220bc3c7882b0eb2002c41187cd0ede3c3c41287c30d2204a40568167250e0cd49a292fd292e51cc1ab86510ca61b3c36881971dee15cc06b8269047609c47fe8f950236136433b84c9213212840568c4d027104a60768129037a01f431980ad0d2239bc325911500fa10d434886af10561d64005882f0f1e40dc3198e6f0ca6) (q (ReplayFast.packedGroup 6 0x40844118f0f104a1f6c15e851b0a3a0b7c17082a515410b86bfc86410a72153c7d9832d259a0c5c0a1814d049a092c8bc893707d6377c21c42df854a2a4a16cc1552fea0b1e17e885282af090c1628691013e1abc417878f104e170c95e97c500be1a2401195712052146c0ab42c5821a090e12182c5001e124c06085c3050e07fc7ac86a7204220943ff811f0f3247aa162c2430b860954c4a800f07e90afe1bc957125c6008a121c243054a4084412805f0b865314bca82bf274e267c50692f115290afe5a693ca84870a94810882f0f1e20ac37982af30820ac429482432c4e192cb9742b1941e24ac4d042af80be3f72152d021105e1e3c41287652a2e0cb4a58912e84cb4354ab88a9884870a8450c405f84ca017c1508a8e80bf017c13297492e96137c92c82432042209423d97570a7e1a443e186d10212040c35884a300461224ab18de084cb017c13297532eda137c3679021104a1b4402f97532cba0de423d97410f86341c33c802284cb090c13282b105d2040c02f8109213a408441287c3056a1b4435582a510ea004c9c582af00450ac602f8243204220943e182b50da21aaca488023054a19e4157c32714390a9619394be84cb042412182b50d9e170c87781ff042207ac9ce9399023d090e2e186ab01820c0c12182b7013e3d84b14930f009608440f893571a02031c1524243832e556202fc5c3001e017c086840a80bf1a4400786cf0b8613a412a82430d5e44b4086882506f2017c143425589d2003c2588015021a08441434243801e170c00c810d050e4ae4c4a9258847f5d5c378423d8c725a2a11dc3031c9d065e31986971dee57a4415875900161bccb13882f0f1e208c78782d1068e030421a844702ce15a416886ab066a3ecc32983570376065c06b8271060626d48489650846b0e24106d62f181d05e6007804b1a1600b42e0823a81bf542c570404181be008c020820d056e05e45ce826522ba45f2106cb4501be2e74bd1926c82f3037c011851d0a362db40078b8a80832b1c193804114e2037c011810d001a2e2c28d848d301a457c2698b9c82e70c9cc0694428083059c0bc8173008105e606f97a302ce037c1218b4502f218c400681c106520d6412382650f0a0604a6b4179801a070406f80230a3e0ca41068d19056205e4993420d82ce037c4be820d008205cc08797712fb5010606f80410045083600681c106522e2c8b493e682fb436c7ca417980462ebc0e18b9d09ae08d20b9cac70c6e29c419582b7001a037ca7c823902f2003c0b98b8a82f32b1c31b8a7106562db4b00807f17fe0aa45da41739b2e2e7206fc0df14e208f40be823f058a037c538832904aa1e1c39c9169171605cc5639765041a05e45b64173821e037c538897d2eca5f6c083802d02e6050c305425581be29c41948358847f2ebc5ce823f065a037c53892cd02864c343a087f9069508fe06f9877175e29c419483550f0a3c3ca3f417d81be2d149938b9d04aa2ebcc3b8c9c81bf0abc4be80df058e14cc0aa91870b1a42b4431823f02fa15644a294d124f9037e06f8b6d158e5ccc15f8327168a1634196810d06a62e2c3c780a281bf0abc06f82c7968a4c9c12ac255206d0b16c0688832fb90afe5638305264e0afc0868c592ca50afe5b68527021a2e2a158c355107a54fc3c242af855e2ebc5ce85492032213c426878f0fea28140e484d71f3d0abe1969327066a2c3415e8319028625c40118baf140a07246fc8b9c853f054412381b12d6a18ac0a585b920bd09a6246852108110996196833512d22c3212ac3210f0e1e143c7877b1e1e53540ae85b904aa0fe45b697dd01462e2c2498ff5161a1a9c95a82b1173a0c2c34d814316ca1b8a12acb9d0d361b8c37085430c963bc48a2958d16da028c5c5424380460c1453880418a3e010211ec1c114090886345972883ab3a8474e84f51aed06e6c178a08828b51641a9411786860782049d4a50581023e3458f9680a3045c010800f011e150c2fb8145012601420a2d7090019024e0a281d480a3170c06095c900a1023e0108ceb1f6202dc0eb855d022e170c04995c92cea023c41a8be8822f008408a81170a6e11fc043800f03721bdcb9e90d11d3e420c4a8864123e2554a0dcc6e70371045e2a19021105e1e3c4118f0f001e5cfc0438117122a49a499d934f0c9628e4b97963c822f1b444b1947b1461008600781170042044c08a847f0b3a06ec8688f4303724084b9f8825105e1f0c3c783590da2258c51888ef24120de47bc8d271d0106e6c318b291666612451d4021822e008400781b9001a075423f859d0376618c19796052f3d075607c8a6d18a62e620dcc117001e4084417878f03aa06e42fb83332e1210ac92e41d5a04220bc3c78117001e05140dcc47f0b3a06eca884145a04220bc3c788231e1e17dc0a2924503aa008a0a2d6e314b1045e01085c3012500862e180c10042008c29880a900a24c8cb3a811503ae0d1cb43800f011e2fa4a3b94cf007e5f42047c00f03c61a2c4dc89ed022e023c4d38e6113fd01461a3800d060636dc01dcdb31f8e02aa010c00f00760d1c134932301ba075c08a96751b8a3a5417a8993004226e201dc4f3068e424401d847f2646167400683031b6e3f1c6d9403b899642441a381d7022a59d40a2400f872200ec11e88f72dea48a427680230912) (ReplayFast.packedGroup 6 0x2bc08680c0815f02bc31c808b0042170c3559021104a1ffc15a810d050e07fc2e489430b9e169c1bc91eb02563c440eb940d0c2a36f2095c08b021a0084091c2cd050d02be319802101720a1c0ff9021104a1ffc2e485a70116001c32180af092a124c2f9860d020b01e4b1f40af800e190c319802101720a1c0ff9021104a1ffc2e78379015e5ce43368517011612dc36d86ab09d21ba2080cf71237502e6086808a815f008404586ab000e190c12380b9015e10d45aa9021057a20bc374913b21ee28fa057c0070d22040405740b9800e190c04580210d2a02e429a8d3f0202030433a84e9161e1c8c92595ed0c1a041460f4101800e190c0458d3f048e008415e93c726d645f40808b0f01121c8c07681510c1a4ebc0258de11c1d04060458021050e360c0ff9865235502e6003864301161aac21a82bd12d21ba48be832d17c243dc095814328da008a057c7030181022e04580c1000e1c0c810882f0f1e02bc0458021032e40dc56540af811603040038703015e1a44357847b104902be057808b2fd20c8437840af811602bc0cb8acc815f1cec043408b8042001c81088250ffe02bcc3a86431a7e022c11e873b03fe0a1c0768086811761d405782b5000e190c045802105422c6c2dc8633204220948b48a2d10561bcc3ed80b90046146cb138b130c96153c8c78efc817300841508b1b0b721a9c34380070c66190c69f902110561bcc355853324c21ba405c97070cbe192caea801f06b60904bc940b98b721a9c343814f25625b0c88b408b8d22001c321902110463c3c41287db00420af44b4824722fa0cb40a1906b23ba192c2a195d50c560fac8918023161e022c0ad8287041221f2057c0af004202e45889021105e1e3cabb80af004202e41998b1081730a845a7800712d24464aa740af820202bc00390c50c6640844118f0f104a1ffc0b040af82024084417878f015e02e4150812281730ad4084902110561bcc41286a70da21f6c0038321120a589c32586430b72575488b868707560faca70848909ee008a057c101000e40844128689104e02bc01182b5021218cc3ff86430172055c2ee937712860de40ff8103045221d40fe97c310a5055e08090210d12209c0578023105e1e3c0918007021202e408191a9014e3782091d037164d040601086330d56408441287ff104e001c344828703fe17244a185a7020208241018123015e49fc3fb802301f214ac9cd83ed113e1a4a091c963020300843199021104a1ffc14381ff0b92169c4a180070412080c08f86a72f4e28ba06cd01b00d20a0a028c0b1020100de1b182450bfe00ba010c00f000e408441287ff0d56008406c8037048e01441bc812307f2055cb7995e482af008c007902110463c3c41287c30ef61ffc003864925464b5c2d4835d164d048e0038649204220943ff86270b4e4b5a028c5c30c2a048c88680510a6e11fc8434051801e075c2fb84f129d6373c028855d2b663bd2091c00f2b6a055a01bc6490b86185401b800f312e007c31585a70246055e0ab86e909e210841ef415788fe0f8c03482f2824719241bc84292186172a06cc6490b86185401b800f0ffe417c83d969109ce048c844921b0ebe07fc06c84f108fe0f8c1bc84290b96169c86e41238c92417cb4884e7001e170c30a803702ae53c483d82410c42188cbec937309e2048c7094037801e4abc6a08385022e13c401b4157840648dca3b4021800e4af415a86491a7e1a9c2dc8687014e044c0078021022e3d52091c64921ba09b47a9411788fe14dc1fb922c80434af415a86a70b721a1c00386490d565b0401091312d6a045c8be4021800e192435596c1257a0ad469f86a70b721a1c05381130aba003c0118489204213c4227802082272cd41d540bb848a45ea046c67b0acd005e00b864907f20d6c05d986f011a4c6202fc50d0045001e0ab902110561bccb819021105e1e3c41586f30eb2055c37c85690246100c003805f0d5661d40898f050ca619440e3847702ca07320cad2b70045055e02f8a07000e017c2e19445116a1a448108ef71cde47bc41786510ca61e3c1a983590aee035c13187bf20b2048e0918157021a4084417878f10561bcc3ac8825000e017c0df81cb2e063c14a8b9039088e035c23b8291032a07363db800b04b5072e81a8a84837f1ffc003805f0d1211ec3fb81cd224a3c120abc0070b864084417878f206e5112091c15700be170c0df8255001e13a400c8287257207fc0f881cb043a18e4091421da04220943ff86890b9e0de489682e30045048e00386310c7618a4542864b0245072e0df800f0b86072c31c840e83971a2402f9021104e20943ff81bf001e0a1c0ff80070b9e0afc11f8333145906fe0df9021105e1e3c2e183f1000e017c0e590351415072e810882f0f1e20ac3ac88250eca1ffc31d82011a96545c96f9039071e485c2e4841704ba08cc01a80d3010616b4144870d043906fe810882f0f1e20940df9021105e1e3c00381cb0a52073681b8a8683974084413822082af001c02f85c3022a0734816400782ae1be415781e30396001c50a852b001e2a62003c5c302ae1be415781cb000e078c3669021104e017c34487010046003c13241cb83c6148c28c852500464764380800f1419024632090c5039602420abc05f204220942438243058a42740ab82d90046))))) (q (q (q (ReplayFast.packedGroup 6 0x16fcb6d989d312e0f8a07cc117213a007c07c97c4822f0304003801f20422094344949d0fee18c4be28d3f01f302e40c840c180261aac30a801f050e001c97788ab01720b3478440af800e408441687f523f6526c97a857d05dd023600381cb02b20d2454d95491489007e007801f011a078c057408d801e007c00994770d56313430a80070c8234fca698f1f011a4804057cc4d013e40844138013000e1a240c886eb293a047c0948968811b14dc23f864107f20d6c7a9850d00d2160ca63401f8c8234fc007809f2042208c78788250026001c344801f023e565c04681e30fee02bc0cd9846815f004c00f809f023e565c3449021104a003c04681e30fee008c0608007171202bc39a40c18046003c0f19021104a1f6c0098be507d60b4c5c88efc811b004c04f801f023e003c320808d018216cc15c8021040e0e4c22e401f8d22003c810882f0f1e208c787801f011a008ca19864d05624fbc35889a28183001c9e89201032247ba046c641055211fc69f809f2042208c78782b500261aac2b3819b07f202347bc86810b8218542f88f532906599200fc0130182159c1fc85310d02007c28640c18d22003c04f902110463c3c35580230c9a57cc06080f8819f29dcad1954a818302bc3589433134d027e04f8c4d00261a44060958f019e5d8c54040cf8596027a060d391105e1e3c04f82b903fe3134009903b261250cc0dc892b1335027e00383f102a501f60038247056e44c418e908d065a056c97a91dc803f150c99d401380260adc08b4013803e004cbb5401f80fa001c009809f003e033c35580c1021a4854359882b0eb2045c848960902ce5f142b481ff05520c0c0bb8d0f046e002c1198e6f1dee035414784471b42064c0988270822f01f40038013003e5a0408b40c180fa004c00f80cf050e07fc003868907e229fc5718f21144d027e04f810d003e033c03e80132f8a001cb0493c3018240a204fc01f00fa033c00997c5000e1aac1ce86b303c65824095902729f65d1c04f82b726da008c97a830e8257001c9e893ca819f001c03e8013019e5a0400980cf003e045e3558347055208ea089c02303c64bd427c964f3085033e01b807d00261aac6618d9a80a3190478c93f91e1900de2dc82ff0166030c1258792803f007caa78657048e004c6cd401f80fa001c00986892d0200dc0118051003e54841f8949d15c62bdc31a935c803f014401b807d000e004cb409519019e001cb04860d0046596432185b9003e189c11c83eb0d5e20943bd87db03b24cb4c22854f02562bda067c0072d02190c35586e921ee033a07ac5b90536089c32b801e819f001c9ea80230d56044c97a839d019e1acc248819680a300dc009807d0d56003c07a8f330dd202540ab83d32cb2190ca698945022e014480282ad01e6116207ac023000e0fc45778691310500deb2c85b901ea5acc59a80371cc103d603e8013000e5a04a8c80f482573c0c5974113800e0baa07ac01300fa001c34480f507e22b5457196170c6a59b207ac5b90c86189c1ff95d52cb2214a009c2b50d4e01f42dc8007022606fc00981e3256a4f52009c0f500fa044cbe281bf000e1a9c0e585b90d0e1224b89812b29f6053c011849b0025072e00384d4837f01f400380f502265f142dc86a70d0e40844158759104a1a240e5909d02c206fc0ff8e39261e1b541198213039a427435382d9093a475412a834106860934afc81d12d8d072e00397c5204220bc3c788250d1253ec3fb81cb021a07c681b93028397001c0e592b525dd06fe85d800701ea01f408997c50b721a9c3439021104a1a240b08e39261e06fc0e6d3d103964ad497787f68397001c9e895212e2506fe16c849d09d205e20b0d021104a1f0c0038287021a0b6490a8023265a612cb894113801e19042dc86a70d0e044c08b81bf0c9605820dfd72f1ea9058603e800f204220ac37981910cbd044e03e800701ea40844118f0f0b72044c901864b24d2193c92d8abe8227190407a807d000e1aac2ae92f505525b0414240f5837e003c0b081bf2cb2190c2dc86a70d0e045c089849d0b7203d2089c0bb022506feb2c85b90d4e1a1c03e8007037e072c13b9214837f01f4b2c85b90d4e1a1c0038277037e4cb20e5d6590c8616e435386872042208c78788250f8601f40038277037e008c0e591170c960734877938b27de2dd20e6c6430396445c32a85b90d4e1a1c0df944f048205940b0965900fa3e8c0e6853917b225140c682cd1e3907362dc86a70d0e01f4b2c827702ca001ca4e81912795072e2dc86a70d0e596409180a700c105963438d532d6a072ca8d41618c8616e435386870912408403e816102ca078c0df819683975ad41239394837f16e435386870936596405381232351065e4118f0f104a1f6c003802325ea13dc1f5926b222d0596b2c85b90d4e09dc343416180fa59642dc86a70d0e122481088231e1e20943ed8007014e09dc08981e300464bd427b83eb24d65a8a0abc5b905fe02cc06182410f25053e81080070a8e0c3ca7d412b80fa001c1938abe82470424104828680fb09e4355860f060601f2082c4e9311103aebca98250c9d030600393d0817308140078122815f136c35988250f865c8a045c1032c5e03aa010c20f0571001e0038021011602bc3408495092602e41438643040604142f940af8116) (q (ReplayFast.packedGroup 6 0x124c0ae816109d247ac1bc85cd0bf6150c235958b256d055ec3287fc8177003c00bc1bf002e05c40204017839a06fc0b0851723e207cc44195cb29a602ec1fc802f06b6005c28681570a865bac0ae41f38b8606fc0e683f90c82058428b8407055211fc7bc916325520e5480080b323923e8c0f98e130c2a5cbc2dc85e92f5507ce8e3829b1e5607cc2dc86a72f4d05c600781cd0726523a0b0c17105da058211ecedd097a34ea11dc347046e59d482785450be908de7318d6f09ea39a211ac6812dd9016e2a3805a84670794006422992560032113c68d2cd905ce0e0800c800f001c0b94041800e01020c0c00703010276003809c800b001c002400d800e0032110c00704e90576003815c843b001c6994213800e0aea107c00730e108360038a488413001cc314207800e60c20fec0072fdd07c6003977a83b3001cbee41d3800e605a0e6c0072f3d072e00397b0837f001c9c241b9800e5cca0d9c00716e5068600394e48337001cb234197800e59520c8c00729fd05e600394a082ef001c9ec4171800e4f5a0b0c00727890566003892e82a7001c4a4414f800e13920a4c00716f104ae0038b328253001c5a84123800e2b9a08fc007153d045e0038b5a8227001c5b4410b800e286a07fc00715e503e60038aaa81db001c56140eb800e236206fc0071639036e0038a9081af001c56c40cf800e2ca2064c0071231030600389128173001c54140af800e28ea052c007156902360038a5e8117001c5154089800e295203ec00706f20df4020820b0b6e16d4bb74049862a4d5200fd52d0045004e249802280170af4343400780163134810801f021a20bc3c78007032250c2003c0490026001c03e40218c861704aea8245072e5aa2005c0890042002c0248013000e2a34562408980261a44357882f0f1e01240038021286601f681b8b428043022400f807d0a72004c00582b90b6618fcb1780490d56008410382350db65f3c05980c301360c0cba7802b2f860e6c91885971f8e61ca044d62f0016007c02486ab2f960c0cba7407d803e1aac7e686ab0016007c810882f0f1e209402486e90c7e4984011810d03c616cc03e932b03a65fa203ec00b0092004c3449273022a1fdc06f80cf0529002e044800b00fa4084417878f0092001ca7d81f12e25002e003808900261aac30a807d204220bc3c7882b0eb2012400f84030c823cc4a7d82a92d82002c2b4847f1cfe485474185970b0636bcaf880d7088a11dc3db826f066e0d4a044c2b900920224be5820d003d02260248013057218fc2d9821f0112036c016802b2f9e030c05783088113012415c8c1d2c5e007c1ff8c0e80fb043400f4049803e01f4b1782b9040e01240b88852809301f415c801f2c5e081c0d0801f00fa431c15c810d056e07fc2d9863f00261a248108825104e1f6c04680b52d9a0fac024814302aa008cc1191230d1e623c0d9851d2ae213f419393b6809301f431f80130b661aac00f90c72c5e023404584852d22074405890d70572081c15b8539011251440c69157059a214c01e811f000239741cd8049013f177c052408d80fa007c863962f0572022c01085390c7e026c081893b2fea0524125808d126e3cf49a1408d80fa18fc00f90c72c5e0ae404585390042026c081893b07361b6c046818d0b2e52ea046c6ab003e01f4863962f0572008404d810312765fd40a4824b004618fc1cd80132042208c7878207011216cca28814d1aae03241fd917106ee5fcc325872b252a0c0c7278ca927de2b72045c01f00fa431c0458023013e0adc04684db09be269c009943313fd023600f807d2c5e022c011809f0c7e0ae42668179011a4082045c07d0572022c00f409f803e01f435988250f8619e415b810d011b03744118f0f104e4f041f5953d22e1022603e801f218e0aa203ec0890552004c355861500fa09fa044c07d0e06007a03ec01f00260af486280b900fa02e400986ab003e022430a90c5011a0aa4126809f10a65fe40b040b980261aac30a90c50c8619041548161013f0b3472d4089802602243189431023d022600f90c500260224046824d013e5fd4429409f800e007c81088250fb60af497a91dd065a0c640a1810d02250236810882f0f1e20943ed8007057a007c18e8317028605440aa832d004641ac325862b1a9a0fac08591232a2e2a9a044d0c5057a01f6587824701da02248be93c7275e0544933905f20de43b41c5931b30c1007e009809f0172047ca18807d003e0a1c103962f011a1b3c05c80212fb64084417878f06a60cb48ac92cc817301f4626801f204220bc3c780b9206e552a05cc07d189a496403e962f0042007c1438207011a5f6c626801301d647ba057c0c322aa5f1a046c01f050e01f462681ff204220bc3c7882b0de620943b2808d06360a641ac408d80fa313404680132862563a046c07d003e0a1c3488c4d03fe40844118f0f10561bcc41287650d9a1b3c00994ed06364bdc9e79425152901f605c801f013e4084417878f000e4f0c4118f0f011a048c321977f0d561ba436d807d23de0a8c057852f032102be00393c300464cac1968969015d01f61438203000e527434880ff145e150433d807c8173001c81088250d12030407c80b927a21fda05cc013013e045c84e86ab0c2a007c14382b50c8602e44b4824706820d0c93389370cf6) (ReplayFast.packedGroup 6 0x241938059003e0014011851b0d1a002415b94ab03fe19c202cc2bd00b20c64196801f000a008c28d868d2ca6002202cc01f000a008c28d868d000e00240378059071217640ff806c80df054484e8425000d01660a8909d000e016449d931c80b3054400f909d02120162002c005000d00f63c7876d0121001e084803d0092001c84e809b003e01ec108810d09e217dc037409b8092001c36c805105520434684817709e217dc740407b805200b42e0805880df001c0048041003e34240bb82011c0500f600390b0801701ec1324007807a1904086800d0016074c003400b80de153c0048041040200f4320806f056e002c0a68049055202e40868151013637a4af8930f0b721a9c13886868137026c01e8641056e002c926804905520534037804121f23f942338585016a03ac08e810919f636247a6813118110476025808481d744bc317832d0b7256540ae40b9860658a472c912f26b243e204dc539007a190415b800b029a01bc36a817b006f00dc2cf403d803e0124004810d0046146c01e4091a932203a046c37d1a950166017824d1a9a18b423085528017002c17e953b00de600c011851b000d002e29c8049063a0c9418c86d50c3e186c005810900b257842cd859f08fa258202cc04906320c7414e953b0a720164046859528bd02362348e7680b30c6417e953b059e52ac0cf8852801754ec18c831d053a012403782fd1c2a02344a28463069a16242c281d1001619f467196db00b1002e30e800b05d258a2046c539244602d487c406f8a7201460aa81cf05fa0adca9d8852800f010434580090092001a01bd7a521f100260248009023e00dc320801e806f01240378009023e0aa40758037099a5aec2cb85830b26003c028800d014a05e4196854f203a3a1c6d6813107ba309201bc0490012047c07582b7006e0574944832d063244bc0a6824b137e014201bc04900de002408f80eb006e0f4c4a2808d08fe1672046c2b71c2a43e2004c009080601bc29c8049056e02348ab95450162488a046c049001202e419a814302aa1474048400980de14e402480eb001205540e782c6801300240ae86a70b72002c2448049057a01bc075808d01360bf4081831d3006047407c80412c520b9405294bf07de33fc3e0409b80920234196851d02860246a3680a4811b0124004815d0d4e0af41548635080601bc0758319062e050c0a8824d300603e4046811d00825b6c1be817b1cbe0d446d2408d811a5302004c049080607c400480b9057a1a6432692890cbe0cb440883191e1e055436f808d8a9e0292004c5dd05a2086cb44800880df1ba4037408ba8ca33da037c0492d76023487b802301da047c291806f0c9606cc04580a480df0124b5d8091036601ba048c04903e101beb5d808d003e43dc011848d0092047c04883eb22e201ba048c0ed2b4e4d42046c049023e18c431f806f821a01240768523008201bc07c4023809203e400f802302ba1934b8188111e1e4ccc2a781488047012407c801f213a008c094851d007a0aac60792768047012407c863702ce4ce40208139004603fa01ec04118b2001e100800680471a9c2dc800b009203e4011933908fe01040488f1901ee08041bc92d10119008e024801f01ba16e42a38023040e5b041549271025203fc23882f10d4e002c13b81211cf9008e02485b9003e03742a381e301f2189c325820729ea199c7ba86de803f055484e81bf0db6007c0f982fd039e008c34281cd06320c74017829d2f25008e0df820f039e0bf4024802304ca160c2c58255031a4e9401e809b196200bca5b80f11dce1314006420f8d021a0c45f826483e708fc1218294803f06fc00f8243052a09942339884803f06fc0e782fd021225fc0178f7f003d073e0f9824104c9052e03a97548093083c84e81cf029a054489880490626190cc2d814b0682012c43a92670d4e0a240b2414b8c8642748b088390295073e96681cf057a45f20e7c555041e073c1a1820f0a72063415b831d04da52aa107c20f037e1a7a107d17f053e1ba4799810d218e010413a8633041e0374b2e8813086e589a14fc7030a8e0af414f87e1109a44cc88a832d0c961b9214fc14309f60fac321829e8297052c47c429582aa06fc137428784060254324828685130254324810302124f24b7f802e850f5bfc429407f81b601fc06f405f82e2017a142c4d70a920cd41b6427f8b1203a413cc85f032909de22a855284eb146428e811284e313cc24e416389e6058a011c50f004509be288802284cb144c011425b8a2a008a12ac3f90045090e1fe802284830ffc011423f8ab2008a106c55b0045056e0ad802282ab055401141f38932008a0e6c49b004506fe299802282e314bc01141618a5a008a0afc4932f9902a626780a882af16cc0af410591ee001205dc0b3079502b632696b081531484464408d85fe4202045c4cf1a6d005e05d808b0a56045c0b0820d002e02b428b8105001a048c054811b0606070419a8d21088233ba045c0bb041a02b400b81610da20234006810501163e1c0578157000a0102082c49327ba04120abc0bb002e083424980ad02c21b3408293dd011651d409c8203021502b605d8161015a005c10684932f0102b60ae80410176083400b81610a2e05c42498157065a476427491eb2bda0e1c4bf80ac82e302ec0208017041a))) (q (ReplayFast.packedGroup 6 0x5a005c0770015005e002810d0042007c023820903b2010434580170da61e3c0119037015d008e02080170465008600f8021004606e40fe8017008200a4345805c8053005c020868b0666080433880ae8047007c0fe80410d16047c085830d0f1e08a2010c01f037207f400b80410d163cda00fc00f0009007687d8d2a801b004c02f400981863e6a003d61d006d001600280170046001c00680cf001259b481b864b0cd631643c383452af1003600380050112011c07c800d02ba1934075400d800a005c00380890652011c07c800d0552175c0ff86712672084c388400d8046010462c9436800f001400b80230d1a001cb3680af008e07f40858671102e07fc100815d0bae0102003c02322d2001a004c00501120ca400b8023019e0644198966c800f1e1c1144005803e00ac01180050012001c36881cb0642033c06f80c9001a0574326865f10261ffcb33807a801b622c020837d001a032415a81090202029c095801d0f8e1bcc32f864b0051001e0028009003e00ac011800700aa01b40108333251238cc0ae864b2baa00a202ac007000a002400f802b0046016402a808b01bd016600380050012008c0a980cf2cda01bc62c4055947a1bcc051878f206e032432f864b0c9a57540ae8029a9ce214a003c0050012007c01180f9023e088434694c8800b0c9c00f8023000a001c31f804118b200a43fd965310060644199808d01bd00a6002863f0082001c193801f02ce008c014865100aa149c06f833301a249b40e9405580820c9c0678129206e07a43c34029803e008c0148527032238ca014c0df066638ca010c0cf0a4e037a002c005064e094400f802b05a2059c0118021019e030406f868d0a4e028c15a96530f1e1db4154800d102e071c0ae86a70b721a1ca7a833706720c9c128864b03021b74328823504723cac708805504ba077c9f64021864e008c81b87870ef600843fb86670cd6559c02c8f00804340dc3c28f0f29aa05742dc86a706660c9c128802303a61a6c936956708a6192c0c080d10c4e3cacb4b860f0081007e015807d0046190469f96c108fe5fe478c801f00fe008442980291e9a0f547db402980fa1904011802b003e34fcb6097f908fe3c6403f802123760f4c0148249128a0aa423f8641001a09c408983d10b3a43d40d640218c8211fc78c97f923760f4c2dc86a73036195c4a280f723d20f641388255022643741dc83bd01760ecc106859c803f1904b60847f1e325fe469f801f108a020c30a809d012a008490f8c170b1e1344b7b409d82ba01042d486151a7e0aa404e88530c9a3a242e09691043e629204ec1ff24265eb2041c6412d825fe4607988080ff1a9cc53923680fb1904002402b82ce008c03f8007019e035c34681a10056072c06d8f3727d604e428d85270c96010406f825522e100ae011807f000e035c0d0930702ba0324067801f233e1ba40f3864b0056037c14392368057190c88b834703420c0cbe0802b06ce01f4745407f804601fc07f868d2cda146c293809d024501fe03f808305660c8418281a1001a05f40e9408385660c8418283470342008c006830317a61fdc41e8771037626d434e82db2ca101fe19093eb1f5208e4320818080bb1b4c3b687f70f0e080481b9217288601fa011c63300820294041805d004615a431a8cd080bb18d407681170c6a03b409480230d9a122c2a4805d06f2128405487c30cb6459a02ec0a50c66017402040ed8c66010404180a583e218cc02080a507e62f92011c02301da18dc31881f1000a18cc020822125124ce40ae40ed8c6601042d98197299a0914081820b2edd008e31b802303e203b420380a58c6e07c431980410b661b34318814902ba5b34326928904aa0cb411092cd2fda02920a4c1f10c664ce402040238c66010410580730106008c199928931160572041c20b3101014e17e893080633a4c7228149006213146dc924d1afa0c1c0e48114806330c40298bd50376075ca978167034a069c6be8d2901de0c1c8b58187022a3fac657870b0062033404180811fc6148c31e825708da456a0a4c149098a4dbca974149a49a0c7c8484121855208bc04340498a9e0b02023c049008e0af48be81211b1e03cc02581488243011c024812082930af48be8247278e4dac3218d3f10ea06c493381e10201048615e917d048e4f1c3218d3f01e6447c022802f10ea100493386a702c9011e0909131296e012412386431a7e05249559387008e10046a0897f005e03cc8be4149848e3632090d131296e43049d7411daf7a2102089c1bd04aa10ca075c17310e1024615b8090817304b4b28409b80520b0c0f781ed2cf22fda048d67917ee0c72036c19b02b1016611c8180804718d406f401f803e18d429f8159003e076403781f0803f008c03680590a7206fc36c80050a7a14fc06f8115019e1a3400f826880470ccc0368059037e008c333926f0dc5008e28b900b004652e2045c2270251008e28b881d1e1e402c337802280db016429c81bf0db2001429e853f0a2e151c089811501ba0ccc34686351e6d016636c80050a7206fc03685470db2001429c806d039614f429f81bf0642037c067808b00820df402c800c81170324037407b808201be105831080db0c8408a405989ba022a011c5170db23cbc372864b1fa9001e002863f000d007e26e800c800b) (q (ReplayFast.packedGroup 6 0x19a037c0090bba08b40008df50bbe094c0b58e5080db012400385af00d90126000801d234a01c40364047808200242ee801d008e1964062846708ca04b49468e94808f00242ee806e808300242ee8041008e0124037d3590cb101262ee801d0cb25f6421f846108ca3a447478e8d1d2e0d841e883a91d1632843ce404780120074003865900925f649ac846700ed010684880090bba08b4000801d000e010467580b700de01ec74c8d2f1a2a16bc75f91951d5e0f740929113008d01ee0008057003a001c14785df00e246548d28d2307ba0f441eb9101024a3a6c754845f008e034c4ef8ea703264482038c01d000e16bc1e28e9680df00242ee822d000200740038175009246942318e9729ba0f04a3040418bba0074003804100da012403780711d823b1c2bc83c11d7501c62b885731d860f0475c406f803a01bc1e0807100ef3a54b808e9280e30024a5b834d055a06a472a406f8012007474b8dbd03520d32036c5dd2b6a00741dc83c5077e0f1c0368e971b7a433c72d406d8376001c7638ea31d6a30d46968ebd008a112a020c0090bba08b4000801d000e465493a8049234a01041eb80470ae63aa42ef8ebe808f00748d280471b6a433c72840478bbe36fc8678e5c8083000405e8571069a06a46da85df1b7d00ee00080bd24ea12ec2d04009800a011c0618297008202cc00e800726520d1c7b082b722ae04740ad909b0096055408884ed0012131401d92891cb6184402f4047800a0074023806b8c223a5a023c01d000e002474a80c32652011c944805f93fe1524160404985824c1c57a40418186001c02f80412652011c022c54f00890106002804100be07d400082970436396c308804880bf030c0638007254200ea023c01d015602e2020c0c3018e001c95081690077007474a82971cb100c6024821b02d10076002832d000e007435282b505ee0be4018803b28de088c308822509da02fc92686d50dae44e4bcd927b21f6598c429818d018a0bc47d191c88077001400e82b5065a1a9417c8005084600c600282b50d4a013c30988f7017e1b5490281fb2f35007601d904f000a00ec02086112cfe001cb3a955709ae04bc4c7801d00620f7401f8f6b1cad00c600286111be230641e2905f0bc1007600290910c22263c01d812f000e59d4aab84d72cfe0cb40258047003a192c82f8e5709da2f04bf4401d803a395c04f8e5c803b001c8d990cb209641bc154803104e65b442b2825107a20f141eb85df003a21642b98ea8808f001430883dd07923d34b4880bc808300ec82780072cea010408695572cbe5fa2020c03b20e6001cb3a8041000e075c6de40418386555a01dc005065a4b348978f6101e607b4025803b09da02840c1804102de021436d86bb1cb50106002909d12e6055a01dc0051ec2012c196912f03da4b34079909d007625cc3098d1b28121b2a01dc32d2c5244ba003c0050082001c1968f470c2600ec966912f213a03cc0f6804b2fb600bc0428c952f5100ee0028f47008e529430980072cfe5a0401d8e052a6900ee0028047000e5294b3f88df1e8e184cb4085a9209e1b9c78f82052fd2122c1c697fe800f001402380410dce00ec1a3964b296e0adc2778f470d8e184c33e805523fa01641e687cf000e14e40b0818b2abe5ea413b8850800f001402586e70db6001c042831d00bb05548ac4059800a13bc15b80470dce14042d24055856e0a9a01dc0050082011c72786e70ad213bca528f470c26412c83791cf309e0aa40968205192a1b6c01d8e932f52058426083b521f23a2c746821d1d29011e03580048083001437384ef2641008e0bd81d68037135c26980dc802f001436b80230d8619f429e80170a6a075c0b886a30d1e145c15488f7003636bca06864d0081006e0eb82c1003601c414c8dae8037075c00d40458a8e27b2020c51723f60a64345863b0a9e0c9c831402b855237aa011c0050dae008c363867d002e001436b80230d8e1a940b885350a7a075c47b853b055242449908107021e4c3c7c892b90136058c1a3802b098a0482015cd090792426c11d80b50aa5008e002802321b21adc256803f00530b24bf84023800a12d429e853503ae1b5c241853b095a0b3400b82a900520f84a1c949f21f6577439380228053001435b86d7090600a407d90fb018a511a014c0050a7605c4c2b853d095a005cb0082a90d6e0b3429a81d70dae120c89c82c9020e043c68494471ebe03149ac81f917ee0c6410c9557046d008e154802183ae093a00bc4b5002d006e8fd8dae802f12dc36c87cf0eee492c00b92cb0036626c00fc2cd0505006e00292cb02e21b5c36c86c70d9619fc35186a507b6061408381d72122131400097b903ae50e4a4f8bf7069a455caab9040802f001425b81710dae1b643e787772496005c00d86c7000a5dfc47b86a30d4a19fc68481ff04a242441018107244e0e6c1f097f32222426cc4e90250c4652dc5fb915703ae21648fd940d29de5424aca96eb0ade59d200dc2cd002f12dc36c801701b20fa200bc005096e1ddc92586d70906005c04c9111016a0f841da83710036001200bc005096e1b5c24186d90eee492c00b962b1d620a4c962906f07c20ed41b8801ba6420b2435b8686802f001400d95ed0db21b5c2418399007e012c0228eb105020a4c876906f076a0f82002c005020a) (ReplayFast.packedGroup 6 0xd1c04b94b7065a000441a806b00ca384c62781b722c1000e0028001006201840428089011a02641a394b7056e210402a883500f6000c36083c300bd000e0018eec813302340378ed8811b00140188001011a025e018870e812b01c461c4089800a02140188001011202361a3808b9daa1b0476c4089806201dc00280011cf61b0473f408580020b34002832d0062021414d912f2cea13bca5292dd1cf5021603780839bfe01f671a8231188a406c73f400380620adc4208055106a000a037c00500021b046fe8e310462017c80d8e7a80c30014018800100de0b34030807b065a555c09e870f259a016442f8fc701ce0194709407b80f601f461c807fa036399203ec00500f601ac0188347296e1c3c02c8835182626e410d807d188901ee002806b00020b340188071068e52dc3878059137201ec6ec821b1bfe01f630889fe80f708c48608e0c80e301c4002406b800a000416680311f8e01ac61c80719bee08c47328e291db2184496e406b80620d1ca5b805480c300c409a813300ce01c40308347296e01aa033c0671802038c6d4407180623f1c03d807100a901ee0188c1b2fd101de9318d8c80e3039c610406f80e20014037803100020b347e3909300da34d467e8beb2cea08c4a528d1725ba3412038c06f099a00c4036807100ee03c409690df20961674b3a8e6480ef00c467a8d3517d604dcaab4071ab76406c68b406d80020b241668031213a1c3c4208d0519fa01b411880b3016202d468b969317d501be0188347296e0adc38788411a0a01b600082cd106a33f41188bea80d70adc018813502660a9c033c8351801018609a813318723f1c6e0405f800a000462286c11885015e03382dd029d013e32689bc809700140b88013096e0e1c241855f2b6a0032024c4ed0009011e00284ed002d00be74f81ab21f1006e018800511ee0ca400d802f0092011c34589bb160a0704a528b0b0c9a353c1ac4047800a012419484ed002e003c02381c1137226c4295828c8093001447b800f0091011e002832911ee003c27693e9273e14ac28f9617294a2b946f38046805f001400d832911ee003c2768569038a14940eb802f27d2012631a863315c500be3458bc31376135c57b401b80360ca493880050a860cd4276801711ee003c017854f00921a2c02589ed16aa18e4483404b800a147c34e8335065213b400b88f7001e1b9c5ab908e809300144f78b951f6a1b9caf08b2f00aa167a017c0050a8613b484888f7001e06540a18047005e01249e189fd23f60e849b3938080930ca43458049009618e49df404b83ca275a024c1d700020b3419a852b13ae070408d835f19d233c4b198201296e0d3c54c80991b1a09ea017cb9516aa14ac0174047800a005c3738f8504fe167a017c68b16ae0ca49df401badaa150c2a3819502860cf2003c007006200bc06e925501ba15240f183291366006c9a9402f800a00c41948047136652940e08af106b219343c588710de600bc31a8976808f001419a94a5008e4c1c4f34047800a001c27794a5066a1b9c19481c102363e949c0835f0a86153c3c481610ee65c5c2cf82d70352069410d92cd164d010600286470dce082c2778598800f001c0f18031000a2ba419a93070125001e003832916ea00c401dc00515d2184c9f58b9f0c960a2c1604031800a0c040004007800a009c06e800706021a2c1948633277e07944d9402f800a001c18086e714f23c7c56d4027838a0ca4197401da76250d2004c6990d360b02001c0052de230bc3608c4502623522000c00321de0002001c00500021294002801d0c223a5c00280010c2202fc36a800903d6013c7c8977f00961b5c112802700060ad435280070062044472085ef005e629c03083b10b760f8c22d90bd2872052c0b29550806300140008611017e1b5400481eb009e3e44bbf804b056a03dc0804009800a000415a86a505f5000e0028001021a025c47b842c800300040018f61068d000e002800900020d341a3816b056e59e472d804b0c265842000c001001200c4116801d1c9e4b146f64001800200c40018009003a010401d90911a41010600e800700be3a5467582ad1c9d00ee002803100060b0400e84d702363a4c27688ad15e100060188003001208b40008057000e2c1c10a8217000e007472790ed20be412c83782ad1e860aa41338e911d3215940658db104a2390c22396e71d2900c6002801d00d5000e2ee8009003a010402380030cb24d6423384651b4d000e0238041001217741168001003a001c01d95b5006205d4231856529ba3a647498e8f06ca063c6d8828f089a3a2c0018e97079230aa018c0050bba0104023803b2b6a002400e80311ace4ab46ba8e8f1d2a13d412d826f0cfa5f9a018c041008e00ec2ee801d009200c47498d2109763a52018c009045a000414795b5000e4d641a683b506ca063c0d781a906de096c0ea80311d823b1c7598dbb079211340018830809334bc76484bb1d8900ee00485dd045a000400e8007234a4ab40ba803a808f001402080090bba08b40008007099a13b40f1804721220124036919507ba0f441eb812500de150c6849101087e117c0388d2f1d5e3a9475f8eb7074e00d42c8840525661eac37f879713be0e041c1895317f101c602b828f0bbe348c7548e9b1d4e035401a92b30f561eb437f825f0232)))) (q (q (ReplayFast.packedGroup 6 0x1840018535001a166c02a810d003a6014070806c803f006c1a380492126007400b8003096e004c3cf8d09009e31ea00dc015068e0124848801f19d6043441a801b17d2264a00fc00d012a01248488115068e31ec025802d021a153c90c95bf1c550056006853500c21692006c05f003e003400a83e507be00a608790a6802b1b54083839900fe00a4257838b0d0d003602f801f002a013c22b9281006203140969359016a0154ada800d01121e7c7a68038805700cc7094015820a017c04486d5000600ac0128079002a01d4086977f239e08440358dae8057041402f8089008a0434019802a80d70aa4652829880570aa40018daf23f600ac14c40458762003c36a810d244e006410198668073155c01c8045027a3b7a031c1c903ba453201ec06b007a192c031403d80d601bc196912f04720a4404b82b70c9a192c328807b0d1618cc03888f315020c9c1009443295e00f43b38769100e206c3ab878b1a963c14b35838f06b2103441487bf04c501be03580970c9a192c037807b80e22c2a037c07115020c9c03740718b720012035c06b2ab20aa41a3864d0c9601ecb3f9557000601c404e9675039236ba03dc07b161626ec001809d1b4602060e48b0480f739ac0388a8100df0d4c10087870f16105c470864115c901ae326864b00d60194585406b868e1a2c319864300ca2b5cb3f966d0642051428b86db0136007c02f8b070aea3b72032c6432baa01ec038961501ea5a5c88b406380664aac3318605048e45843419678803b0e1c001801d076a0edc87580a50f3d00767e3801c80030194000404da0220002017c085000100a60418000804701bc000401f80c6000200ec00f070e0414257804d003a007c91c80e921ce09e200fc001010a005c0058029000100760078387020a005c00e9239003e0004041808101d2000c08682cd21a21b6c87f97b4803f027ca1d401d879a04340eb802f0149000e0388001000600742ca908500c65aeca1d4003803e06ec04e81d70116008c28b853d0a7e05fc0188067259a01ac939975708e2000a035d7c527d21a2c346866b02da5f84b41817d16e9008e018808b013a4ca40eb80230536025c975818700ce4ca47c4806b1cd5008e000801d00f616e430395d100c602740eb86db0c061864994808b00923e241d883c70046040c13782710146384a045c001003a027403181d70312467a03fc2c90001007e00e8001006202a200ec001003a01ec04680890daa075c8658187003d007600e807b011a022403ec10d03ad007603d808d0112022c9948f890062019c0f181bb00fa007403f8a78803b0c9c00e8aef066a18dc5e6883c80fb01ec046808900fa4ca47c4803103c606ec05893291f120c9c0338e8309ba01fc4cd40b180f6023404580b10d1a4fa2058c9a909ba3a0a045c0010daa0b3493b407d80f6023404493291f1200c403381e303760374346808b00fe01f2045c32714fa01fe19a8e6a80fb29f431b939680431c9c010406d80020f8403783e2805b08ac116802d28b901a6044859e80cf52dc8834007800e4a24529405f8116000202ac463009f005c1da8365092a12da023c0030092005c0278047000200c416682c9021a01547e3883500ce52dc02f807f003641cc0368133066a261a02ac0011826302c03e8085011601c461086db20de43347a09447249e30046238c410bbe5032027c04f00aa0004034901b106a0b34018870f1f960a6c03f827b2a6a5a041008de4805708040154055808e00040018c45010a01c40188054800b4c7c00240af8abe0012055c4a7000902a60d18004814f60a4002406580ca0012052d6fd0009028e21780048143570c002409fab22001204ed4a50009026e8c880048133482c00240959f7e0012049c4ef00090236361800481171af400240898dce0012042c6b70009020e35a800481031a94002407b8d460012038c611000901be360800480c71afc002406189d60012027c00511ee000a023c001008e013c1668082809f011c73f8005008e018c01892dd053640ac7e986a3005a16f47e084a7009e0fa42768002809f12bcbd596bf11b60aa2023c04f008d01562d1815f2b09011e0028001059a00c430886b70d82011c73d8e0d0e1e56dc8c28d1700e204d4aab4047800a000416680310c221af482582a922c24b74096807100de341409a95571b1a09ac36d80470005013e002861100021b041188031059a37946fe904b22c2417c09680711c0233f409a82d5009d00ce16680008023024c0024003800a000c000803100aa0044030803300f6555c045407b80020b241668569012e4b340378e130046313c8378f7e80670724019405b8a92413a019c0050022000416680550ad2078c2bf87f10fe61f0c394813b028201ec0428ed517ae234c6fb8dc10d7e00cc0eb910902ce06240c38d7f0db632dc0cc80ef0c6203348ad825901021c2438287210e5e049c0a3805b0369021601897e923ae413a03dc001059a025c9668023253a362a030c01100aa15a40f1806300c201eca2b857e80f7015400881c900c101ae652953480bf000480d82cd00bd017602e92cc80c3000480d82cd00620264aab809700bf01bc73f40118022001400082cd00ca37fa008c00500be004404b800100ca01f202fc001059a0154018807f01290046018801080ab000416680050062) (q (ReplayFast.packedGroup 5 0xc9cb5b93bf102600f4b134005801600c4006800f001218cc34681e30062005453e88cd066a4efc0f281e7015a49cc50a864b1582025c7058004802b0024319868d03c600c426e81c91f324fa41b583290026282453a81bf00a1004e0e484dd0c661a7419a891106ae018c2a5854d0f0e1e243c284750ffe1f0c39487731e1e12a4251813f268a0dfc1bd86730cee123c32985c91eda077c130400f8d1a003c53f8abf050a2ac2007c00903c618dc19393bf01024fa2006c009055200c400580dd001a2bbc1428b74801b002406e81c903c600c40138daf011e0cbc507806702f64b34ba4400b80664b52004c049002e003c006800b011a00cc25b83870012026404b8899244d003e006800b0cfa0124046400b802612bc0118017002a002c0868009005e00cc007800d2a4a0f541c383bb0062025c026922703f236340104015802600bc08684af070e002484e9227020e07e404840138046005c0048033012e427444c9640801f003404a8023002e00bc00e84b70d0a12547e3800f00da2abc3cf83b4801f008c00b801d096e0024074885f001e00640128052801f008c00b801d01d2217c25b86850012003c82b8318801f002484e8ce2801300c400a856900fa00542b4800d020a0254024800f002e006c6848013096e0de4004801f2d0259fcbff86390c9a4e8c42387ff0c11007e0048049002a0d1c00f84d70392370a00fc015010e0c84004800d012a327408681c50971002600a856900363424848800d012a33ac2a1800f020a0d1c82780090dc6211c00f808713de274c190927e803f012400b8013096e010c5f4401b8092005c00a8347003e00a476b801b143e151c0094029803e016c00a401f802a0d1c848801f2aae0d1c00a80492122007c82784d70392373200fc0491dae007c01481da803f01242b4849f1dae3b6c6e28029187a034c00d83cd1d9a424401a803900ad006e13e8edc802b006cb3a801f002a0184006802d011a19f484891eb079e155caab402d8036413c00680952cea14d400f801500c201a40168a1f07b6004c07e80370186412c022401f803659d40308535209e00340019093003a12dc33e8685011a537c0868033155e434486683c10ba5006e006809500364a24160401b868e006c00f90910073003c02480390782470463d40398092005c006808d0cfa12dc1db823d1da5007e1a3853500c2007c034802d00720f340308ed3212208f201cc0610a6a0d1c00f8069005a00343e790910cfa004c0468037018643b401c83db008b08b401981f68073003404a402d80c200341db80af092a1f3a00fc061000616248498c7b08ae013a00dc01b003e) (ReplayFast.packedGroup 3 0xe018800500060274005800709a600448279288800f0024bf480a1000d002e0018005014e0104049809d00620d1c76e80090339000e0188003022a59d4004800501ba1a340f180312512002c37795fb0bb60e4c5b3400b80120374346832103c64a241a9966d0f0a18cc7878b05175a112403240038012078c00180090062002c5668285163d002e00481c900620c8420d803b065e2dd2001c1c9241e00240f18031068e001482781c90062000c567928900260b04c458b2e80070c8441d82c10006371a002c031055200140498e832122347409981351b5e3f1c61340058012078c018800b001a1a340078633000a))) (q (ReplayFast.packedGroup 2 0xaa40059557225e0014af7883705263fcc06c90ed00b204f46758c4e8017001c0188c030066406c6fd4007800e00c40158835296e39aa003c009000600ac41a80e5008e3f1c6d78031296e02d401f90252aae017402c92a1027a15cc7434005806201da001c005000600c404b8643048e01cc6c6989d0055) (q (ReplayFast.packedGroup 1 0xc04b9557068e39ac0048031012e000caab8087053641bc82582a925ba3f4c833809d01560a040f197e10c62582a002c0030062001c837904b1806) (ReplayFast.packedGroup 0 0x300120002001c031000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37189 : (runProg 6 (evenMask 217) (s37189,get4 s37189 0) p37189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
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
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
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
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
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
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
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
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h52 h56 h63 h64 h74 h76 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3778,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z877 20),(R Z4887 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1919,Z6788,Z1919,Z1919⟩,⟨Z2660,Z7560,Z2660,Z2660⟩⟩,⟨⟨Z268,(R Z4024 u76 76),Z268,Z268⟩,⟨(R Z1127 u94 94),Z5217,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2069 100),Z6940,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2961 121),(R Z7727 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),Z5483,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2325,(R Z7216 u24 24),Z2325,Z2325⟩,Z3355⟩,⟨⟨(R u74 Z683 74),Z4703,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1734 u36 36),Z5766,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2482,Z7366,Z2482,Z2482⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z4956,Z956,Z956⟩,⟨Z1952,(R Z6834 u24 24),Z1952,Z1952⟩,⟨(R u117 Z2758 117),(R Z7593 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4086 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5268 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,(R Z6988 u24 24),Z2157,Z2157⟩,⟨(R u57 Z3034 57),(R Z7745 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,Z4524,Z514,Z514⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5543,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u62 Z2360 62),(R Z7248 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3425⟩,⟨⟨(R u7 Z723 7),(R Z4774 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z5817,Z1757,Z1757⟩,⟨Z2504,(R (R Z7434 u24 24) u28 28),Z2504,Z2504⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1053 117),Z5004,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1981 7),Z6864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7641 u24 24) u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4219 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5293,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z7019,Z2204,Z2204⟩,⟨Z3117,(R Z7763 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4570,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1590,Z5570,Z1590,Z1590⟩,⟨Z2396,Z7274,Z2396,Z2396⟩,Z3458⟩,⟨⟨(R u32 Z770 32),(R Z4815 u76 76),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1850 100),Z6313,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7456,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3983 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u24 24),Z5029,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u71 Z2019 71),Z6917,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z7698 u24 24),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4326,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨Z2261,Z7176,Z2261,Z2261⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7822,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z649,Z4630,Z649,Z649⟩,⟨(R u1 Z1672 1),Z5727,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7332 u24 24),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3525⟩,⟨⟨(R u1 Z817 1),(R Z4860 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1866 100),Z6749,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2635 u52 52),(R Z7515 u24 24),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z907 90),Z4922,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1930,(R Z6795 u24 24),Z1930,Z1930⟩,⟨Z2664,(R (R Z7578 u24 24) u28 28),Z2664,Z2664⟩⟩,⟨⟨Z287,(R Z4031 u76 76),Z287,Z287⟩,⟨(R u7 Z1143 7),Z5227,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6968,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7732 u24 24) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4387 u107 107),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1469 u61 61),Z5492,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2336,(R Z7227 u24 24),Z2336,Z2336⟩,Z3375⟩,⟨⟨(R u74 Z691 74),(R Z4737 u76 76),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u100 Z1741 100),Z5774,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2489,(R Z7400 u24 24),Z2489,Z2489⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z4961,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z6838 u24 24),Z1957,Z1957⟩,⟨(R (R u117 Z2767 117) u125 125),Z7600,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4095,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5272,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2162 u10 10),(R Z6993 u28 28),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7749 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4535,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5549,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2367 62),(R Z7253 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3434⟩,⟨⟨(R u71 Z739 71),(R Z4778 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u36 36),Z5826,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2509 57),(R Z7439 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1062 117),Z5010,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1990 7),Z6878,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z7667,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4226,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5305,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2213,Z7023,Z2213,Z2213⟩,⟨(R Z3121 u122 122),(R Z7767 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z621,Z4584,Z621,Z621⟩,⟨(R (R Z1602 u96 96) u127 127),Z5709,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u63 Z2407 63),(R Z7285 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3472⟩,⟨⟨(R u32 Z777 32),(R Z4819 u76 76),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1854 100),(R Z6409 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2582 u52 52),(R Z7481 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3995 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨Z2024,Z6923,Z2024,Z2024⟩,⟨(R u57 Z2936 57),(R Z7702 u24 24),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4335 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1374,(R Z5464 u107 107),Z1374,Z1374⟩,⟨(R u100 Z2279 100),Z7188,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7830 u52 52),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z654,Z4650,Z654,Z654⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z7338,Z2454,Z2454⟩,Z3531⟩,⟨⟨(R u1 Z828 1),(R Z4866 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1870 100),Z6755,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2644,(R Z7519 u24 24),Z2644,Z2644⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z4928 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R Z6808 u28 28),Z1937,Z1937⟩,⟨(R u100 Z2700 100),(R Z7585 u24 24),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z291,Z4055,Z291,Z291⟩,⟨(R u7 Z1149 7),Z5233,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6975,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7736 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4403,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1473 u61 61),Z5532,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2345 u125 125),(R Z7239 u24 24),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3382⟩,⟨⟨(R u7 Z707 7),(R Z4743 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1749 100),(R Z5791 u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2495,(R Z7412 u24 24),Z2495,Z2495⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z973 20),(R Z4970 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1966,(R Z6844 u28 28),Z1966,Z1966⟩,⟨Z2772,Z7623,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),Z4194,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5279 u107 107),Z1235,Z1235⟩,⟨(R u74 Z2175 74),(R Z6998 u28 28),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7754 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z551,(R Z4554 u107 107),Z551,Z551⟩,⟨(R u32 Z1555 32),(R Z5554 u107 107),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u126 Z2382 126),Z7257,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3443⟩,⟨⟨(R u71 Z746 71),(R Z4802 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1794 100),Z5845,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2535 121),(R Z7444 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R Z3895 u76 76),Z88,Z88⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6905,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z7690 u24 24) u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4232,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z5423,Z1341,Z1341⟩,⟨Z2245,(R Z7029 u52 52),Z2245,Z2245⟩,⟨(R u62 Z3193 62),Z7779,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z631,(R Z4602 u107 107),Z631,Z631⟩,⟨(R u32 Z1609 32),Z5715,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u63 Z2415 63),(R Z7290 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3503⟩,⟨⟨Z799,(R Z4849 u76 76),Z799,Z799⟩,⟨(R u100 Z1858 100),(R (R Z6525 u24 24) u52 52),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2602,Z7485,Z2602,Z2602⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,Z5045,Z1112,Z1112⟩,⟨(R u56 Z2044 56),Z6928,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2941 57),(R Z7713 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4343,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1381,Z5468,Z1381,Z1381⟩,⟨(R (R Z2291 u76 76) u107 107),Z7193,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3333,(R Z7846 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R Z674 u10 10),Z4655,(R Z674 u10 10),(R Z674 u10 10)⟩,⟨(R u65 Z1701 65),(R Z5753 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,(R Z7348 u24 24),Z2461,Z2461⟩,Z3574⟩,⟨⟨(R u65 Z847 65),(R (R Z4871 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z6768 u24 24),Z1899,Z1899⟩,⟨Z2649,(R Z7527 u28 28),Z2649,Z2649⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z924 20),Z4932,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1945,(R (R Z6829 u24 24) u28 28),Z1945,Z1945⟩,⟨(R u117 Z2748 117),(R Z7589 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z295,Z4068,Z295,Z295⟩,⟨(R u71 Z1165 71),Z5261,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z6980 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7740 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z500,Z4416,Z500,Z500⟩,⟨(R (R Z1496 u94 94) u125 125),Z5536,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),(R Z7244 u24 24),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3388⟩,⟨⟨(R u7 Z716 7),(R Z4749 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1753 100),(R Z5800 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2500,(R Z7421 u52 52),Z2500,Z2500⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z4974,Z1023,Z1023⟩,⟨Z1974,Z6851,Z1974,Z1974⟩,⟨(R u62 Z2789 62),(R Z7630 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4211,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5286,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2194,Z7005,Z2194,Z2194⟩,⟨Z3107,(R Z7759 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4564,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5561,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u126 Z2390 126),Z7262,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3452⟩,⟨⟨Z754,(R Z4806 u76 76),Z754,Z754⟩,⟨(R u100 Z1846 100),Z6097,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7449 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1093,(R Z5022 u107 107),Z1093,Z1093⟩,⟨(R u71 Z2012 71),Z6909,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7694 u24 24) u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z5429,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2252,Z7035,Z2252,Z2252⟩,⟨(R u126 Z3207 126),(R Z7789 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z641,Z4623,Z641,Z641⟩,⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R Z5720 u107 107),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩,⟨Z2429,Z7298,Z2429,Z2429⟩,Z3512⟩,⟨⟨(R Z808 u96 96),(R Z4853 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1862 100),(R Z6720 u24 24),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2611 u122 122),Z7496,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4019 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,Z5212,Z1121,Z1121⟩,⟨(R u100 Z2057 100),Z6934,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7717 u24 24),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4362,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5476 u107 107),Z1390,Z1390⟩,⟨(R Z2318 u61 61),(R Z7200 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3341⟩,⟨⟨(R Z678 u10 10),Z4686,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1712,(R Z5759 u107 107),Z1712,Z1712⟩,⟨Z2472,(R Z7356 u28 28),Z2472,Z2472⟩,Z3589⟩,⟨⟨(R u65 Z854 65),(R Z4878 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1905 117),Z6780,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2656,Z7536,Z2656,Z2656⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z895 90),(R Z4889 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1924,Z6789,Z1924,Z1924⟩,⟨Z2661,Z7561,Z2661,Z2661⟩⟩,⟨⟨Z269,(R Z4026 u76 76),Z269,Z269⟩,⟨(R Z1128 u94 94),Z5220,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,Z6943,Z2071,Z2071⟩,⟨(R u121 Z2962 121),(R (R Z7728 u24 24) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4383,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5486,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2330,(R Z7217 u28 28),Z2330,Z2330⟩,Z3359⟩,⟨⟨(R u74 Z685 74),Z4704,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R Z1735 u36 36),Z5768,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2486,(R Z7381 u52 52),Z2486,Z2486⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z4958,Z958,Z958⟩,⟨Z1953,(R Z6835 u24 24),Z1953,Z1953⟩,⟨(R u117 Z2761 117),(R Z7594 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4087 u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1174 71),Z5269,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u10 10),(R Z6989 u24 24),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z3046 121),(R (R Z7746 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,Z4527,Z515,Z515⟩,⟨(R u62 Z1509 62),Z5544,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2362 62),(R Z7250 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3427⟩,⟨⟨(R u7 Z725 7),(R (R Z4775 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z5818,Z1763,Z1763⟩,⟨Z2505,(R Z7435 u24 24),Z2505,Z2505⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,Z5005,Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z6874,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7643 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4221,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z5296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z7020 u52 52),Z2207,Z2207⟩,⟨(R Z3118 u122 122),(R (R Z7764 u28 28) u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z599,Z4571,Z599,Z599⟩,⟨Z1591,Z5572,Z1591,Z1591⟩,⟨Z2401,Z7278,Z2401,Z2401⟩,Z3469⟩,⟨⟨Z771,(R Z4816 u76 76),Z771,Z771⟩,⟨(R u100 Z1851 100),Z6333,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2560,Z7457,Z2560,Z2560⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R Z3990 u76 76),Z141,Z141⟩,⟨Z1101,Z5030,Z1101,Z1101⟩,⟨(R u71 Z2021 71),Z6919,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z7699 u24 24),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4330,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,Z5458,Z1370,Z1370⟩,⟨(R Z2264 u36 36),Z7179,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7824,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z650,Z4631,Z650,Z650⟩,⟨(R u1 Z1675 1),Z5730,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2451 u127 127),(R Z7333 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3527⟩,⟨⟨(R u1 Z823 1),(R Z4861 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1867 100),Z6751,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2637 u52 52),(R Z7516 u24 24),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z908 90),Z4923,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1931,Z6801,Z1931,Z1931⟩,⟨Z2665,(R Z7581 u24 24),Z2665,Z2665⟩⟩,⟨⟨Z288,(R Z4042 u76 76),Z288,Z288⟩,⟨(R u7 Z1145 7),Z5228,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z6969 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7733 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 Z484 74),Z4391,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1470 u61 61),Z5494,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2339,(R Z7228 u28 28),Z2339,Z2339⟩,Z3376⟩,⟨⟨(R u74 Z696 74),(R Z4740 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1743,Z5777,Z1743,Z1743⟩,⟨Z2490,Z7406,Z2490,Z2490⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z4964,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,(R Z6839 u28 28),Z1959,Z1959⟩,⟨(R (R u117 Z2769 117) u125 125),Z7602,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4100,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5275,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u74 Z2166 74),(R Z6995 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3071,(R Z7750 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4546,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 Z1520 62),(R Z5551 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2368 62),(R Z7254 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3437⟩,⟨⟨(R u71 Z740 71),(R Z4779 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u36 36),Z5830,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2515 57),(R Z7440 u24 24),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3884,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u117 Z1064 117),(R Z5012 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1992 7),(R Z6879 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z7673,Z2825,Z2825⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5420,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2215,Z7024,Z2215,Z2215⟩,⟨(R Z3123 u122 122),(R (R Z7768 u28 28) u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z623,(R Z4591 u107 107),Z623,Z623⟩,⟨(R (R Z1603 u96 96) u127 127),Z5710,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u63 Z2409 63),Z7287,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3475⟩,⟨⟨(R u32 Z778 32),(R Z4820 u76 76),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u100 Z1855 100),(R (R Z6493 u24 24) u28 28),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2584 u52 52),Z7482,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3715⟩⟩,⟨⟨⟨Z194,(R Z3996 u76 76),Z194,Z194⟩,⟨Z1106,Z5037,Z1106,Z1106⟩,⟨Z2030,Z6925,Z2030,Z2030⟩,⟨(R u57 Z2937 57),(R (R Z7703 u24 24) u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4338,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1376,Z5465,Z1376,Z1376⟩,⟨Z2280,Z7189,Z2280,Z2280⟩,⟨Z3319,Z7843,Z3319,Z3319⟩⟩,⟨⟨Z666,Z4651,Z666,Z666⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2456,(R Z7341 u52 52),Z2456,Z2456⟩,Z3533⟩,⟨⟨(R u65 Z840 65),(R (R Z4868 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6759,Z1871,Z1871⟩,⟨Z2645,(R (R Z7520 u24 24) u52 52),Z2645,Z2645⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z4929,Z917,Z917⟩,⟨Z1939,Z6813,Z1939,Z1939⟩,⟨(R u100 Z2706 100),(R (R Z7586 u24 24) u52 52),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z292,Z4062,Z292,Z292⟩,⟨(R u71 Z1158 71),Z5258,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6976,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7737 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,Z4413,Z493,Z493⟩,⟨Z1485,(R Z5533 u107 107),Z1485,Z1485⟩,⟨(R Z2346 u125 125),(R Z7240 u24 24),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3384⟩,⟨⟨(R u7 Z710 7),(R Z4744 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1750 100),(R Z5794 u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2497,(R Z7413 u28 28),Z2497,Z2497⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z4971,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z1971,(R Z6845 u28 28),Z1971,Z1971⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7624,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4195,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z5280 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u74 Z2177 74),Z7002,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7756 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z553,(R Z4555 u107 107),Z553,Z553⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5557 u107 107),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u126 Z2384 126),Z7258,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3445⟩,⟨⟨(R u71 Z748 71),(R Z4803 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1797 100),Z5855,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7445 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5016,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6906 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z7691 u24 24) u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4235,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,Z5424,Z1352,Z1352⟩,⟨Z2246,Z7030,Z2246,Z2246⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7780 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z632,(R Z4603 u107 107),Z632,Z632⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R Z5717 u107 107),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,⟨(R u63 Z2418 63),Z7294,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3505⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4850 u76 76) u107 107),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1859 100),(R Z6533 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2607 u122 122),(R Z7486 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4011 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5049,Z1114,Z1114⟩,⟨(R u56 Z2046 56),Z6929,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z2945 57),(R Z7714 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4349,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1387,Z5471,Z1387,Z1387⟩,⟨Z2295,Z7195,Z2295,Z2295⟩,⟨Z3335,(R Z7848 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z675 u10 10),Z4666,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1703 65),(R Z5754 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z7350 u24 24),Z2463,Z2463⟩,Z3575⟩,⟨⟨(R u65 Z849 65),(R (R Z4874 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),(R Z6769 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2651,(R (R Z7529 u28 28) u52 52),Z2651,Z2651⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),Z4935,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1948,(R Z6830 u24 24),Z1948,Z1948⟩,⟨(R u117 Z2749 117),(R Z7590 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z296,Z4079,Z296,Z296⟩,⟨(R u71 Z1167 71),Z5262,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6981,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7741 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z503,Z4515,Z503,Z503⟩,⟨(R (R Z1497 u94 94) u125 125),Z5537,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2354 62),(R Z7245 u24 24),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3390⟩,⟨⟨(R u7 Z719 7),(R Z4769 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1754 100),(R Z5802 u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2501,Z7425,Z2501,Z2501⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),Z4977,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1975,Z6852,Z1975,Z1975⟩,⟨(R u62 Z2790 62),(R (R Z7633 u24 24) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4214,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5287,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2196,Z7006,Z2196,Z2196⟩,⟨Z3114,(R Z7760 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4566,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1564,Z5564,Z1564,Z1564⟩,⟨(R u126 Z2391 126),(R Z7263 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3454⟩,⟨⟨Z758,(R Z4807 u76 76),Z758,Z758⟩,⟨(R u100 Z1847 100),Z6245,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2547 121),(R Z7450 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3974 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u24 24),(R Z5023 u107 107),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u71 Z2013 71),Z6911,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2881 56),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4314,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z5454,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z7036 u52 52),Z2254,Z2254⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7791,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z644,Z4624,Z644,Z644⟩,⟨Z1659,(R Z5723 u107 107),Z1659,Z1659⟩,⟨Z2431,Z7301,Z2431,Z2431⟩,Z3515⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4854 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1863 100),(R Z6721 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2612 u122 122),(R (R Z7512 u24 24) u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4021 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z5214,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2058,(R Z6935 u24 24),Z2058,Z2058⟩,⟨(R u121 Z2955 121),(R Z7723 u24 24),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4363,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5479 u107 107),Z1391,Z1391⟩,⟨(R Z2319 u61 61),(R Z7204 u24 24),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3351⟩,⟨⟨(R u74 Z679 74),Z4687,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1720,Z5761,Z1720,Z1720⟩,⟨(R Z2475 u64 64),(R Z7357 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3591⟩,⟨⟨(R u65 Z856 65),(R Z4881 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1909 117),(R Z6782 u24 24),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2657,(R Z7537 u52 52),Z2657,Z2657⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R Z4892 u76 76),Z897,Z897⟩,⟨Z1925,Z6790,Z1925,Z1925⟩,⟨Z2662,(R Z7564 u52 52),Z2662,Z2662⟩⟩,⟨⟨Z270,(R Z4027 u76 76),Z270,Z270⟩,⟨Z1129,Z5224,Z1129,Z1129⟩,⟨(R u100 Z2074 100),Z6945,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2963 121),(R Z7729 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 Z473 74),Z4384,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1447,Z5488,Z1447,Z1447⟩,⟨Z2332,Z7222,Z2332,Z2332⟩,Z3372⟩,⟨⟨Z687,(R Z4734 u76 76),Z687,Z687⟩,⟨(R u100 Z1739 100),Z5769,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2487,Z7385,Z2487,Z2487⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z4959,Z961,Z961⟩,⟨Z1954,(R Z6836 u24 24),Z1954,Z1954⟩,⟨(R u117 Z2764 117),(R (R Z7595 u28 28) u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z308 7),Z4091,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5270,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u10 10),(R (R Z6990 u24 24) u52 52),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z3048 121),(R Z7747 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z518,Z4528,Z518,Z518⟩,⟨(R u62 Z1510 62),Z5545,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2364 62),(R Z7251 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3430⟩,⟨⟨(R u71 Z733 71),(R Z4776 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨Z2506,(R Z7436 u24 24),Z2506,Z2506⟩,Z3651⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3881,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u117 Z1056 117),Z5006,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),(R Z6876 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),(R Z7648 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4223,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z5298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z7021,Z2210,Z2210⟩,⟨(R Z3119 u122 122),(R Z7765 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z609,Z4582,Z609,Z609⟩,⟨(R Z1600 u96 96),Z5575,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2402,Z7283,Z2402,Z2402⟩,Z3470⟩,⟨⟨(R u32 Z774 32),(R (R Z4817 u76 76) u107 107),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1852 100),Z6337,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2579,Z7458,Z2579,Z2579⟩,Z3710⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3991 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1102 u24 24),Z5031,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u71 Z2022 71),Z6920,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R Z7700 u24 24),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4331,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,Z5459,Z1372,Z1372⟩,⟨(R Z2266 u36 36),Z7182,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7825 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z651,Z4643,Z651,Z651⟩,⟨(R u65 Z1689 65),Z5732,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7334,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3528⟩,⟨⟨(R u1 Z825 1),(R Z4862 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1868 100),(R Z6753 u24 24),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2640,(R Z7517 u24 24),Z2640,Z2640⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,Z4926,Z909,Z909⟩,⟨Z1935,Z6802,Z1935,Z1935⟩,⟨Z2694,(R Z7583 u24 24),Z2694,Z2694⟩⟩,⟨⟨Z289,(R Z4043 u76 76),Z289,Z289⟩,⟨(R u7 Z1146 7),Z5229,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z6972 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7734 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4396,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1471 u61 61),Z5497,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2342 u125 125),Z7232,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3378⟩,⟨⟨(R Z702 u94 94),(R Z4741 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,Z5781,Z1744,Z1744⟩,⟨Z2491,Z7407,Z2491,Z2491⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z4968,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,(R Z6841 u28 28),Z1963,Z1963⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7603 u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4103,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5277 u107 107),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u74 Z2169 74),(R Z6996 u28 28),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7751 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4547,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1553,(R Z5552 u107 107),Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R (R Z7255 u28 28) u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3439⟩,⟨⟨(R u71 Z742 71),(R Z4782 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u36 36),Z5838,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2516 57),(R Z7441 u24 24),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3885,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u117 Z1067 117),Z5013,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1993 7),Z6880,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7674,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4228,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5421,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2242,(R Z7025 u52 52),Z2242,Z2242⟩,⟨(R u62 Z3191 62),Z7773,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z628,(R Z4594 u107 107),Z628,Z628⟩,⟨(R (R Z1604 u96 96) u127 127),Z5711,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u63 Z2411 63),(R Z7288 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3498⟩,⟨⟨Z780,(R Z4821 u76 76),Z780,Z780⟩,⟨(R u100 Z1856 100),(R Z6497 u24 24),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2585,Z7483,Z2585,Z2585⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨Z2032,Z6926,Z2032,Z2032⟩,⟨(R u57 Z2939 57),(R Z7705 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4339,Z387,Z387⟩,⟨Z1378,Z5466,Z1378,Z1378⟩,⟨(R u100 Z2282 100),(R Z7191 u24 24),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3326,(R Z7844 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z667,Z4652,Z667,Z667⟩,⟨(R u65 Z1698 65),Z5741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2458,(R (R Z7343 u24 24) u28 28),Z2458,Z2458⟩,Z3534⟩,⟨⟨(R u65 Z843 65),(R (R Z4869 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6761,Z1893,Z1893⟩,⟨Z2646,(R Z7522 u28 28),Z2646,Z2646⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z919 20),Z4930,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1940,Z6815,Z1940,Z1940⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7587 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z293,Z4063,Z293,Z293⟩,⟨(R u71 Z1161 71),(R Z5259 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6978,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z7738 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z496,Z4414,Z496,Z496⟩,⟨Z1487,Z5534,Z1487,Z1487⟩,⟨(R Z2347 u125 125),(R Z7241 u24 24),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3385⟩,⟨⟨(R u7 Z713 7),(R Z4745 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1751 100),(R Z5796 u107 107),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2498,Z7418,Z2498,Z2498⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z4972,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z1972,(R (R Z6846 u28 28) u52 52),Z1972,Z1972⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7625 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4197,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5283 u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u74 Z2180 74),Z7003,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3104,(R (R Z7757 u28 28) u52 52),Z3104,Z3104⟩⟩,⟨⟨Z555,Z4559,Z555,Z555⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5559,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u126 Z2386 126),Z7260,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3446⟩,⟨⟨(R u71 Z749 71),(R (R Z4804 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R Z6057 u24 24),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2541 121),(R Z7446 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1083,Z5019,Z1083,Z1083⟩,⟨(R u71 Z2007 71),(R Z6907 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2863 117),(R (R Z7692 u24 24) u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4246,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨Z2248,Z7033,Z2248,Z2248⟩,⟨(R u126 Z3201 126),Z7787,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z635,(R Z4614 u107 107),Z635,Z635⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5718 u107 107),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u63 Z2420 63),Z7295,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3509⟩,⟨⟨(R Z806 u76 76),(R Z4851 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1860 100),(R Z6553 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2608 u122 122),(R Z7490 u24 24),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4014 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,Z5208,Z1115,Z1115⟩,⟨(R u56 Z2050 56),(R Z6930 u52 52),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2946 57),(R Z7715 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4350,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1388,(R Z5474 u107 107),Z1388,Z1388⟩,⟨Z2310,Z7197,Z2310,Z2310⟩,⟨Z3337,(R Z7849 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z676,Z4667,Z676,Z676⟩,⟨(R u65 Z1704 65),(R Z5755 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2465,(R Z7353 u28 28),Z2465,Z2465⟩,Z3577⟩,⟨⟨(R u65 Z851 65),(R Z4876 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z6773,Z1902,Z1902⟩,⟨Z2652,(R Z7530 u28 28),Z2652,Z2652⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,Z4952,Z943,Z943⟩,⟨Z1949,(R Z6832 u24 24),Z1949,Z1949⟩,⟨(R u117 Z2752 117),(R Z7591 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z298,Z4083,Z298,Z298⟩,⟨(R u71 Z1169 71),Z5263,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u107 107),(R Z6983 u24 24),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7742 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z509,(R Z4519 u107 107),Z509,Z509⟩,⟨(R (R Z1498 u94 94) u125 125),Z5540,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2356 62),(R (R Z7246 u24 24) u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3422⟩,⟨⟨(R u7 Z720 7),(R Z4770 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z5805 u107 107),Z1755,Z1755⟩,⟨Z2502,Z7428,Z2502,Z2502⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1049 u53 53),Z5002,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1976,Z6853,Z1976,Z1976⟩,⟨(R u62 Z2792 62),(R Z7634 u24 24),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z5290,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z7008,Z2198,Z2198⟩,⟨Z3115,(R (R Z7761 u28 28) u52 52),Z3115,Z3115⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4567,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u63 Z1566 63),Z5566,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2393 126),Z7266,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3455⟩,⟨⟨(R u32 Z764 32),(R Z4808 u76 76),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u100 Z1848 100),Z6269,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2548 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3975 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u24 24),(R Z5024 u107 107),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u71 Z2016 71),Z6912,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z7696 u24 24) u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4315,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),(R Z5455 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2255,Z7173,Z2255,Z2255⟩,⟨(R u63 Z3231 63),(R Z7792 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z646,Z4627,Z646,Z646⟩,⟨(R u1 Z1663 1),Z5725,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7320,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3519⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4857 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1864 100),Z6725,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2613,(R Z7513 u24 24),Z2613,Z2613⟩,Z3737⟩⟩,⟨⟨⟨Z247,(R Z4022 u76 76),Z247,Z247⟩,⟨(R Z1124 u94 94),Z5215,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2061 100),(R Z6936 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2956 121),(R Z7724 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4364,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z5481,Z1392,Z1392⟩,⟨(R Z2320 u61 61),Z7210,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3352⟩,⟨⟨Z680,Z4688,Z680,Z680⟩,⟨Z1729,Z5762,Z1729,Z1729⟩,⟨(R Z2477 u64 64),(R Z7358 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3594⟩,⟨⟨Z859,(R Z4883 u76 76),Z859,Z859⟩,⟨(R u117 Z1911 117),(R Z6783 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,Z7557,Z2658,Z2658⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z899 90),(R Z4896 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1928,(R Z6791 u52 52),Z1928,Z1928⟩,⟨Z2663,(R Z7568 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z271,(R Z4030 u76 76),Z271,Z271⟩,⟨(R u7 Z1141 7),Z5225,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R Z6961 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7730 u24 24) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4386 u107 107),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1461,Z5489,Z1461,Z1461⟩,⟨Z2334,Z7223,Z2334,Z2334⟩,Z3373⟩,⟨⟨(R u74 Z689 74),(R Z4736 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u100 Z1740 100),Z5772,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2488,(R Z7390 u52 52),Z2488,Z2488⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4960,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1956,(R (R Z6837 u24 24) u52 52),Z1956,Z1956⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7596 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4092,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5271,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2161 u10 10),(R Z6992 u28 28),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u121 Z3059 121),(R Z7748 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,Z4531,Z519,Z519⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5546,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2365 62),(R Z7252 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3433⟩,⟨⟨(R u71 Z736 71),(R Z4777 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,Z5823,Z1779,Z1779⟩,⟨Z2507,(R Z7437 u24 24),Z2507,Z2507⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1058 117),Z5007,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1987 7),Z6877,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z7654,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4224,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1316 90),Z5301,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2212,Z7022,Z2212,Z2212⟩,⟨(R Z3120 u122 122),(R (R Z7766 u28 28) u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z620,Z4583,Z620,Z620⟩,⟨(R (R Z1601 u96 96) u127 127),Z5579,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u63 Z2404 63),Z7284,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3471⟩,⟨⟨(R u32 Z775 32),(R Z4818 u76 76),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u100 Z1853 100),(R Z6357 u24 24),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2581 u52 52),(R Z7459 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3994 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z6922 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2933 57),(R Z7701 u24 24),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4334 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,Z5462,Z1373,Z1373⟩,⟨(R Z2267 u36 36),Z7184,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3302 126),(R Z7828 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,Z4644,Z652,Z652⟩,⟨(R u65 Z1692 65),Z5733,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7337,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3530⟩,⟨⟨(R u1 Z827 1),(R Z4863 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1869 100),(R Z6754 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2643,(R Z7518 u24 24),Z2643,Z2643⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z910 90),Z4927,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1936,(R Z6807 u24 24),Z1936,Z1936⟩,⟨(R u100 Z2695 100),(R Z7584 u24 24),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z290,(R Z4044 u76 76),Z290,Z290⟩,⟨(R u7 Z1148 7),Z5230,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z6973,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,(R Z7735 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4399,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R Z1472 u61 61),Z5501,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2344 u125 125),(R (R Z7238 u24 24) u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3380⟩,⟨⟨Z705,(R (R Z4742 u76 76) u107 107),Z705,Z705⟩,⟨Z1746,(R Z5790 u107 107),Z1746,Z1746⟩,⟨Z2493,(R Z7409 u52 52),Z2493,Z2493⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z4969,Z969,Z969⟩,⟨Z1965,(R Z6843 u28 28),Z1965,Z1965⟩,⟨(R (R u117 Z2771 117) u125 125),Z7609,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5278 u107 107),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u74 Z2171 74),(R Z6997 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7753 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4548,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u32 Z1554 32),(R Z5553 u107 107),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2380 126),(R Z7256 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3441⟩,⟨⟨(R u71 Z745 71),(R Z4799 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1792 100),Z5841,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2530 u53 53),(R (R Z7442 u24 24) u52 52),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z5014,Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z6881 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2831 56),(R (R Z7688 u24 24) u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4231,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5422 u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2243,Z7026,Z2243,Z2243⟩,⟨(R u62 Z3192 62),Z7778,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z629,(R Z4595 u107 107),Z629,Z629⟩,⟨(R Z1605 u127 127),Z5712,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2413 63),Z7289,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3501⟩,⟨⟨Z788,(R Z4824 u76 76),Z788,Z788⟩,⟨(R u100 Z1857 100),(R Z6521 u24 24),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2586 u52 52),(R Z7484 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4007 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,Z5042,Z1109,Z1109⟩,⟨(R u56 Z2038 56),Z6927,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2940 57),(R Z7711 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4342,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,Z5467,Z1379,Z1379⟩,⟨(R u100 Z2285 100),(R Z7192 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3328,Z7845,Z3328,Z3328⟩⟩,⟨⟨(R Z673 u10 10),Z4654,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨(R u65 Z1700 65),Z5745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z7344 u24 24),Z2459,Z2459⟩,Z3572⟩,⟨⟨(R u65 Z845 65),(R (R Z4870 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u53 53),(R Z6762 u52 52),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2648,(R Z7524 u28 28),Z2648,Z2648⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z922 20),Z4931,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1942,(R Z6818 u24 24),Z1942,Z1942⟩,⟨(R u117 Z2746 117),(R Z7588 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z294,Z4067,Z294,Z294⟩,⟨(R u71 Z1163 71),Z5260,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6979,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R (R Z7739 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z499,Z4415,Z499,Z499⟩,⟨(R (R Z1495 u94 94) u125 125),Z5535,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2348,(R Z7243 u24 24),Z2348,Z2348⟩,Z3386⟩,⟨⟨(R u7 Z714 7),(R Z4746 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1752 100),(R Z5797 u107 107),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2499,Z7419,Z2499,Z2499⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z4973,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z1973,(R Z6847 u28 28),Z1973,Z1973⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7627,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4199,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5285,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2183 u122 122),Z7004,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3106,(R Z7758 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z564,Z4562,Z564,Z564⟩,⟨(R u63 (R u32 Z1562 32) 63),Z5560,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R u126 Z2388 126),Z7261,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3451⟩,⟨⟨(R u71 Z751 71),(R Z4805 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1845 100),Z6089,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2542 121),(R Z7448 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1084,(R Z5021 u107 107),Z1084,Z1084⟩,⟨(R u71 Z2010 71),Z6908,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2864 117),(R (R Z7693 u24 24) u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4247,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u28 28),Z5426,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2249,(R Z7034 u52 52),Z2249,Z2249⟩,⟨(R u126 Z3202 126),Z7788,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z638,(R Z4615 u107 107),Z638,Z638⟩,⟨(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R Z5719 u107 107),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64)⟩,⟨Z2423,(R Z7297 u28 28),Z2423,Z2423⟩,Z3510⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4852 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1861 100),Z6581,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2610 u122 122),(R Z7491 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5211,Z1118,Z1118⟩,⟨(R Z2052 u36 36),Z6931,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2947 57),(R (R Z7716 u24 24) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4351,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1389,(R Z5475 u107 107),Z1389,Z1389⟩,⟨(R Z2316 u61 61),Z7199,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,(R Z7852 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z677 u10 10),Z4675,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1706,(R Z5756 u107 107),Z1706,Z1706⟩,⟨Z2469,(R Z7354 u28 28),Z2469,Z2469⟩,Z3579⟩,⟨⟨(R u65 Z853 65),(R Z4877 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1903 117),Z6775,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2655,Z7534,Z2655,Z2655⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,Z4955,Z954,Z954⟩,⟨Z1951,(R Z6833 u24 24),Z1951,Z1951⟩,⟨(R u117 Z2755 117),(R Z7592 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4084,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z5266,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z6986 u24 24),Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z7743 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z512,Z4523,Z512,Z512⟩,⟨(R Z1499 u125 125),(R Z5542 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2358 62),(R Z7247 u24 24),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3424⟩,⟨⟨(R u7 Z722 7),(R Z4773 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z5809 u107 107),Z1756,Z1756⟩,⟨Z2503,Z7431,Z2503,Z2503⟩,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3878,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1051,(R Z5003 u107 107),Z1051,Z1051⟩,⟨Z1977,(R Z6854 u52 52),Z1977,Z1977⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7639 u24 24),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4218 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z5292,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z7016,Z2200,Z2200⟩,⟨Z3116,(R Z7762 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R Z571 u28 28),Z4568,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u63 Z1571 63),Z5567,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2394 126),Z7267,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨(R u32 Z768 32),(R Z4811 u76 76),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u100 Z1849 100),Z6273,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7452 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3982 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1099 u24 24),(R Z5027 u107 107),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u71 Z2018 71),Z6916,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z7697 u24 24),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4316,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,Z5456,Z1368,Z1368⟩,⟨Z2258,Z7175,Z2258,Z2258⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7794 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,Z4628,Z647,Z647⟩,⟨(R u1 Z1666 1),Z5726,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u107 107),(R Z7322 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3522⟩,⟨⟨(R u1 Z814 1),(R (R Z4859 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1865 100),Z6748,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2632,(R Z7514 u24 24),Z2632,Z2632⟩,Z3738⟩⟩,⟨⟨⟨Z267,(R Z4023 u76 76),Z267,Z267⟩,⟨(R Z1126 u94 94),Z5216,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2067 100),Z6937,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2957 121),(R (R Z7725 u24 24) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4379,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5482,Z1393,Z1393⟩,⟨(R Z2321 u61 61),Z7211,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3353⟩,⟨⟨Z682,Z4702,Z682,Z682⟩,⟨Z1732,Z5763,Z1732,Z1732⟩,⟨(R Z2480 u64 64),Z7365,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3595⟩,⟨⟨Z864,(R Z4884 u76 76),Z864,Z864⟩,⟨(R u117 Z1914 117),Z6784,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,(R Z7559 u52 52),Z2659,Z2659⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37189 ok37189)
