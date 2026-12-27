import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s40701 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 7453340372176197894166) (lf 90117)) (node (lf 87046201075363972919820304) (lf 900814493943431196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502125705) (lf 136353670561876) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 5460866824533992112136) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 109960357789828) (lf 1008900883859898412) (lf 7969786161343779700768) (lf 109960357789828)) (node (lf 128654404575370) (lf 1026920782141767724) (lf 128654404575370) (lf 128654404575370)) (node (lf 7449731143) (lf 126458870366298) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 7674638242969750470664) (lf 974903) (lf 974903))) (node (node (lf 10805715081) (lf 123158725189728) (lf 7231979454286396899370) (lf 10805715081)) (node (lf 12416491669) (lf 136351656132662) (lf 12416491669) (lf 12416491669)) (node (lf 48934106603545) (lf 1130494775867523092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260687) (lf 7010501415318493364236) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 109962705862680) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047702576) (lf 123151745466426) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025212121) (lf 138001058676774) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260741) (lf 6494019607249497178132) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335429) (lf 94567328481304) (lf 6493974574551758274586) (lf 1335429)) (node (lf 11208532131) (lf 125354795024412) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 136355146956906) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 7010429355525432049672) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000833945388945089052676) (lf 100064886997046) (lf 7674755349754201849888) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 94563771875372) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 137998776573974) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 761917) (lf 8191246156226359771144) (lf 761917) (lf 761917))) (node (node (lf 10403111059) (lf 125358553333771) (lf 7453340386469849055280) (lf 10403111059)) (node (lf 135802102669479) (lf 1035940076695683126) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 1130500273559961622) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195163) (lf 8781442889593360089100) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 5771837464) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 112163608428608) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005191888) (lf 1130517867088445482) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211601) (lf 7453376399873705295892) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 15436144664) (lf 7969759136447480545306) (lf 2483101701)) (node (lf 125905692565637) (lf 1053952274437324828) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 116554273046612) (lf 44535388921869) (lf 44535388921869)) (node (lf 909421) (lf 7010456377123196321800) (lf 909421) (lf 909421))) (node (node (lf 647185) (lf 15301959738) (lf 7674701308757696561188) (lf 647185)) (node (lf 3288719399) (lf 1035940076024594476) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 210014103650366) (lf 7453151215494289850380) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14295474325) (lf 15301558283) (lf 972881985465417790) (lf 14295474325)) (node (lf 34638576115739) (lf 136351656394806) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820749) (lf 1130511268944838682) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 5682272796012252938260) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 116561655005208) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840344261) (lf 1008922871206674496) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 138001461477438) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342681) (lf 6125039690877872898070) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221666949) (lf 136349911056395) (lf 7453223284083444187168) (lf 13221666949)) (node (lf 319497) (lf 1053928081825939484) (lf 319497) (lf 319497)) (node (lf 130305886822541) (lf 136354744402004) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 7969732104954111623176) (lf 679987) (lf 679987))) (node (node (lf 927828394321723526) (lf 6040322059) (lf 909828290939273254) (lf 927828394321723526)) (node (lf 532529) (lf 136350985306156) (lf 532529) (lf 532529)) (node (lf 121510330671253) (lf 1130494775330652172) (lf 121510330671253) (lf 121510330671253)) (node (lf 3482023) (lf 828747003226963980) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 16644866183) (lf 8781560010671462629438) (lf 819742003734659206)) (node (lf 4362592315) (lf 123158724870202) (lf 4362592315) (lf 4362592315)) (node (lf 6376054815) (lf 1130517866417356832) (lf 6376054815) (lf 6376054815)) (node (lf 3473723) (lf 7305604288900155785236) (lf 3473723) (lf 3473723))) (node (node (lf 14966595743) (lf 128649974693912) (lf 14966595743) (lf 14966595743)) (node (lf 1468216364241534982) (lf 125359358738496) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1071983720075411622) (lf 1130514570298343492) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359083) (lf 7969741119849947774998) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 155655) (lf 3506557) (lf 8781505945485701529622) (lf 155655)) (node (lf 88521290514576) (lf 1116987276057215004) (lf 88521290514576) (lf 88521290514576)) (node (lf 119311039013001) (lf 15436677206) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444023324234301610) (lf 6272523563778688778248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 106507) (lf 1053936880133685292) (lf 972878685319921696) (lf 106507)) (node (lf 26941055131685) (lf 918828887084318764) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 16644866138) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 855785093397463048) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027071633) (lf 15436677131) (lf 7453367404769078444074) (lf 14027071633)) (node (lf 11946721428) (lf 100061330014262) (lf 11946721428) (lf 11946721428)) (node (lf 1549287205854937112) (lf 1130507970007253012) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3195157) (lf 6494019602851450667020) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 136350984929304) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 15435776058) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 1130514568285077542) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227975) (lf 7453277320681902964756) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 9328607256) (lf 7674566195271317061658) (lf 1335431)) (node (lf 11476983971) (lf 85767678853148) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1117009269511323724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1067481769849749676) (lf 5903633718300100444168) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049477) (lf 126456052146230) (lf 8191327234213792120864) (lf 95118293049477)) (node (lf 130303739125925) (lf 1053936877918748716) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724066449) (lf 138000521404464) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056413) (lf 8781650052977196253192) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 9328869462) (lf 8781505959779352690736) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955625000986) (lf 1130512368188047382) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326235) (lf 7305766414088694906892) (lf 3326235) (lf 3326235))) (node (node (lf 85837127663780156267462668) (lf 128649974464536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 123158724870208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397715736690848) (lf 101166881873968) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375445) (lf 7674755343157132083220) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630618117) (lf 819740897712504843) (lf 8191147086930162090010) (lf 4630618117)) (node (lf 3691372583) (lf 954848888949997596) (lf 3691372583) (lf 3691372583)) (node (lf 100344827939109294114947140) (lf 1053958868151484500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893009) (lf 6493974564656153624584) (lf 893009) (lf 893009))) (node (node (lf 385031) (lf 128652189450298) (lf 7969930278730879074340) (lf 385031)) (node (lf 4228243499) (lf 8265096202707324796972) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 138001058430984) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075))) (node (node (lf 47830836387863) (lf 128649974726667) (lf 999907981276201030) (lf 47830836387863)) (node (lf 11584834534455804051482) (lf 136354744156214) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305037) (lf 1130525562596212762) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 6493929535256949604372) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 15302459416) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 136353669611584) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909249589412) (lf 138003608961118) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473755) (lf 7674566193072293806102) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 94561892663307) (lf 7010510433512864399392) (lf 319495)) (node (lf 401417) (lf 1117015863359963164) (lf 401417) (lf 401417)) (node (lf 8707854109071898132620) (lf 15435776086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023635) (lf 828753600028393480) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 15436144704) (lf 1071957877524906022) (lf 3288473613)) (node (lf 11879678096) (lf 136354878292012) (lf 11879678096) (lf 11879678096)) (node (lf 990909030104334484) (lf 138001058463756) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227913) (lf 7674539165976971395084) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 16644882443) (lf 8191327250706466537534) (lf 18143619768329)) (node (lf 4228341815) (lf 112156226453562) (lf 4228341815) (lf 4228341815)) (node (lf 15034212510) (lf 1130494776941264932) (lf 15034212510) (lf 15034212510)) (node (lf 3277119) (lf 6493974571253223391252) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 128649974726680) (lf 12819095703) (lf 12819095703)) (node (lf 127007083520195) (lf 15436906560) (lf 127007083520195) (lf 127007083520195)) (node (lf 1925227) (lf 1130517868967493702) (lf 1925227) (lf 1925227)) (node (lf 3539307) (lf 7010555464011580047382) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 7969930271034297679894) (lf 548875)) (node (lf 123156108132496) (lf 7527091322972686172188) (lf 123156108132496) (lf 123156108132496)) (node (lf 972888033719779464) (lf 16644636762) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 893035) (lf 7453115184498247565320) (lf 893035) (lf 893035))) (node (node (lf 1155211) (lf 100064618348598) (lf 7969849211738563002400) (lf 1155211)) (node (lf 24741897609229) (lf 1008900880973905964) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 126459139850336) (lf 16040714443) (lf 16040714443)) (node (lf 140754200477912) (lf 7305766411889671651336) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1812111379) (lf 1008918473160097803) (lf 882806693846089776) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 126456051531830) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 999880488989212692) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 7453250294686092181516) (lf 3162391) (lf 3162391))) (node (node (lf 711654513434574986) (lf 954863182198259736) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 126458870366266) (lf 5570617411) (lf 5570617411)) (node (lf 141302345490593) (lf 1130534359494672422) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195211) (lf 936849887495585812) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 13421969419) (lf 828753601236353050) (lf 1597579)) (node (lf 15235113123) (lf 1053928081825726492) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 125358016512076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909391) (lf 828744803935240200) (lf 909391) (lf 909391))) (node (node (lf 6346382602072256233604) (lf 9328656442) (lf 7010510435711887654948) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 125357748748332) (lf 130304007577741) (lf 130304007577741)) (node (lf 8265082710607389065360) (lf 138002668888144) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140754267504860) (lf 6051198665889813790732) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10182728842672787832836) (lf 15436144726) (lf 8191246178216592326704) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 100061598629942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1130534358420930582) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 7453376395475658784780) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 5771886616) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459212463387459588) (lf 16644636736) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15369789635) (lf 1130511270421233712) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 8781650059574266019860) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 85766202163211) (lf 8781505947684724785178) (lf 9463472261)) (node (lf 126455045701766) (lf 85767947468828) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082829) (lf 126458065010772) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 7969714090555602108424) (lf 974965) (lf 974965))) (node (node (lf 1187975) (lf 13422878784) (lf 7453250308979743342630) (lf 1187975)) (node (lf 7449600047) (lf 94564040491052) (lf 7449600047) (lf 7449600047)) (node (lf 102762974708232082422267924) (lf 1130517864806744072) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3252619) (lf 7010438364923710062604) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546404981246148614) (lf 126458870685792) (lf 999917876880851032) (lf 84023517546404981246148614)) (node (lf 4094124061) (lf 116553870213178) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 1130496975696117792) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 7969669061156398088212) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 125358016397336) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 15435743296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 1130514569895690302) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 6493992586751244533782) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 918828891043889196) (lf 7674611234566125731872) (lf 1368199)) (node (lf 58827831894059) (lf 1117021360918183964) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 126458870366294) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 8191102041038283653128) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 128652189450304) (lf 8781505954281794551846) (lf 5435957257)) (node (lf 1499315) (lf 918834384642457654) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 1130517865075179532) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 6272613637970259607564) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233365) (lf 85767678558232) (lf 8191291226307494019142) (lf 48930482233365)) (node (lf 96111964126363120197550110) (lf 136353132675130) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 1130507971080994852) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 7453205263087864905748) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 136354475016216) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 954875284611039308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076801099) (lf 1130525565817438282) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457393) (lf 7969786155846221561878) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235328007) (lf 8781623039076013375510) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 85766202408988) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 128658162909290) (lf 50033081294923) (lf 50033081294923)) (node (lf 892973) (lf 6051198663690790535176) (lf 892973) (lf 892973))) (node (node (lf 1155085) (lf 918834388870463542) (lf 7453376406470775062560) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 136350985044012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297862) (lf 136355147186282) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140754200232120) (lf 8191210127429340741640) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10134659219) (lf 136353133191244) (lf 999900284157935664) (lf 10134659219)) (node (lf 101717107957911) (lf 126457260458038) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007636) (lf 1130491477466808342) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326231) (lf 7010555458514021908492) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 4295442456) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 16644866106) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441489) (lf 1130507971483648042) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375437) (lf 8191210134026410508308) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7158066364012550996100) (lf 123154362794008) (lf 8191102050933888303130) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 109961632464924) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 126459139686476) (lf 1679437) (lf 1679437)) (node (lf 16040935654) (lf 8191029983444245594120) (lf 16040935654) (lf 16040935654))) (node (node (lf 7527046286980775231620) (lf 9328836666) (lf 7010555471708161441828) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 918828887755554860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229187940496) (lf 1130484879457419272) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449862207) (lf 828743704692031500) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108525670547) (lf 16643702795) (lf 8191327243009885143088) (lf 117108525670547)) (node (lf 34638710399019) (lf 1008906378532306998) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869853) (lf 1130496975293464602) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 8781559983183671934988) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682637) (lf 15435563032) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 126457528025152) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1130522265537675312) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 6493947550754970746902) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 85767946993675) (lf 8781650062872800903194) (lf 10000375941)) (node (lf 2617548809) (lf 136349911531548) (lf 2617548809) (lf 2617548809)) (node (lf 130306155323589) (lf 1035951073825390676) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 6493992579054663139336) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 116553870213131) (lf 8191147093527231856678) (lf 1695883)) (node (lf 4362477613) (lf 1008900880974168108) (lf 4362477613) (lf 4362477613)) (node (lf 119311307530389) (lf 1130485979237498892) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 6051225687487578062860) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 15436906507) (lf 7674737351848366751806) (lf 819742003734659206)) (node (lf 1564735) (lf 15301345338) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1130507970812559392) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 6272586620770541846548) (lf 3424567) (lf 3424567))) (node (node (lf 6375858207) (lf 136353669611544) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 15301558336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 1130525565012131902) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 6494001593950499291158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9739988966106397196292) (lf 94563771711499) (lf 7231916398394055458848) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 7527091331768779194412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 128658296356950) (lf 5302214727) (lf 5302214727)) (node (lf 1126035161941164210) (lf 7305676339897124077576) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9731940489) (lf 112163608428555) (lf 828759099868315690) (lf 9731940489)) (node (lf 12282388627) (lf 1008906378532044854) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1130485979774369812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 7305631306099873546252) (lf 3326221) (lf 3326221))) (node (node (lf 10330573011789929414664) (lf 126454306406424) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819284126) (lf 125358553333818) (lf 12819284126) (lf 12819284126)) (node (lf 53332287299617) (lf 1130525563267301412) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 16644882456) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502125765) (lf 116561655054420) (lf 119310502125765) (lf 119310502125765)) (node (lf 13355938164705535279146) (lf 1130534362313244752) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3449251) (lf 936849887629803542) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 7674701301061115166742) (lf 155653)) (node (lf 87046201075363972919787536) (lf 7527046286976412385308) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119311039013061) (lf 13422510166) (lf 119311039013061) (lf 119311039013061)) (node (lf 129207851638955) (lf 5534653800828964536328) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 109960827576454) (lf 125355868651531) (lf 8191147090228696973344) (lf 109960827576454)) (node (lf 1053936882281627786) (lf 1116992774689177644) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449862223) (lf 1053965465221333082) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 7969786148149640167432) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 15302459527) (lf 7305766430581369323562) (lf 11879456905)) (node (lf 12349489316) (lf 109963377115190) (lf 12349489316) (lf 12349489316)) (node (lf 53332287348761) (lf 1130496974890811412) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 7453223273088327909388) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 918828887084204056) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187619047702560) (lf 15301525562) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123710025212113) (lf 1130507971215212582) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342661) (lf 7453250299084138692628) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597573) (lf 100064618266648) (lf 828750302701420570) (lf 1597573)) (node (lf 11476967587) (lf 1053928081825677340) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 954875277229064268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 7674512142180183867400) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 7969903254934091546656) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 94564040310828) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 137999045009434) (lf 123709085573325) (lf 123709085573325)) (node (lf 1711431637323710524) (lf 7674755336560062316552) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12013723795) (lf 126458064961547) (lf 7674701315354766327856) (lf 12013723795)) (node (lf 105015642841255) (lf 1117004869988352054) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 138001058545686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 855785093665898508) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 6040272920) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 116561655005248) (lf 15235342531) (lf 15235342531)) (node (lf 8302034753247350751392) (lf 1130522265135022122) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244369) (lf 7674737328758622568468) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 15435235339) (lf 828759098794573850) (lf 4630585349)) (node (lf 15369281669) (lf 918820091930968092) (lf 15369281669) (lf 15369281669)) (node (lf 59928551710789) (lf 1008922871206690900) (lf 59928551710789) (lf 59928551710789)) (node (lf 909393) (lf 7305604282303086018568) (lf 909393) (lf 909393))) (node (node (lf 90119) (lf 15435513867) (lf 7969849213937586257956) (lf 90119)) (node (lf 4228259887) (lf 8633995055385167888428) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1130494775062216712) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 7674512144379207122956) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408773) (lf 15436144730) (lf 999903583229689918) (lf 14295408773)) (node (lf 34638576050203) (lf 1026943872557383734) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 1130512368456482842) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 5903633724897170210836) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489035404) (lf 13422477336) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377215173) (lf 125358553333824) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 138001998348358) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359067) (lf 6493974572352735019030) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 136349911965724) (lf 8191093047033168429088) (lf 13221798021)) (node (lf 3288637449) (lf 136349911564316) (lf 3288637449) (lf 3288637449)) (node (lf 8707854109071898132676) (lf 136354878619732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13651122103079349665842) (lf 8781388844198808289288) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1187857) (lf 9328869440) (lf 936849888703545382) (lf 1187857)) (node (lf 11879678096) (lf 1026943871886295084) (lf 11879678096) (lf 11879678096)) (node (lf 990910679573217476) (lf 1130496974353940492) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3383707) (lf 7010456379322219577356) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 16644866187) (lf 7969930293024530235454) (lf 18143619768341)) (node (lf 35738356211759) (lf 15302459450) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 999887086058979360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 7674539170375017906196) (lf 3506491) (lf 3506491))) (node (node (lf 10671579287) (lf 16643702808) (lf 10671579287) (lf 10671579287)) (node (lf 1468220762288046086) (lf 126458870366272) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1108012517094375590) (lf 1130517868833275972) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391851) (lf 8191102048734865047574) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548871) (lf 3539325) (lf 7453367393773962166294) (lf 548871)) (node (lf 1008894837821505680) (lf 819740897981153308) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 972891882211819716) (lf 128656283091030) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9224435015574619766954) (lf 6493884492663606050824) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 221195) (lf 136350985707564) (lf 999900283084193824) (lf 221195)) (node (lf 33538393350187) (lf 954857684640153644) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040730831) (lf 128658296356954) (lf 16040730831) (lf 16040730831)) (node (lf 141303956299961) (lf 909828288926007304) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14027202705) (lf 16644636807) (lf 7453376411968333201450) (lf 14027202705)) (node (lf 12349374612) (lf 100061598449718) (lf 12349374612) (lf 12349374612)) (node (lf 1549291054346977304) (lf 1130512368053829652) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3227925) (lf 828755799320117260) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 100059450884120) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 128649974726714) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 1130517866820010022) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260743) (lf 7674638249566820237332) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 9060220952) (lf 7969714100451206758426) (lf 1597575)) (node (lf 12013854883) (lf 85767947288604) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 126457528107084) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 6051207670890045292552) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 1053942377691824182) (lf 8781650066171335786528) (lf 112710479093893)) (node (lf 130303739125901) (lf 136350985093164) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556881) (lf 138001460928574) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 5534689831825006821388) (lf 2105581) (lf 2105581))) (node (node (lf 7748434236364146507923) (lf 123154362794070) (lf 7453376415266868084784) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1026937275487518774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955624935450) (lf 1130514567211335702) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3375389) (lf 7453340366678639755276) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397525) (lf 16643473432) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 15302459456) (lf 1613893) (lf 1613893)) (node (lf 9445746396616225063072) (lf 138001058758704) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391829) (lf 7969930269934786052116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 819740903416971292) (lf 909828290133966874) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 8265096193911231774748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114947084) (lf 136353669627988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892977) (lf 828750301493461000) (lf 892977) (lf 892977))) (node (node (lf 647215) (lf 16643473415) (lf 8191327236412815376420) (lf 647215)) (node (lf 7449468971) (lf 1026937274816430124) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1130507969201946632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 5682272791614206427148) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 128652189450330) (lf 1071965575314260038) (lf 47832447000599)) (node (lf 11584834534455803985946) (lf 1053968768856571958) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101304989) (lf 1130534358689366042) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 828744804740546580) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 15436677144) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 6040502336) (lf 117111747289221) (lf 117111747289221)) (node (lf 1062975421309026468) (lf 138004682702958) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490139) (lf 7969714098252183502870) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 94562295316491) (lf 8191102054232423186464) (lf 581639)) (node (lf 1400875) (lf 126459139293212) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 128649974726742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 7010510420318724866056) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 15435563019) (lf 7674701309857208188966) (lf 5435957261)) (node (lf 1450128) (lf 1117021361991925804) (lf 1450128) (lf 1450128)) (node (lf 990910679573102740) (lf 1130507969470382092) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260681) (lf 7969687071156861091852) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 16644882571) (lf 8781623061066245931070) (lf 48930482233367)) (node (lf 4228341807) (lf 125358016397370) (lf 4228341807) (lf 4228341807)) (node (lf 123160269275294) (lf 1130496975964553252) (lf 123160269275294) (lf 123160269275294)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 16643735576) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 16644866112) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030211084363) (lf 1130525565549002822) (lf 61030211084363) (lf 61030211084363)) (node (lf 3285391) (lf 7305703369191469744150) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 8191291199919214952470) (lf 286739)) (node (lf 123156108116112) (lf 819740900128636956) (lf 123156108116112) (lf 123156108116112)) (node (lf 972891882211819656) (lf 125359359590496) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315742797) (lf 7674476113383164837896) (lf 7315742797) (lf 7315742797))) (node (node (lf 1269899) (lf 100059853537291) (lf 8191210140623480274976) (lf 1269899)) (node (lf 59926403964965) (lf 125355868766252) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972615) (lf 1053967672163516512) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477880) (lf 7453340364479616499720) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1812127763) (lf 126457528025099) (lf 909828291610361904) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1053942375476887606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 1130525562193559572) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 8191120057635816423436) (lf 3211543) (lf 3211543))) (node (node (lf 86871888846986) (lf 100061598367768) (lf 86871888846986) (lf 86871888846986)) (node (lf 5570650179) (lf 1053965465221333050) (lf 5570650179) (lf 5570650179)) (node (lf 123709890961617) (lf 792727000757698602) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244363) (lf 972878684514615316) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 112159246352408) (lf 7010510430214329516058) (lf 1335443)) (node (lf 8338730055520019054755) (lf 136349911351324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053955576194228362) (lf 136353132789836) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 909359) (lf 7010438362724686807048) (lf 909359) (lf 909359))) (node (node (lf 7526974222789667537028) (lf 112155286781963) (lf 8781397866791225835556) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 126457260376108) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 138003608412254) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986864223) (lf 6124985642184786214924) (lf 7986864223) (lf 7986864223))) (node (node (lf 83418980732527781374738436) (lf 15435743243) (lf 7969903263730184568880) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1008906378532274230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 1130491477735243802) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 8781541968785162420236) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 6040322072) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463857246212) (lf 112155958018112) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15369789603) (lf 1130512369932877872) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 5903651740395191353366) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 85771235622940) (lf 7453376403172240179226) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1008892084881113116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1053958868151517268) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 8191075019440519381000) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 13422297099) (lf 8191120071929467584550) (lf 1302673)) (node (lf 1450033) (lf 125355868995628) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1130525561388253192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260675) (lf 7231799293808627335180) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 126458870366219) (lf 1071975470918910040) (lf 84023517546408279848181766)) (node (lf 4362575917) (lf 5771886650) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 792721503199559712) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 8191029990041315360788) (lf 3506477) (lf 3506477))) (node (node (lf 6375596059) (lf 136353132675096) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 128649974693952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 936853183950094398) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 7010501420816051503126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 918828891312324652) (lf 8191120068630932701216) (lf 1630343)) (node (lf 58827831861283) (lf 819749694074175532) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 136354475016278) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 8781397851398063046664) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 16644104256) (lf 8191246172719034187814) (lf 3288604689)) (node (lf 1466531) (lf 954863182198292534) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 999876090942701580) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 6493974566855176880140) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 85767946993688) (lf 8191327260602071187536) (lf 48929945329673)) (node (lf 12819284126) (lf 116554004594746) (lf 12819284126) (lf 12819284126)) (node (lf 53332690018385) (lf 1130512369127571492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473729) (lf 7674566191972782178324) (lf 3473729) (lf 3473729))) (node (node (lf 35736342732825) (lf 15436906520) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035941177416278150) (lf 125358017413196) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 8191147084731138834454) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 16644136967) (lf 6051252716781923729434) (lf 1106053)) (node (lf 2886000675) (lf 109961632235548) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 16644866248) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315497005) (lf 6124985639985762959368) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143932933) (lf 954863185621057590) (lf 7674737335355692335136) (lf 42333143932933)) (node (lf 90673421238059478307651596) (lf 109962706026540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 136355147202666) (lf 1712209) (lf 1712209)) (node (lf 2056427) (lf 8781505937789120135176) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 116557292945492) (lf 1071957878195994672) (lf 10403094675)) (node (lf 105015777091751) (lf 136352865108022) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006204616) (lf 1130493676490096662) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424537) (lf 7231916387398939181068) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236565) (lf 13422247960) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 128658296356922) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 1130511270018580522) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457357) (lf 8781505944386189901844) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 123151744958475) (lf 6494019610548032061466) (lf 1089541)) (node (lf 15369281699) (lf 109961632497692) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 136354744336460) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040935630) (lf 8781325793804024987656) (lf 16040935630) (lf 16040935630))) (node (node (lf 139275) (lf 6040272907) (lf 855785095276511268) (lf 139275)) (node (lf 1062944631225090188) (lf 918828888023990316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 7010429357724455305228) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14295408787) (lf 16644137046) (lf 882809992917844030) (lf 14295408787)) (node (lf 34638710399003) (lf 125356540117046) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321749) (lf 1130500273828397082) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 8191291194421656813580) (lf 3277089) (lf 3277089))) (node (node (lf 720662262378037388) (lf 128649974513688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 136353132675136) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 999895882152001584) (lf 15772442819) (lf 15772442819)) (node (lf 3178841) (lf 7010456384819777716246) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074117765) (lf 1008892087766876188) (lf 6125057710773940551712) (lf 11074117765)) (node (lf 319525) (lf 1008892084881145884) (lf 319525) (lf 319525)) (node (lf 114912724033677) (lf 8634085149367948017748) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 828752500516749320) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 9060401216) (lf 855785095410728998) (lf 1302663)) (node (lf 401453) (lf 125355869028396) (lf 401453) (lf 401453)) (node (lf 117112149942421) (lf 1130488178260787212) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326211) (lf 6125012663782550487052) (lf 3326211) (lf 3326211))) (node (node (lf 86871553228934) (lf 15436906635) (lf 7969885257028256448574) (lf 86871553228934)) (node (lf 35738356244535) (lf 15435563066) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376087639) (lf 1130511269347491872) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 6493947549655459119124) (lf 3359035) (lf 3359035))) (node (node (lf 10805829787) (lf 6040502296) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 15435776064) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 1071961172771455038) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 828753600967917590) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79174032212100) (lf 94567328825388) (lf 7305703374689027883040) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 819749695953223724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 16644882518) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 7453250292487068925960) (lf 958549) (lf 958549))) (node (node (lf 10805715085) (lf 116561655005191) (lf 7010555475006696325162) (lf 10805715085)) (node (lf 12416606373) (lf 125356539854902) (lf 12416606373) (lf 12416606373)) (node (lf 103367511405016791359471638) (lf 1130488178797658132) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 7453205258689818394636) (lf 3162383) (lf 3162383))) (node (node (lf 10330573015638421438472) (lf 136349911056408) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819284126) (lf 1053958868151468090) (lf 12819284126) (lf 12819284126)) (node (lf 12986944728738600517712) (lf 1130534359360454692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178821) (lf 828753600833699860) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293657) (lf 136355146186776) (lf 53330676293657) (lf 53330676293657)) (node (lf 110514274869385) (lf 1008922878186094676) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355929156955920744490) (lf 1130525566756962392) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3187075) (lf 972878684648833046) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 7969849206241004863510) (lf 286725)) (node (lf 123705863954589) (lf 7822194192156302082076) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912455598217) (lf 123158724870230) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234498250) (lf 6051162634893771505672) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 109960827576452) (lf 125355869429804) (lf 8781442900588476366880) (lf 109960827576452)) (node (lf 128654337392778) (lf 94562295431212) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448523) (lf 136354475016282) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 8191147077034557440008) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 15302459403) (lf 7674701312056231444522) (lf 14026940553)) (node (lf 12349489300) (lf 918834384642506806) (lf 12349489300) (lf 12349489300)) (node (lf 53332287332377) (lf 1130500273425743892) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326223) (lf 6494001588452941152268) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 94564040146968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047604256) (lf 15435743290) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212065) (lf 1130511269750145062) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162439) (lf 7010555462912068419604) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138823) (lf 100059182202891) (lf 7010483408616565243930) (lf 1138823)) (node (lf 12013838499) (lf 136349911302172) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 8265096220299510841420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 7969660047360073564168) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098442) (lf 1008906378532012043) (lf 7969930276531855818784) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 1008900880973955116) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573321) (lf 137999716098084) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105595) (lf 7969930263337716285448) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 9060434006) (lf 7969849220534656024624) (lf 14161207443)) (node (lf 100617327796375) (lf 954863182332723254) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 1130507970141470742) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 909828289194442764) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663781805736280084) (lf 15301296152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 13422477376) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005191840) (lf 1130525563669954602) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260753) (lf 8191246162823429537812) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409392645) (lf 16644104216) (lf 7305703371390492999706) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1026932875696111644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 125358553350228) (lf 42336231399437) (lf 42336231399437)) (node (lf 909361) (lf 6051252706886319079432) (lf 909361) (lf 909361))) (node (node (lf 253963) (lf 128649974464519) (lf 8191210142822503530532) (lf 253963)) (node (lf 7449485359) (lf 1117004869317263404) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1130496974085505032) (lf 14295916691) (lf 14295916691)) (node (lf 17249009888) (lf 7969660049559096819724) (lf 17249009888) (lf 17249009888))) (node (node (lf 954848892909928580) (lf 15435776011) (lf 1071961177267748926) (lf 954848892909928580)) (node (lf 32439015923739) (lf 1117015865104793654) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 1130514567479771162) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 6051207677487115059220) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 13422510104) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 126458064961600) (lf 117111478853765) (lf 117111478853765)) (node (lf 129757741859012) (lf 138002266783818) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391835) (lf 828750302432985110) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 819749693805658123) (lf 6494001599448057430048) (lf 73735)) (node (lf 401445) (lf 1026943870812553244) (lf 401445) (lf 401445)) (node (lf 8117504253868195217548) (lf 1117021364676280404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056439) (lf 6272640657369000624136) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 123151745286155) (lf 972878685722574886) (lf 1140957193)) (node (lf 1450156) (lf 8634085127377715462188) (lf 1450156) (lf 1450156)) (node (lf 990910679573217428) (lf 792710508083281932) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178761) (lf 7305604284502109274124) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 128658296356875) (lf 8191291221909447508030) (lf 13745439023113)) (node (lf 4362592311) (lf 15436677178) (lf 4362592311) (lf 4362592311)) (node (lf 15034212558) (lf 1130525562998865952) (lf 15034212558) (lf 15034212558)) (node (lf 3522875) (lf 7969687075554907602964) (lf 3522875) (lf 3522875))) (node (node (lf 12819095707) (lf 123151745499160) (lf 12819095707) (lf 12819095707)) (node (lf 1468220762757849094) (lf 1053965465221333056) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1108016365720617126) (lf 1130534361507938372) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457387) (lf 8191120063133374562326) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 7674728322658879438870) (lf 155659)) (node (lf 123156108132508) (lf 819740898383806492) (lf 123156108132508) (lf 123156108132508)) (node (lf 7969930299079227113608) (lf 16644636758) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444022773874507946) (lf 7010393326728413020168) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 352267) (lf 100059450884107) (lf 7453340377673756033056) (lf 352267)) (node (lf 26941055131661) (lf 94563771826220) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 16644882522) (lf 13893198023) (lf 13893198023)) (node (lf 136905775325369) (lf 972878683709308936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 112156226453515) (lf 7969903260431649685546) (lf 1204243)) (node (lf 1499191) (lf 1008906378532094006) (lf 1499191) (lf 1499191)) (node (lf 1549291054346960920) (lf 1130514567077117972) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3277077) (lf 7010528436916257636364) (lf 3277077) (lf 3277077))) (node (node (lf 87421711769747) (lf 100059853537304) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 16643735610) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 1130522264866586662) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342663) (lf 7969786154746709934100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 4295163915) (lf 8191075029336124031002) (lf 1204363)) (node (lf 15235080355) (lf 125354795073564) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 136353132757068) (lf 129206375243971) (lf 129206375243971)) (node (lf 909419) (lf 6124994647185017716744) (lf 909419) (lf 909419))) (node (node (lf 112711552835717) (lf 136351656796214) (lf 6494001601647080685604) (lf 112711552835717)) (node (lf 97318390243469) (lf 918844286689706028) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 138001997799494) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105565) (lf 5682263784414951669772) (lf 2105565) (lf 2105565))) (node (node (lf 1220629) (lf 123151745466379) (lf 7674737344151785357360) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1035944474742259766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765561280206010400794) (lf 1130517865746268182) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3391773) (lf 7674701295563557027852) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397517) (lf 13422297112) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953868503918561476612) (lf 15436677184) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504023779) (lf 855780694075883568) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 8191291198819703324692) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 85765799510027) (lf 7674701303260138422298) (lf 4630683653)) (node (lf 127005875298467) (lf 1035944472997429276) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 1008922871206723668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 663601) (lf 7010483398720960593928) (lf 663601) (lf 663601))) (node (node (lf 81605370723245044590002182) (lf 16643473419) (lf 828755801064947750) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 8634031084182186917932) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632900) (lf 1130512367248523272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3219847) (lf 6272568601973985820684) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 16643735563) (lf 972891881070067792) (lf 84022336846697872777953286)) (node (lf 4362575931) (lf 13422297146) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 1130493677161185312) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 7010438369321756573716) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 128656283090968) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 123151745466432) (lf 125907840311429) (lf 125907840311429)) (node (lf 129757741613220) (lf 1130511271360757822) (lf 129757741613220) (lf 129757741613220)) (node (lf 3539291) (lf 8191075027137100775446) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 94567328645164) (lf 6494019613846566944800) (lf 1122439)) (node (lf 32438747504683) (lf 1053968767111741468) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 16643735638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056419) (lf 7674593206973476683784) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 15436177472) (lf 7969849215037097885734) (lf 2214731785)) (node (lf 11879678096) (lf 100059853570102) (lf 11879678096) (lf 11879678096)) (node (lf 52232775721031) (lf 1130512367516958732) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 8191048000041778364428) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 136355146457194) (lf 7969903275824812474438) (lf 48929945346057)) (node (lf 4228341791) (lf 126457528025146) (lf 4228341791) (lf 4228341791)) (node (lf 123160269275294) (lf 1130500274499485732) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375425) (lf 7010483405318030360596) (lf 3375425) (lf 3375425))) (node (node (lf 14966841503) (lf 125359358738456) (lf 14966841503) (lf 14966841503)) (node (lf 927851487757353094) (lf 16644882496) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084331) (lf 1130534361642156102) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375473) (lf 7453277321781414592534) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 8781587010278994346006) (lf 548883)) (node (lf 1335331) (lf 1035927980322766876) (lf 1335331) (lf 1335331)) (node (lf 972891882211803272) (lf 126458871218272) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315742765) (lf 5534689829625983565832) (lf 7315742765) (lf 7315742765))) (node (node (lf 1400971) (lf 100064886784054) (lf 7453367399271520305184) (lf 1400971)) (node (lf 26941055082509) (lf 126455380394028) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 136354878718048) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315055288) (lf 7674701293364533772296) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3422773267) (lf 126457528541260) (lf 936849889374634032) (lf 3422773267)) (node (lf 105015777091763) (lf 136351656181814) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930377) (lf 1130534358286712852) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227927) (lf 8781415867995595816972) (lf 3227927) (lf 3227927))) (node (node (lf 85772310036618) (lf 126456051449880) (lf 85772310036618) (lf 85772310036618)) (node (lf 6644392003) (lf 136354475016250) (lf 6644392003) (lf 6644392003)) (node (lf 123709890961569) (lf 1130500274902138922) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260747) (lf 7674701299961603538964) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597587) (lf 116557292929048) (lf 7305658335394219212826) (lf 1597587)) (node (lf 1351717) (lf 918844285615964188) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 1035951073288519756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960527) (lf 7674521149379438624776) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046280383705464964) (lf 112159514787898) (lf 7010528450110397169700) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 136352865026092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 138004682154094) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986864191) (lf 6272559594774731063308) (lf 7986864191) (lf 7986864191))) (node (node (lf 10182981044251920580612) (lf 15436177494) (lf 7969930285327948841008) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 126456051712054) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 1130493676758532122) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 7969903243938975268876) (lf 3178785) (lf 3178785))) (node (node (lf 88521223348365) (lf 123151745286168) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853827) (lf 1008918473160097856) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 1130514568956166192) (lf 15772475619) (lf 15772475619)) (node (lf 3359063) (lf 6125012669280108625942) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 85767678558219) (lf 8191291202118238208026) (lf 11074084997)) (node (lf 126456052375686) (lf 125354795253788) (lf 126456052375686) (lf 126456052375686)) (node (lf 121509793849485) (lf 136353669660756) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 6125057697579801018376) (lf 958547) (lf 958547))) (node (node (lf 1695889) (lf 112155286831115) (lf 828759099599880230) (lf 1695889)) (node (lf 4362477615) (lf 126455380623404) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400518164) (lf 1130534357481406472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3285391) (lf 7453160222693544607756) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 126458870718560) (lf 7674728344649111994430) (lf 84023517546408279781031942)) (node (lf 4362575901) (lf 6040322106) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 1130500274231050272) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 5903651739295679725588) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 125358553333784) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 16643702848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 1130517868430622782) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375457) (lf 7674584207470803320854) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 954857684640038923) (lf 828759099197227040) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 819749694476828716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 15436906582) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 6494019600652427411464) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 16643522571) (lf 7969930279830390702118) (lf 5436088337)) (node (lf 1466515) (lf 100061329965110) (lf 1466515) (lf 1466515)) (node (lf 65427317907527) (lf 1130525561656688652) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260685) (lf 828750301761896460) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233353) (lf 1008892084880637976) (lf 8781623070961850581072) (lf 48930482233353)) (node (lf 1564854) (lf 116554273030202) (lf 1564854) (lf 1564854)) (node (lf 53332690018337) (lf 1130514568150859812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506497) (lf 7969714097152671875092) (lf 3506497) (lf 3506497))) (node (node (lf 53328528777241) (lf 16644866072) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035941177349128326) (lf 126457529040972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 1130522267685158992) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359091) (lf 8781442895090918227990) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 85771235328024) (lf 6125039693076896153626) (lf 1138821)) (node (lf 3422904355) (lf 918820090991296540) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 128658297127018) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 6493920521460625080328) (lf 15906726117) (lf 15906726117))) (node (node (lf 42334217805837) (lf 100061329932299) (lf 7969885240535582031904) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 918828887084367916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223437) (lf 137997837049864) (lf 6510223437) (lf 6510223437)) (node (lf 893021) (lf 7453367386077380771848) (lf 893021) (lf 893021))) (node (node (lf 12013707411) (lf 116557561380948) (lf 7231979457584931782704) (lf 12013707411)) (node (lf 105015777091735) (lf 918834385313693750) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189259) (lf 1130494776001740822) (lf 52233044189259) (lf 52233044189259)) (node (lf 3522841) (lf 7453277316283856453644) (lf 3522841) (lf 3522841))) (node (node (lf 18143888236557) (lf 112155286781976) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 16644882490) (lf 15235326147) (lf 15235326147)) (node (lf 141302345441441) (lf 1130512369530224682) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490125) (lf 7453367392674450538516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 15301926936) (lf 7453250302382673575962) (lf 872488965)) (node (lf 11611185285) (lf 125357748617244) (lf 11611185285) (lf 11611185285)) (node (lf 51132727140427) (lf 136354878554188) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040902862) (lf 6272586614173472079880) (lf 16040902862) (lf 16040902862))) (node (node (lf 253969) (lf 9328869434) (lf 7231979450987862016036) (lf 253969)) (node (lf 1062946280693858444) (lf 8265060173910305767468) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 1130488177992351752) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652350) (lf 7231790286609372577804) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10537312389) (lf 123151745499147) (lf 891817192172601406) (lf 10537312389)) (node (lf 33539064422427) (lf 126456051744822) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321741) (lf 138001058578458) (lf 6510321741) (lf 6510321741)) (node (lf 3326241) (lf 8781587004781436207116) (lf 3326241) (lf 3326241))) (node (node (lf 990879889489084564) (lf 16643522584) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182403) (lf 116554004594752) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 1130525564072607792) (lf 15772442787) (lf 15772442787)) (node (lf 3211609) (lf 7674539171474529533974) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221601413) (lf 125354794778635) (lf 6493992592248802672672) (lf 13221601413)) (node (lf 3288653833) (lf 125354795286556) (lf 3288653833) (lf 3288653833)) (node (lf 121510062301325) (lf 1117015867118059604) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 7010501413119470108680) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 5771886603) (lf 882806693175001126) (lf 1695879)) (node (lf 4362477613) (lf 126455380656172) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237829) (lf 1130491476795719692) (lf 121510599237829) (lf 121510599237829)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))) (node (node (lf 100065692762246) (lf 128658162139147) (lf 8191246185913173721150) (lf 100065692762246)) (node (lf 35738356244527) (lf 128649974513722) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376087631) (lf 1130512368859136032) (lf 6376087631) (lf 6376087631)) (node (lf 3391803) (lf 828747003763834900) (lf 3391803) (lf 3391803))) (node (node (lf 10805829783) (lf 123151745466392) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 128649974726720) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 1130534361105285182) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3514795) (lf 7010510428015306260502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900799099506311300) (lf 94564040146955) (lf 7453277327278972731424) (lf 900799099506311300)) (node (lf 129204227498147) (lf 819749696221659180) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 136355146186838) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 828759097586614280) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 116561655005195) (lf 7305703380186586021930) (lf 11879456909)) (node (lf 12416606357) (lf 126456051482678) (lf 12416606357) (lf 12416606357)) (node (lf 1777753) (lf 1130491477332590612) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7674566187574735667212) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 819749693805658136) (lf 1269787) (lf 1269787)) (node (lf 35738356260913) (lf 136353669611578) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517664) (lf 1130496976098770982) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195205) (lf 7010510426915794632724) (lf 3195205) (lf 3195205))) (node (node (lf 87045020344130017658339344) (lf 774704901707366428) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119311039013063) (lf 125358554284116) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407546245323) (lf 1130534362850115672) (lf 131407546245323) (lf 131407546245323)) (node (lf 3219847) (lf 999900282413105174) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 8191210135125922136086) (lf 548869)) (node (lf 123705863938193) (lf 774704903854850076) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502109321) (lf 15302459478) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234498218) (lf 6124949611188743929864) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1138699) (lf 126455380279307) (lf 855785095008075808) (lf 1138699)) (node (lf 1417261) (lf 109962705977388) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 15436906586) (lf 14027448519) (lf 14027448519)) (node (lf 16712130743) (lf 8781442887394336833544) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879587985) (lf 15436677255) (lf 8191210146121038413866) (lf 11879587985)) (node (lf 101167016476820) (lf 954863182198341686) (lf 101167016476820) (lf 101167016476820)) (node (lf 12691792317210438565912) (lf 138001058529300) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178773) (lf 828753600296828940) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 125355868651544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187618913386528) (lf 123151745499194) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025179345) (lf 1130512369261789222) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211591) (lf 7231916391796985692180) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 3892510731) (lf 7305631313796454940698) (lf 1204359)) (node (lf 15235063971) (lf 109961632284700) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1026937276963913804) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 8191020976244990836744) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 126456052113462) (lf 8781587015776552484896) (lf 95118293082253)) (node (lf 95119232770189) (lf 125355868815404) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 138000118751274) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056429) (lf 8191327221019652587528) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 6040502283) (lf 8191210149419573297200) (lf 12013756563)) (node (lf 105015642742935) (lf 954863182601158710) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625001034) (lf 1130511268676403222) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293467) (lf 7231979437793722482700) (lf 3293467) (lf 3293467))) (node (node (lf 85837127663781805736280076) (lf 15435513880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 13422510144) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 1130534359763107882) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342673) (lf 8781541973183208931348) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 16643194891) (lf 7674638252865355120666) (lf 2483134469)) (node (lf 1368103) (lf 1117004868243521564) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 126458064978004) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 6125039683181291503624) (lf 7449747505) (lf 7449747505))) (node (node (lf 385035) (lf 128651921014842) (lf 8781505953182282924068) (lf 385035)) (node (lf 3154468903) (lf 954857685043019820) (lf 3154468903) (lf 3154468903)) (node (lf 116562394103954) (lf 1130500272620437512) (lf 116562394103954) (lf 116562394103954)) (node (lf 3162371) (lf 8191020978444014092300) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 128649974726663) (lf 936857586492899398) (lf 1237015)) (node (lf 11584834534455804051498) (lf 126459139506230) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305045) (lf 1130517866014703642) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 6124994653782087483412) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 123158724870168) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 1053958868151468096) (lf 125907571875973) (lf 125907571875973)) (node (lf 129757741858980) (lf 138002669437008) (lf 129757741858980) (lf 129757741858980)) (node (lf 3440987) (lf 7010483406417541988374) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 94561892663303) (lf 828753601639006240) (lf 188423)) (node (lf 303113) (lf 1035951070067294236) (lf 303113) (lf 303113)) (node (lf 8707800064226900869260) (lf 15301558358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023651) (lf 6494001586253917896712) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 15301345291) (lf 999900283486847014) (lf 2214731789)) (node (lf 11879678096) (lf 136354744074284) (lf 11879678096) (lf 11879678096)) (node (lf 972894631594852500) (lf 1130500272888872972) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346069) (lf 128658296627306) (lf 8781587032269226901566) (lf 48929945346069)) (node (lf 4362592303) (lf 16644636730) (lf 4362592303) (lf 4362592303)) (node (lf 123160269275294) (lf 1130534359092019232) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244351) (lf 6272613642368306118676) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 15301558296) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 136354475016256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870067985174806694) (lf 1130514570432561222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506539) (lf 828759098526138390) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 7674755344256643710998) (lf 286731)) (node (lf 1008894837821505680) (lf 900819991501651996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 936859236700815496) (lf 123158724870234) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 7231754255613330292744) (lf 1941613) (lf 1941613))) (node (node (lf 614411) (lf 100064886734902) (lf 7674701306558673305632) (lf 614411)) (node (lf 59926672416811) (lf 94564040261676) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 136355146186842) (lf 14966972619) (lf 14966972619)) (node (lf 141303956054201) (lf 999900281473581064) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1543675923) (lf 112159514902604) (lf 855785096081817648) (lf 1543675923)) (node (lf 34638307581975) (lf 125356539904054) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 1130517865612050452) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326229) (lf 7305676342096147333132) (lf 3326229) (lf 3326229))) (node (node (lf 711654513434574986) (lf 109963377033240) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 125359358738490) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 1130525563401519142) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162443) (lf 855785094202769428) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 13422878744) (lf 6272640667264605274138) (lf 1335435)) (node (lf 12013887651) (lf 126454306701340) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1008918473160212556) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960495) (lf 6493929528659879837704) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552966797) (lf 4295442443) (lf 828753601907441700) (lf 112711552966797)) (node (lf 130304007577765) (lf 109962706206764) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 138002266234954) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941725) (lf 5903624713299868942348) (lf 1941725) (lf 1941725))) (node (node (lf 46731190542357) (lf 123154631229526) (lf 7969885249331675054128) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 1117009268034928694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287405265141786) (lf 1130525562327777302) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 8191210129628363997196) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682651) (lf 116553870213144) (lf 121506840682651) (lf 121506840682651)) (node (lf 1459208065340948484) (lf 128656283091008) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15772459235) (lf 1130507971886301232) (lf 15772459235) (lf 15772459235)) (node (lf 3473749) (lf 8781587009179482718228) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630814725) (lf 85771235573788) (lf 8191210137324945391642) (lf 4630814725)) (node (lf 100066766635142) (lf 1117009266290098204) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912724082885) (lf 125358553382996) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385143260282928) (lf 7674566185375712411656) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1187979) (lf 16644137018) (lf 7010528451209908797478) (lf 1187979)) (node (lf 7449468967) (lf 1117009267363840044) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 1130514566271811592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 6493929530858903093260) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 16644137050) (lf 1071971072872398928) (lf 84023517438318590189256710)) (node (lf 4094124077) (lf 112155286831162) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1130494776672829472) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 7674521155976508391444) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 16644636696) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 15301525568) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 1130512370872401982) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211615) (lf 6125057705276382412822) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1237127) (lf 109962705862667) (lf 7453250305681208459296) (lf 1237127)) (node (lf 58827831877675) (lf 136354878160924) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 125359358738518) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 7969741112153366380552) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 128651921014848) (lf 8191210143922015158310) (lf 3288473609)) (node (lf 3959873587) (lf 109963377066038) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1130514566540247052) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 8781343810401557757964) (lf 3178765) (lf 3178765))) (node (node (lf 18143619751945) (lf 109961631989784) (lf 8781560015069509140550) (lf 18143619751945)) (node (lf 4228309039) (lf 1053954470104891450) (lf 4228309039) (lf 4228309039)) (node (lf 14966964382) (lf 138001058660388) (lf 14966964382) (lf 14966964382)) (node (lf 3408193) (lf 7305631310497920057364) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627843104918) (lf 126458870366232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 136355146186816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 1130517869235929162) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408241) (lf 7674638250666331865110) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 8191327228716233981974) (lf 548899)) (node (lf 2617548835) (lf 8633895967397272535068) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 15436906696) (lf 1663051) (lf 1663051)) (node (lf 893005) (lf 5903624711100845686792) (lf 893005) (lf 893005))) (node (node (lf 1663115) (lf 109963377696822) (lf 7674728328156437577760) (lf 1663115)) (node (lf 33538124849165) (lf 1053936877918699564) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845519) (lf 16644882660) (lf 16040845519) (lf 16040845519)) (node (lf 136905708208312) (lf 7969849198544423469064) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5570256915) (lf 136353132675079) (lf 972878686393663536) (lf 5570256915)) (node (lf 101717107957927) (lf 109963377295414) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866671304) (lf 1130488178931875862) (lf 123159866671304) (lf 123159866671304)) (node (lf 3277079) (lf 828759097855049740) (lf 3277079) (lf 3277079))) (node (node (lf 86871821664394) (lf 1053942375476805656) (lf 86871821664394) (lf 86871821664394)) (node (lf 13356277955) (lf 128658162139194) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 138001058709546) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342667) (lf 7969849205141493235732) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 9060401176) (lf 7453232287984164061210) (lf 1597603)) (node (lf 11611185315) (lf 954873082634993692) (lf 11611185315) (lf 11611185315)) (node (lf 1053955576127045770) (lf 1117015866581188684) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411994831) (lf 7969669054559328321544) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7527046286980976582794) (lf 5771837451) (lf 828759099465662500) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 7822338316140471222316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322158224) (lf 1130480481410842632) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986733119) (lf 6493920523659648335884) (lf 7986733119) (lf 7986733119))) (node (node (lf 10537312403) (lf 128649974693899) (lf 8191291214212866113584) (lf 10537312403)) (node (lf 16644513974) (lf 1053942375477067830) (lf 16644513974) (lf 16644513974)) (node (lf 6241869901) (lf 1130494776270176282) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 8191264172823892541452) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682645) (lf 15301345304) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907571876035) (lf 125358016397376) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 1130517867491098672) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 6272586621870053474326) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 85771235803164) (lf 8781587012478017601562) (lf 13221568645)) (node (lf 3288653861) (lf 126454306881564) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871693) (lf 1026943874570649684) (lf 130305886871693) (lf 130305886871693)) (node (lf 958515) (lf 6272631650169745866760) (lf 958515) (lf 958515))) (node (node (lf 1302667) (lf 116557292929088) (lf 7010555472807673069606) (lf 1302667)) (node (lf 401455) (lf 136350985273388) (lf 401455) (lf 401455)) (node (lf 119311307530437) (lf 1130484879725854732) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293443) (lf 7674521151578461880332) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488019) (lf 136354475335776) (lf 8781532989073698357310) (lf 100615985488019)) (node (lf 4094009373) (lf 123151745286202) (lf 4094009373) (lf 4094009373)) (node (lf 6510338139) (lf 138001058627616) (lf 6510338139) (lf 6510338139)) (node (lf 3359031) (lf 6125012668180596998164) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 126458064961560) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 123151745499200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 1130522266477199422) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 7969732112650693017622) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1677860873) (lf 954857688331354156) (lf 7010555469509138186272) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 900819992575393836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 16644866134) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 7010528434717234380808) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 16644137024) (lf 8191327237512327004198) (lf 5436219409)) (node (lf 12282388643) (lf 100061598400566) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1130534357749841932) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 7010483400919983849484) (lf 3293453) (lf 3293453))) (node (node (lf 10330573015638421454868) (lf 125354794778648) (lf 8781650096957661364312) (lf 10330573015638421454868)) (node (lf 1564830) (lf 1008922871206674490) (lf 1564830) (lf 1564830)) (node (lf 53332689952801) (lf 1130517866685792292) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 7010501419716539875348) (lf 3522881) (lf 3522881))) (node (node (lf 35736342732817) (lf 128658296356888) (lf 35736342732817) (lf 35736342732817)) (node (lf 114912455614661) (lf 116561655021652) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355938164705535475754) (lf 1130525566220091472) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 94560952975371) (lf 6272613645666841002010) (lf 1204357)) (node (lf 6644129827) (lf 85767947239452) (lf 6644129827) (lf 6644129827)) (node (lf 58829979639883) (lf 16644882632) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 828743704423596040) (lf 15906726093) (lf 15906726093))) (node (node (lf 80999653353768227677749252) (lf 100061598367755) (lf 8781541979780278698016) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 954857684640202796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223377) (lf 137998105485324) (lf 6510223377) (lf 6510223377)) (node (lf 892989) (lf 7674728314962298044424) (lf 892989) (lf 892989))) (node (node (lf 14161191059) (lf 1008922873824018516) (lf 7305766433879904206896) (lf 14161191059)) (node (lf 101717107859607) (lf 918834385582129206) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 1130496975025029142) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162395) (lf 7674638245168773726220) (lf 3162395) (lf 3162395))) (node (node (lf 51129505521691) (lf 116553870163992) (lf 51129505521691) (lf 51129505521691)) (node (lf 13624729795) (lf 136355146186810) (lf 13624729795) (lf 13624729795)) (node (lf 141302345375905) (lf 1130514568553513002) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178833) (lf 7674728321559367811092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 15301017611) (lf 7674611231267590848538) (lf 1409359877)) (node (lf 15369347237) (lf 126457260245020) (lf 15369347237) (lf 15369347237)) (node (lf 59928820162635) (lf 1117021364139409484) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407344877774) (lf 828747002958528520) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 385041) (lf 123151745236999) (lf 7305766427282834440228) (lf 385041)) (node (lf 3288719403) (lf 1026932876769853484) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1130491476527284232) (lf 6107603027) (lf 6107603027)) (node (lf 210014640521278) (lf 7305577262904345001996) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525670533) (lf 123154631229530) (lf 936853188446388286) (lf 117108525670533)) (node (lf 34638576115755) (lf 1053942375477100598) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 1130507970409906202) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 8191327223218675843084) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489084556) (lf 112163608428568) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747322053) (lf 116554273030208) (lf 117111747322053) (lf 117111747322053)) (node (lf 8634112179769926238370) (lf 1130534360165761072) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277145) (lf 8191048005539336503318) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074183301) (lf 126454306406411) (lf 7010501426313609642016) (lf 11074183301)) (node (lf 401447) (lf 126454306914332) (lf 401447) (lf 401447)) (node (lf 130306155323533) (lf 126459139752020) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 7674584199774221926408) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 9328836672) (lf 891813892429758502) (lf 1695903)) (node (lf 4362477585) (lf 1053936877918961708) (lf 4362477585) (lf 4362477585)) (node (lf 119311307415701) (lf 1130493675819008012) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 6493947545257412608012) (lf 3449251) (lf 3449251))) (node (node (lf 100066162565254) (lf 128658162409578) (lf 7674755366246876266558) (lf 100066162565254)) (node (lf 35738356244511) (lf 16643522618) (lf 35738356244511) (lf 35738356244511)) (node (lf 6376054863) (lf 1130514567882424352) (lf 6376054863) (lf 6376054863)) (node (lf 3440955) (lf 7010456383720266088468) (lf 3440955) (lf 3440955))) (node (node (lf 12819112095) (lf 15435743256) (lf 12819112095) (lf 12819112095)) (node (lf 12027664488512300269574) (lf 16643735616) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108016365720846502) (lf 1130512371275055172) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539297) (lf 7674593214670058078230) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900799099506311300) (lf 1008900880973791243) (lf 7674638256163890004000) (lf 900799099506311300)) (node (lf 94569476931722) (lf 8264961094718503436332) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 125359358738522) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 7010555456314998652936) (lf 974935) (lf 974935))) (node (node (lf 14026940557) (lf 13422878806) (lf 7453277332776530870314) (lf 14026940557)) (node (lf 12013838485) (lf 1053942375476838454) (lf 12013838485) (lf 12013838485)) (node (lf 53332287348821) (lf 1130493676355878932) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 7969714092754625363980) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 94562295316504) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 6040502330) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944727638820388896) (lf 1130500274633703462) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227973) (lf 7969741118750436147220) (lf 3227973) (lf 3227973))) (node (node (lf 87046200935750735069642768) (lf 774704902110019612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912455614601) (lf 126458065911892) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900137643) (lf 1130534363252768862) (lf 130307900137643) (lf 130307900137643)) (node (lf 3375485) (lf 7305766419586253045782) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p40701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36f46da81130906148c2f9842724ce061a392c7eb0e494a2e13182890d9a01ec66746cd8596023434d847d0be62b7c13b87490d9a1bf406680f31a66148c6b2400b9ada34d46a68d791aea044c079800a9adf01c41bd831b24ee01ec6b78dab04c63322944c6a725020adc943837b06360c9c69152878066496c01b869b01be07b40f484371a42346c68b8d2b1a5e0a242f9852315bd4a0e9418d1ea50b0c6c18152839aa2365469c8da51b3e03cc162808b0226002e241852300154a0634d82290509497e3648dcb0dbf0c6c1ba46c98dbe35ec36492771b22096466a805123791b8e18683748dbf1b2436f82ad1b7e016c93b86e31b22097492f46e380e20884371824ea4ff073c0a6527b835a498a934c25d1b7d497e8de8cd48d931b24921c0d706ed1b2667b86df24f249846b380e701121a9c93d8da7057649a41bb80db03da07a40f28dff1a62352c0ce86c902d2058c93f46c98226019c91c924324be03341638d91049e0c340a687110e261b2436687350e4207fc2ab8186a4ff345466a805f23d549a61bb8cf70dbe49846b3803324b6352c0ce927b1b4e1a9c15d82211b220b1c034803701ce490c044869b01be07b40f484371bfe34c46f992390226148c934527d8ffa1c8293dccf70dbe49e49308d6701ce490c04482870d360a841428d7b006600dc023925b1a96067404f86ef0d921c7c1bb80df03da07a421b8dff1a6237cc0898523030d49e6353869b05720af4939c09524e549de0698376a4eb0af4939c223050949c621c869b23ca114c2288ded1bca37e41c5926b1bfe49be247856ea4db1fec3c2526b88e601ac0e980cd0df61bfc36486d10f3e1e24250855507bd49a60c380cd0f2b1c8436ac7fd0df9002e0c387210e4a1b3436a86fd0f2a033400584228dbf1b7c6e552678e4a1fac3ca52658e6a07fa92fc11300ce497a931c093032548f691e819d012233da930c1df06ed497e37d86fd0dfe1b2436686d10e6a1c8438a81ff030e15540a7525d84ba364292dc1e515cd496608c8158a4af1c5c3f58742a4ab1c443fd86e48dbf1b7c9268da70d520ddc06980d703ca077c1718dbf05120a346bd8cf70602016c0de80b0a4a707f409892518e6e493e3fe8708a49b1a6c925c0950501474e22884328e8b025c8e946d98db21d12924c05100f51f8e40187e2a48f03f41734ab5863a0dd236fcab50dbd4916203922ca48707140e381c91a9634c4920c0930242065a91fc7fb0df548f60cc819b033a345467b923b80b202c291cc69b08fe11ec91bcded23ca37ca55acab506e948d69178d7aa467034c1bd523180e248be110824ea45b01b40404ab5956a1a943329229866a1a4a3f8c07104420942370c6e10fe12ad633686a70b8a2ad44458ae10d362bac1e083b7245148ae02b91a2a4532b1421a841d1be5489e080807a95cf024c0cb4a93892615ba36fc6df15cd1b8e18d8dca8dbf48ac56d8cb506b2489c6ff86c1101a204c37186df0f521edc54984fd0a22162c56989871596359c33f84c109f2058c29a84ce95270d6491492270d822034371876d15261a9433286951bfa2a9c18e834d0706261c0b58d30a44f489c56d522b95b62b8c2ab85651bfd48a656d837b03da37fc913c55b15a548961df92238a9a138a116c22b045a19e2910c5130d21487e29f81f50af948763b68382834b06040d2521b85e20c1290cc1ed06ed485e34383350d2948560fd8986a4271b8c3b652118afa19ec25e87d90f5a133a907c76d0dc62034905520d8446016c122520b8d021afa904c76d0eaf203c3ab52078af648163d588030fad0c4e0a58312a4071cbc3d6c7f90f591f0e3e1880f0e5548060938678a3ff017c12251fd8f961f743b151fb8f5247e640787c2a3ef041c17151f58dbe1d6418947b5901e1ed28f9c6830a0647c60a584f88fdb144436186908973203440787ec895f12bc06a84b8a3df171435784e286231a041b28310a3db007c01a83d2a3d701b48f4c10300f5479e2a4820ca35b0e7c8d651e5812e12341cf8436a3c71b0c34c51e181a603542b551df80e60fb28eec06d020201f28edc78b23b31fac38b51d781b2037401c4225844a089c33c51d580e612341f651d3891e10da8e8c0730d221a141fa51cf80da0424204807ca39b04040ee8208a397125c07051c9823e131a8e3c54908d147160f08566a3871a1434b51c18202077410551bf820246f6036807aa3770404036840700f946e608c814484271524236420d8426034c10651b78a2a1a628dac6270d6146ce036810300fd46c608382eaa35f12843c287fb0f3d46b604b848d085d46ae35286a90b55165e2cf85970d6116362c685830d6146a6667852319a546860f082088ad3025c1cc91a087df121c03983f7072e0fba2b2c56901be15928d3c1e10b1e12242b551a580da121c1ff83eea34701b4082840500f946862278485085d467e24383ff07d9467635183811002200c3b7519b848608ec01c51998aa21ac28cbc537083a184c8cac5270d461f0c8c9c80f0ffd4646114827ea31f184c20e85f8a31b0a648c5c6a30ea21fcc40351898c4e461e2a486b0a30b14dc20e852c895b047c09481bc894b129425680e0a307203c4064191825206428c0c6730cd2093c2f1517f8986131401c517d85de0d6c8bdc34d068d112630b853d089145e616e86190531) (ReplayFast.packedGroup 6 0x1e29a6c05506114d2e00f80512673070c0ca4b3f8fd61c024cbc3011a6923be06980db250d231e06f81e71a5e1ae43adc63b1a610c461888b13267d0c4634d83110ce20dd49a38d3f0eb6342447783088eb71a6c46388c90eb626a2477c99713510c4618888ef06ea37049a3869b060234244cb89ba91e302046bf48ef862219c4184869b06ea23c447789bb0eb634fa59bc8110f8b200c3e24997967e059402a8cca8eb7046c986819515ce4d1c0d5813d01a6356403d816919951d66170838086230d344cb82ef06921d943bc881706ea482c4f0834d05de0d243af87f90eb21d6c407876d1b824d1c99c83110706095c0b18d71060234224f0c69b13d2156c4f0499786ea34fc04993470d36265c59b8dd903ce065c00f811b1a122cfe0b181651ab246fc6654b378d362cfc2ad8b36a43b4ca43ad880f24394d2638180cca68f34fc9208d24a68b345c9868cf88f731ee43ee8814a687200c3d5534182064a1a99bc2851b312c4e34d8b13266d4cfe34d933e95531a6c54b836115514cfe5898b5ca67b352c99dc6b91a912c4e1b4869b06c22c4a99cc34d2652484e1c092130eb54cde1b28afea66b19fc2ac86bea667024c34d8280a66307941bd532f83b649ea920c1e324814cae049932aa65b024c01e803f19d63424995c11b03620652994c2ef06d20d22947c0fb251d4c9e0b4816519fa49ec66b53258066007c991c24506114c86245863a8e131c243fe86e6a63f34e42f98d44a63b015498451a9a35232f298dc69b2633125c31d528989160382674c0671b4a367467481d725114c5e0299308a5c311fc23d92e0a62b07941bb531384c635a2988c0f925754c3e34d863aa61b046c92d523b81a6035c91d530ba6164c3466b819b19b54c360d1819d19f54c2e67e8d3303423372984c06d0d3601ec983c0d50c754c161808cb8a5974b2c68b81c71a314a5e94b806926071d0c125530184ee4bb606686d50e911d1e3fd8746a3bb4bb48ee8ce2a5ff037c1bb52fd8d36367c8f28d9ca5f71a6c21992cf087200f405052f98436092a97bc7f70e814bd668f8d03198a4bce0b2814ca5e303bc0748cb6a5df095c12e8cc0a5db0a541468d6aa5d7095c6a652e98e721b463fb86e882bf01bc0af4081956a002c96e86d124be347404081c903ae353c6c791a71b194b7634d80870116023469b8d7d03ca4a0a368c0e301de330c03692dc8103002c68e806724be4b8c16280cd0dfe1b4438a8789010249846a74d8d8c8e362a040c06725c64ba40b4816302d6330c6808d8d00da014c0408401080e46f46c38d8501a603541c592db07cd4ba696980670dc60532973c0f900f54b960b481fca5c71a6c23e848125c336248f28d86a5bf019c066929f02a94b7607780e91986492467052d3821a044c96952db89ee15bc6c752d981ee033296bc80f0eb54b56084859b04214b4e92d8d36a5a3037c1bd52cf8d36025c8f2843319da11446f452cd81e603bc65f52cb8392073c69952c989de31aa8eec28919bd464e02991dc8feb1ff437846638cc61a8c8c987f4a58f1afc406c6a323262032962cde9152637da961c05b01614b063fe8748a57f071c0ce80cd01424af637d87fb0ddd4aee048805101614ae634d862d17354ade037807d256b1aa402880530381474e24291d2a56711f42408de68dbb1e3406686dd0e094ac636892af8dfe0332956c0cd07c21bfc955c7f70f114aa6034806b1b0d4a9e10a8284a3a7024434d91d2a53b19c4332832f06e94a6e1c7928b89ee0f9a941cae700660a1293cd27b1aa9493634d847d090222266da91e51b651b368f28dea8017002c93c924d24be1b344448d969a0f1c540a64ce9821a044c92d8d389113497c00586cd00e20234945888906ea0ddc186832701a607140f681e51a46355c941929b02c601ec0298d0691134a2c92f800b0d9a49e40ef837b061a0c9c6748d2300e24a740e78113111133fe03d805300aa33fa444c06701d20a34165808d11124a9c070846f019a1bfc368871502aa191c6e38489090e372427b8dc2a54f04243238dc691131a6c04b88890be6371294ec6711a7a498c0d58304a517497c00586cd1b554a1e029807a9adf025c24280e08d9b49e492680710d521a6c18d926124660dec12780d701be07140f681e5004200dc10a8221037e10dc6b786cd1aaa34ec6738d6d1b2a36f46da819d0a460a4450346cd80ce4a1c94586cd05120a3466f528b80ce4a2c6ba52878d5206fc6718d6b1a7235446cf8da5052a06742918a069adf07a406b924d250e347a005c071001608846b7800b24be49dc1bb81c503da07a40f281df06ea0c3494e52a5a53e033294cd29901994a8e3fb8714a53b02449408dab253a016c950c07100f54a0e1628d231aae34f4033811301e60534941929f8e2a1fdc37f529da522348c94dccc900ce0b140778d571a7a4a0c0b4811325331c0494bd1d902994a563238cd0a527073c0e98d2ea523022c0468d38a51f02440da923aa50b1fec388400b801601c43389285049d4a36066923fa47e1b92944c4f702a94a0e6918dc900ce120c066526780e235be18d824e80171a9c0489281056e497c34d8021006600dc92d8d6f01a6037c0e281ed03be02d405884370872066400581e92505002e019925b042a00843539281056e01c404682cb2512019c005928b1a76)) (q (ReplayFast.packedGroup 6 0x33437d86ff0ff61fdc37787350e2a4e6c0a6837f021a000c0878dbd032a344c171819926560a1c04f8cf4a78f079c06f869b278e37c48f28deb090218ec6ff53c781be1a6c23c847d1bd637fc9e2c5d90c7d0d8e1b181e7061a09246c793b304ce35e29d8c5f31be10d8e463824903b607940e280df01ae019434d93b126e2360c6a7816925c24f0c9de8d7d26660a141438033006e088c0ca84371ad206646c4808f06c61ff4378809f19c24dfc1318d7e86c71bf439b80cd06c607f29dec24925c207946c1937102fa1d740e280df00ca1a6c04682c9019a1bfc3fb8789277a36242f9937aa78700f401f8ce1265634029e0c065277f010c03c53bd84924b8446380df01ae019434d91e5086e4a2c6c352e18d364b829d8c0df0d364ec49ddc4830c7648e29d8c26727614ee61688da6a74717cc9d153b1a7621e243fb86ff061a076c0f281c500ca4ecc9da8d711a9a023416480ed01994ed69b593b31ad54ec69d893b4a76f037c06b869b1ba2479421b8dcf25170e2494553b5a6d60c3446381db03ca071406f80db01ae019434d824f006600dc0ca84370332357c6e88d9f01da05a404682c9019a1bec3fd873506ca07f29d8d36b061a05f43ae93b10be64ecc1338d6aa767036c91753b1861a4ec44635235861a036c91a53b181b60194127825504424a6c9d882671af54ec62ec82671ae5092646381db00ea4e84124930381da4b346aa4249a742092492081e50ce21994123833303b6079c032825d04b236bc6de8d5527224c0c3f587170e764ea49d6939aa75f120c91c53ad86c22bda9d5cd5f23ca35729d4c73b0e2e071406b806502d205340a9810d0aaa06540cc81fea74f1ae46d353a59aa24da46a653a38c76359a9cdc1c501ae01940b4814d03fa04349cd424982fa1d740ed81e703ca071406f80d700ca1a6c463830f1ab2376412e8259049203b46d78d7126d23664046863b1bba120c2f980cd1ba21bfc8f284370fee373c1c4878925154e8606982eaa73f0da445748c7a48207944638d24a73b1a6c23d847f1a564794694539b833206529ccc47b01994e5e6d7830f1a414c0e163821b26054e5608981cf011a0d0c187818518424a8c391539396262d7236ac019019a1b5436547d382320c12381c70304ea1d2e3e9874aa7231a6c6b692731b294e3e34d821b271a0dc41a186b90c76352a9c6c7670fee1d041255387a70e352a9b4c22326d14e2e21b8d74a71301bc0f5815aa70f0d0c6d35385886e36d23bfc7f70efd4e0e3b5878ca70303f4175537f81221a6c1518280a6fb1a6c23792e326f718ec6c852bda57a03329bcc7fd26ef1bf40664795868603343ca8184a6eb00fc03280ed033601e49b9c70902614dc607680e51a9e4cbc670536f8222043c69b92411a394db66ca83431b5d4dae04a9280a6d31a6c04a82a1050527860b289e0a4cf0884933535f80ca03949af536781da03946aa8d4d258633729afc09f00f24d5636886f29843044c0a64b3f868609d24ddc5330982155429447ab811a09d23aec311132e1d743d589ba93f72cfc06647aba482024c33886650d4e076c93d926106664a048d882b88327024c35482e301a603f40c98ae70236070a3aec99726aa265c9208093062219c433686a70d364d7c9b48245137607c40ed819303560c1419a89fb17de2e7c6478aeb26ce0d4c9b2836118421dbc401875d0f560d2432b86610b8a0eac1e18c650a6a13329b4d2410ce21994019822124b60cca9b3c17302da33e29b2c35305b20e1a9afc0930d52007c02f805b032a065c0ed81c2a6af0d341b08380a6ab024c33889bb03b6064c0d58308a6a71a9c34d828505754d16408931790061d72986c06501da07240fe814d1a7b4a8c39c49e182de34624ddc99724820c44338866513764c5419649bb932e0c4434d8d3d26aa26a44dd834d13c209a41c049e18d3626a43b7877710061de43ae8817069219744f086be9a7b490404986710cca1a9c67d930d02de05a467c93451a7a3482986d241012619c433286a71aaa34640b28cfd261a34f6995811b0666065c069928105c60c0415d4cfb84c633ec68c8d4d02ca0c0467e4cfb82de05a467c83011a35265e18889971a764d5c6998cfb197a097469e8d3706360c7c69f8d1702d24d5267dc9971a764d4c67d806d00a601ec08293171a8e191c6a55357a6a633ec9ab8cbd26bb01b40299226a6af265c69d935319f6098c9ab4997a6a633ec4cb934180da4d024cbccbd26a633ec188935d26be4d943388665132d4d96188831f1a794d7e9ae935f1a2e05a48d88d32a6c71e9c9b0c76b0df14d760328311061a1a6c9308d3306ee4d7407681c503d207b468b8d4902d201e437287fb0e221e3c0a9814d09ee003400a8d4323ca351423d855b08514d7e69f93558d364d524cbc32b1a6e09644cb46f78e961f4c37b535d807a010466d935b9a6a4d6607e82eca6af265c69e52c3812203f415692c2a6a734f49ab8d35025a1a6c9ac8cbd00da4d4c02a92e700f646fc98580d31462288c1bb83611a7d4d669ab8d3506221a6c19a89fb025a1aa40b2816f1a2e34cc0ee831f1a6e097469d810704120704176c2ad05d94d5e0968671046a0c229aac9a906c226ea9a9c06d0d52070495a92e68daf1d2c00c87d30dad231e920869b118d4d4669786b91a614d3e066923fa47e) (q (ReplayFast.packedGroup 6 0x155c506820516191d0e3a18af6a5bb17cc6cc529d83c207b46ac4b0b961648ee1b1808101a6097494e926124754a7606982eb1b5d2c2e1b18081028e19c4332835906662c2c94e92d381a609741758dbca54b086c1a1828704e94a760f080d304ba48ee1758d549ad735240f08d3296170c3c9d683610e87156c57a471186ca2bd2371c36527590d8e06f869b06c64dea1f6cb0b06d22d521b1c0811a9e07846c7926103df1ae46c1408183de1b8c040836303de0fb40f68d8f25c24b4c96e82491a6e05a407681c501be019434d8c21261a1c5c0ce87eb19c21c049bf80cd1afa0b2c9bd408183de0fb40a380df0d3635fc94e863b01010fb6371874283df07bc1f6874283df0fb40f88147049207bc1b18169038a019469b8d83022630846b5930d0e2a33840cc819b0fee34043b3923b254a35f416486e986860dc21f6c1f1028e09240f7816901da01941f68d371b0635ac67086e90332066c680923b254a1c446808d810d4e0c0415b52e381be4c3a952d37f054e4a92374cd6b19c2092469b816901da071406b869b0dd20d0c6be828526fe088c952d3131afd35ae1248d3701160d8c0b480ed038a035c34d819d03fa1ba439d83430fd635f437a8281050e00f404f47118116071406f869b26fe4b0c6be8d6905920d0c10c86e90336340491d828704ea18ec3a48d910ffa4b8c9bb46e98226022c952818487db35ac1879337028e0fb21b1c14706c60c341ba8711061e35ac99b83ed8dd20fb401e804119d635c4961825d272d0fb61248d3f0226022c0f8814703de05a407680df01b6035c03286a90d4a1a6c03c86e50ff61b1c00c8389086e15946e885ab071a0e3c6e68dcf07f20fb2374c2491a7e044c04581f1028e07bc0b480ed01be035c032869b260601e437287fb0d8e00641c484370aca37442b886e8a607034c06b803b007a010c67593031b991ba61248d3f011603b40e2806500f21b9437487fb0fee1b1c39c801903fe0e349ad8dcca66f035c34d821504364cda9adc0d301ae066c0ce8d0919d60164981c45b016535ae0b480ed038a066498181ff0e721fdc3748d6aa60707c4124830d06ea051c6f181ee9ad71aa40f88249037e06641868375061e34fc0a381ef0aa605a4076806500f2010412e8d6b272d4a9639087fd0e6e07fc6f1c5710ac91c461b1830d06ea0d946c1436382d203b412481c501a601941b187431a6e022c61087110e2e1fec3f586ef0e024df406692a51ad201041318d7f05c64e041438de319c14a961248d37011603b406982d51afe4b0c1718ce1050e231e01e8de28e870924069825d0e860bac69d4743838a09740b4806518421c5c3f58743274209644634de3833a027a6c2cda726d235ea463d39104360b1c125436383e2092435481bf06c6361404586a903e209240df806502d207146c28c2104b2097438a87f70e46044c0cc88c7030e06142918d6b272236f413581ed26d935ae9bf93591af235ac0f693951ae13616124825d04b23612463c19902d203b412481c500ca1a6c46387eb0e2e1cec610815303fe35142b891e50aca350c27b8d48918f05a407686eb118e27826c2d35b1a75231e38086a903e209240df80ed038a037c06b80650d36010c46391e50866474c22980af1bbe378c14084731b360b1c06648c7808235d412e88c693c3019403c48c7a6b236d21b1c6a903e209240df819902d203b40a381c501be035c032869b1a6e022c0898c210e221c5c38a87fb0fd61fdc37287010e4606140c383631b1210cc22993bf1b090d8e04581c50ce219942918d8f03da0ccc6c18b1306ba107c0664249838a037c06b86710cca1a6c92081e503ce076c12488c706c6278419993711b06363c6a793c3277a35f49998285050e00cc01b8195086e06646c4808f254a0dfc9d68d7f27524dfc3f58ce10dea027a952c16927864dc40fe930d0e764dbc3f58d010dea4cac04f8ce093c3231c0ed81e701be1a6c9b593c719fa4eec4f04cfd8d521a940468089011e35446718d9f25fa474c27b85a71b4215dc49649e1a6d60d8c46381db03ca071403289e11b3235440768169254a033437f8cfd0fee000c68352a5a6d6037c34d82d10c76369a67ec8c703b64dac6a8816901da07946cc93c706c6071406980d700ca1bec37f87fb0fee1bbc39a8715029a4e6c086837f032a36540cc82e3279e0a1c04f49e1918e076c0f29241038a035c032935f254a27840b48d571ab24f2c67e82c9007a046c06681950df606643fd86ef013e0a441808d4ca54b4d7c1b188c703ca0714032930300064cb40a682c925494c0e9af93c706c6231c0f281c501be036c06b80650d364c0c0ca8033006a043421b814d0e2e1fac380878b019a0b2416582511ba237742ec929b1b9d4d7e07293a2a607076c03a93c9260607949e493d103324f1c1b188c703b6071403280cd0df61bfc9e787fb0fee4d7c39a8715051a054c9e68d54a7a30b2415f8daea79306649e381e5038a037c032869b27924e8c9e780cd05920b2c31d8ddca79f0d8c46381db038a019437d86ff0ff61fdc39a8715029a054c08793cb279b15640ff53cb99ba4cac67e53a382fa1d740ed80df0d3603b40788d6119ba474c9d18d5ea79306640ed935f050e064a9e3d36b06c6231c0ed81e703ca071406980d700ca37646b28da501da05a404682c9278e) (ReplayFast.packedGroup 6 0x4a440e280650016231c0cf929d1ab234fc6558ddd1b3237640ee84831a4a033408986fd19f61ff42f985230e421d243c8818b030e109c2148345067a15143598017072a0e4c6838276833f067c040936b0016231c318824925220714032869b051e120c06683710dfe34cc6a887f706862d743c485f325a5120e23e848286e30784318808100164dac463819f051e092494881c500ca033438087eb0ed21ae46b58da506860dc418693b304c635e2147c24901024dac94881c500ca359c9c381e11bfe48e406687010fd61da41b882632469067e040936b0016231c31882492522071406f80d700ca1a6c0cf828f1a96359c9c381dd03c234c46ff81132472033437e86ff0ffa1fdc39087890316148c6f991e5086e4a2c6f6428f80ca0924040863100164dac463819f252207141478dcb0be6120c06686ff0fee1e24969c48301be035c032869b0d724b4c0f08d5f23ca10dc9708d5ca5a7037c06b80650d364bea241c69b25a6120c9bd537d8776172a147d291132e0a3c6e5cd5103c20df635c8da4851f0df40e280d301ae1a6c1a186b50d720a3c6e587490ffa1bf406692d326f712040f086cca60747946f84dcb85b209e2147c69b171611f428f8525019a1bf43fe87210e921e4413d8279002e004c10f821d050e0a341478425030a198c21c8199016e327a0cfd36b2522071494e8d591a7e32ac6ee8d991bb207740cf8d25019a044c37e87fd0e421d243c88cfb0be6148c2148393030e109c00b818b072a0d542a286b304ee0d14683c28f0cc533ee0e2819f019a1bfc3fb8789276d1d9e27b92de8c630b8404080df0d3618ec00582db26d6231c12486a7260618c46a58da7261a0adc110808126d609249c38d4b038a036c032824f1b960c3418f83711a621d9c0b481130fee341a318c08101be036c06b869b04c618c412793b5267e00dc11085f3271518c6124808126d64a440e280650c62033438087eb0ed21bec3fd873503e21a6c18683710c5a265c5ee83430302365c0fe831f19f54c0e124808126d64a440e280651a7e377431880cd04c61bfc6b893030fee4ecc6928715061a4dc60b48c20a5674acc6f684791be54dbe6ec81eb1a494d7e37d80cca6b7474c6e8530d86fe0d0c54253039ae2370418f93b2918f4f441618d988103037c34d863b01011d6e1a18b86833f1a6c23d847f1ba247946e74081810207a40cf87438e860b3c1688d828e8736441668ddc833f1d6c04081dd03d21d0c06b869b033e36446b38ddd1bfe231c6d38285044609646bd48c78492352c04581c500ca48e406686fd0ffa1d2439080df01a6035c34d8343043609d4143923d030a062400a80030a4637cc8f284331bda10e495f8cf723a649ac6fc419f8eb602040f4874304921a6c0cf8d8f1bb235244638da506864c0c23e84810d9b1b346f85303918e369410d82491a92022c0e280df01ae019434d80cd0dfa1bfc3fe87f70e921e2413d85f325f737c48f284371bd64b861c483e0918f035c34d828503df088c12c8d78833f02040f488c7033e07bc12e923b84b24e420cfc8c70492067c650cd3704ba34ea463c4830eb609240e280df01ae019434d88c70eba34dc6509291263e03348f284370dfe350c1c487f71a4f1e241f04ca184924da412c8d34918f02040ee81e9118e1ae46ac48c789061d6c0e28065011603340cf86fb0ff61bbc04081e90d72022c06b869b1b320a049bf8287118e33aa585c6b91b31067e241875b038a019404580cd0dfe1fdc3c486fd0ffa1e443a487210df61fec377808103ba07a406f80d70d36067c8f2843707122c2c24d91d3194233e4676819d25f533e603283e0994301946504b0b81ae037c34d808103d2077424181c500ca022c06686fd0ffa1c843a48791033e10dc1c491e50dfe1fdc3c48b0b19430f846ae4b0b8102077434d80d701be07a424181c500ca022c06686fd0ffa1c843a48791033e10cc21c86fb0ff61e7c35c8dd50aee12820cfc08b0906071434d83630d72360c99b8cab1ba2148c2f98b8b04ee109c214833d068a1acc0cf43638d360d8c6ac47858be62e2a3adc08103ba07a43a182490d3603b407780e501e234cc6ac8d651ace355466e8d6126fe474c6a883639abe0d0c2f985231715020604080d70d3634741b18d1f050a088c12c8d1a86c7020406f869b0eb6020468e82c70e8634bc9ce83630492345c0458ca1038a019434d87851a56148c2f98b8b0d661ae419e83451a4a498468c80ed019a1bf43fe87210e921e4413b84270852067e30d801507260e54331819f030d1e161b182491a2e022c0e280df01ae019434d91e5086610dc6948439006a008c1c483991a4e010c1f087850f0e1e243fd87fd0fee1dec36586ff075a006406684c9022203b40728cf91a3233640da81448e8702040f58d1d04ba348497182491a2e07b469282591a364da468f834306c6022c16681e11a3203b40e280650e8634c433686650d3609ec5cd87490bce1ff48f286fd1a5611f4066474383d60204971862d1a610d8e06b869b042a086c1428d1e810319c4332814701020d8c585923b06b20ccc3a152d38d3611f424093aa8e870c3c1668249038a037c032825d04b21d0c6b58d3b1a6a4da49c78d388e87096412e830f059a071403287431aaa4e9410d8343271a0dc23a1c30f03c24b4c3a183ed0302)))) (q (q (ReplayFast.packedGroup 6 0xe3c1f0436386c637c46fb80d9092a37ac9ec8dd903de36949b892cf25254dc6040837b06c637c41c7847100ca0f841868df108e203c404580650f121e2c3fb87eb0dfe1c5c06682c71b1e49841938d6526e24f129ecc363092a37ac1c780d908e203c4045806503a207bc6d282c9255907be34d81eea7ab03bc0728ce6a76f365412e8d7c85170a2c33152c984ba36da935cd871baf09746d94d5b9b6a2e0612e8d8886c71a6c990869b0c76356c1b185230d521a9424a84911bce37446eb93c509ee155c5c092610b4d0d8e34d93210d3649ac1b182c9276e148c0e98d5b0116019434d93c51bde044c0788475019a1bec37e86ff0ff61ff43fb879f0e421d243c481850c7637bc23a80f101b2035424a8de725fa4b2413a43638a461a6c1248363012e12440158436a76f1a6c99093b6a7a70a3498653b780de356c34d8363059249ac34d863b0116148c6f780f103a6019423a80cd0dfe1fdc3c486fd0ffa1d2439086fb0ff61e7c037808101b2035424a8de725fa09d49648185021a056a97ec065002e0f82964c1990d521a9c14392c9016202dc02e8462a59337bc23a8cef013a155c25043638a4609246fe836325f9356e6ad808125920ddc6ec53b5a57a027a9c0c02b01c1356e34d926b1ab6148c0408dcb86ee37426adc5230d360d0c6ad8029004a00ac06e82851b954b3e55a8dc8a5931a6c1a18da5012a07be940828503de363a935c4910c75375e6e88ab51b89356e291869b0686356c9db809525020a141118dd71bfb025434d8285006e124421b4dd7833e36226adc3430d364c841b146d789164c3a1b1c52301021aa4353869b0492025c2488433086e10e401b8389073211b404c83630dae0a146a646d7811603c493543638d360b0c070828501fa3652124c69b1b3e025494082851b12088c0cfc2591ae9020634d80df0492067c07280f10102336c6a391d30c764e02040c19f01e2039406f869b06c6077c0f086d7259e356c98780811bae37646f88dff06861e126ebc0811ab6067c07280f101be1b5c967836303be1a6c6eb8b8b1bfa1ae49da4dfd9ab6375c06f819f01e24c3c1b181dd1a6237e45bf84ef0ab237f42cd8b869baf020406f819f01e21b5c9878d5b01ca4b3c1b181df03ba1a6c1a18d251bba37442f993d32592375a9e9c36303be037c0cf80f10dae02041a18dd527a6373a040c0df01024c3c1b181e103be4dac9e44d5b833e039407880df0dae4b3c1b181e103be4ee498793bf278e1b5c1b181e101be02040cf80e501e24c3c9df936b276e077c9dc834303ba356c34d85230be637ac9ea8dfb02da26a29eac19f01e207846fb80df27a7034c1fe859b096d1b5e1b181e103be07740cf80f101ca02049b5869b25c61b5c9e493d506862e2c5bf93d70be64f4c6bc53d79bfe13dc69853d58d3637646928ddd1baa33ac27b91d3276a31aa36bd2e306c607840ef819f01e20394077922f27a635e429186d71b794f4e9ad86b926cf33d48e98df6a6b733dc8e98df89af34f1c6f946d781024dac0cf80e501e20d8c0f08d4d03be48bc1a181dd1ab6044c97180bf04924a441c785231bfe33d42f986d726b235e2917cdd91baa33ac291935a9ab74f1466c91d31a5935366d28ce31b42148c8e98d9e96df13dc5bf4363833e03b404083630dbe355a1b1c19f01da039466e80f11ac2474c6af808126d635449718d670be61a6c6ac836306860e345c58d5b0836116c5b74363833e03b40728cdd01e235848e98d5f01024dac6a892e31ace17cc07780bf04924a4406d86a90ce219946ac8363068635940f58d1902261b5c9b38d4d245e06f236bc0650082086436b827aa79f37b46ae92b308ee067496753cd8dbe365a9d8c6b927614f2e6b38ddd247a0d0c143818b002609d29e4d3ab1b311c1638280cca78f1ae46f8538b8a720d0c2f985230a4a120c13c827b084a32cc35a835727154f1669785231a554efe6ff8523246d4ef66f686b91bd54eee9dd82c90596373c3188ddca7774dac6cc8d9d0c624b4a367c7f70d9d4eb696993aca46f1a6c91b53b98d36373c6ec91e50a4637429dbd2fd0a4636929dac5f31ba14eb66cc82cb1bb94a7694e8436a6a34a449d6818b02264d429d6d38706860df29d5c37d1b4d48be917830106594ea621c8432a74735440cd8d02a73b059403c539b887212829cac165029d4e460328169029d067e9d0819ea71f034c171538d80ca033437f87f70f120e2c1f0538b843e087430d8662a70b13dc695538181024dac124937b8eba4c7e98f8d4aa5f717cc21452e186820cec33152d385924ee294ec6ff0fee4a2e3c49239871233e291ac30d049d372e21b8d9e9a0f4a746ec81df1ac90dc636887a2833f020412481c501be01940cf8d3b06e236bc0ef81e903da002c6aa8d211b7a18c40b481131b6611fc27b814f23b60f921b8c19f01be1a6c1b8924d0c7636fa1b8c08126d6067c6ca82c9049234ec1a18ca92522071406f80650d36033437e87fd0e421d243c883711b6647946da84830c6236fc2f98b8b04f609e421286b50a3e1494009821f043a186c0c28cfb86ae198a318c69b2789120e1648343002a005c0c5842104f50dc6124808126d64a440cf8d950592071403280cd0dfe1fdc3c480df01ae1a6c1f08389071e4e12147c6b91b79067e06f869b0c7618c4124808126d6) (q (ReplayFast.packedGroup 6 0x469c6a8937f19b94fee678937f1b414fd66d3937f19ed03062f680f101ca03bc060836300ca12249ef8def1b6e33c41c7937f1b42087c3fe878707c1087e39087490f22087a97ec3dd271517b61b1808124de17b26ebc0970d3610dc1cc802b08661a9c9f480e101fa084a2f6c363010217b4237856e9a9b0dfc5ae45ed9bae0b240e883630116020403280cd0dfa1ff439087490f2217b46a6821f1526379a6a6c5ed06c6020464fcc9f0add32960e8808b1a99327e24984971bd917b61b18081193e15ba1c8c7490e42022c00a80170722061413d82750a720d5c2f69194993f375c164808b03a2019406686fd0ffa1c843a4879127ea087c37f87f70f120d0c1b184891bde4bf413a8287193e191c6da4c9f81aa0b9a10fc34305920744045869b0a4a147c24185f3084a09ec46482790872186c0098219043e087414386b5030a06641ab809d0cc6327c652805b01714fe634d93f78be62e6a9fac3630d364fdc6eb82c90116074403280cd0dfe1fdc3c4836326e24fd29fbd3191be54fd6040856f27bf122424b8df8a4d3378c2504dd786c6375c040926e9baf0d8c040931b1bae2a4c9594dd7a4d20b440e883630116020403280cd0dfe1fdc3c48dd726d6367c9ef92c9a5924fb6040856ea5934dac24493711b41375e93482d103a20d8c9d4817f25920d8c6eb93e781022a4c6c34dd781022a4c6eb52c985a2074466fcd5b0116106c6bf80950d360a1411193128837019406686ff0fee1e2404093710ade1224964417f812a022c03280cd06c6020434d936926fe0a041428287042a05fc5498de70dfa1ff436586fb0ff61bbc04580651ae633b4020841a82ff022c03280cd0dfa1ff436586fb0ff61bbc66f804104b23624670838f02fd337e37e87fd0d961bec3fd86ef011601946ba8cdf071e00f40bfc17f013d4ea6168808b03a2019406686ff0fee1e240408d9f27524f7e5498d9ca75302049b88da1091215ba934c3632636369c04a92811b2249a46c2cda7012a4a046c882591b094a2e9458de708e21b5c6f4528b88f211cc36b8dee9b8f0b0c1668d7e9a9b044c18792de86c70d8c6a68dc727524a2c9b3d367011607441a193dea6cf03940789366a7bf1a6c8f28dff1bd612041658065019a1bfc3fb87890dfa1ff43a48cf90596005c316827aa75335346e38da5012e07ba6e3cd4d1b8e03b40778d65236236f29c5c66d0cca1a6c9adc5e71735371e6a68df11b8e4a2e6ec926b81020dda6e3c3631a9a37fc23e808b00ca074416880cd0dfa1ff439087490f22371c9b58da50be60d0c9c5827b002606126e3c3631a9a37fc23e808b03a2019416880cd0dfa1ff43a48d8f1b8e36942f98343043609ea6e3cd4d1b1e0d8c6ff847d0116074403282d1019a371c12e8dbca45f17c43314dc7812a1bf43fe86cb0df61fec3778d4d0116019434d937f05020a1467a8287042a00f420dd3e3013e106c0bfc17f003135361b1808127be3534935935b1b8e03b407280f1245e4a2c0054dc79a9a0d8c9ef926b26b637741658097275e074c04580650d36033437d86ff0ff61fdc377879f0f12371c0058daf277249c46ea93a9245d371e1b193af0116074c6a693df24d64d6c6ee82cb00ca033437f87f70f121bec3fd879f01024fa49fa8dd50dbe371a9adc1d301164f9c16493ed0d724d6a9cdd39b08694d6e9d782c900ca033437f87f70f121bec3fd879f0dde1a6c8f28ded1b7e49c404b869b26b637e49d4c28d090a4ea49f153ed8d7202049f493af00ca033437f87f70f121bec3fd879f0d3647946f692711bf14fae06a82eaa7cf039407886b926b549ae9ef808127d649ac07680ef01ca03c491793e725174fa49308d60a4d735341b193eb1bba0b2c34d93df23ca4ebc0e9808b00ca033437d86ff0ff61fdc3cf93f7251649aa478c8f11b014a2e3a08789012e1a6c93893ed090a4a2c21b53f786c64ebc04581d31a9a4fac6ee82cb00ca033437f87f70e821e2437d87fb0f3e4f7c04093e927da4fd634d91e5010249c49f9c3771b9d4fc604083771b054fbe186837aa7d3025c34d93e8a7db0b2c04080651b16375410d837b061a092a9f5c36327be35340e9808b0d724fac07280f126b54fae16493af00ca033437d86ff0ff61fdc3cf878927ca1a6c8f28ded012e4ebc04092711bf24fa6242810b27034e0421b527180ca025c34d855b0aae0f7c2508389087210d26a6c08124e235349b593e186ee3662958cd8324bf09746d74d4da5620d8c9388ddd27be02046a6925f06ee1d0a92fc69b012e0a1401b84350872088c14082870cca479433685e7275e074c0458065019a1bec3fd86ef27c64f84057869b0c5a4ae40c08a6c9bbb497c6ee52b1a4e21a6c9ef91e506c64ebc0e9808b00ca369c6be8d99059e3534958871501020dec1868ce91a3e2ad46cb53e7a7aa474c6db53e5a4d23642938d3df06c63534938936b274d353604b80810d36038c07780e501e23534142802901c212146db937f19e149c61b183590e864f7c9d781d30116019406686fb0ff61bbc35c9270a7c700f405153e199c2096466f5271812e022c040869b1b4e0a041428287006e088c21a8d7b087249c402080a319ed4f7e1b185230102372c9eec6b91be50d8e1b193db89224c3a1b1c6d706c54f666de825d1b1d0d8e34d83630c754dc62388065259f) (ReplayFast.packedGroup 6 0x11bc239847708e24c3c91b419f83de02040cf856e9bbf02540704d73812e10ca0cfc1d103de030404580650926125c2478743019a1bec37e87fb0ffa1e7c3c8819f1b0e36246c8838f281a49a20cfc08b03a2019406686fd0ffa1e443a487210cca125c33684930bce123c060819f1bce377c6b98422833f03040cf824986862e220cfc08b03a2019406686ff0fee1e246c293a926d24dc40cf41ef849233b40f782611b0533b634d847508e21b320f7c1ef04924c3c3a193bd254a022c0e88065019a1a6c8f286fd0ffa1e4439081d10182022c91c8ced068606240cc93610102503c3ad4ced8d36479437e87fd0f2203040458ced1b0948e637e87fd0e421bec3fd86e503a20304045808100ca001c00a80790316061c12c83430332361491c940f820e08229d2c107041507be12480c10116019434d80d908de07bc6ec8cab1b9e074c8f284951ba21d0c6ee80cd0df61bf43fd87fd0dde1c843a487912702001c00a801707260e540c5818706a24e946cc83450be609dc21386b30c3610f433153a58d364dfc1408ceb050e11040515381a5f6108c6cc844126fe33aa9b0d2fb278d33b635c8df11b4a108c9bf844119e907be1248065018233b4237808b03a21d0c06693bd03de4a966c786b91b2107be34d91e50dfa1ff43c892a503de1bf43fe87910e42074423780d501b2030404592371b0a108c1a18439087611040c48de519ee066402e80b283df11bc06c80c101161ae40f78df125f63692952c6fd0ffa1c8437d87fb0dca074406a80c1011602040328007002a01e40c5818704b20d0c0cc8d85041248e624d86a90d4a1a6c2d393a503ea18b46414ced83a211bc06c808b0d36124424a8de71b0e0b3406686fb0dfa1fec3fe86ef0e421d243c88ddf0846001c2418d9d26fe0a0467682870145377e16680d501b2022c21c843b0882377c676937f00ba367495280b49ae7074404584831b3a09649b48d728493030433686650d360f74124930f0bce48e49cd8ddca4730924987874308e6022c04080650d3607440669239020e4d8404b9380a6c31bfc3fb878908e64d8467c540da5f61104a05cd7d26fe33829b0c38f1af148e623983dd261e1bfc3fb87890dfa1ff439086fb0ff61b940e886650cda179c34d9361012e48e421b536189361a9435485a708e64d8467c475b89361a9435485a7018237fc6b38d850aee1d6a9b0c0c1011601940038015071e01e40c38d5f03ea3202124c3dd018219b4332869b049237646c181d326c250266ee93f38bce4e6e3168c8aa6c311cc060808b00ca12446e8838f26e24d463c387890ffa1fdc3c886ff0846033422082c706c733ac9bf8d98849311cc1ee849b0116020403281d104921d0c24c80cd0df61bf43fd87fd0f3e1c849b0935106c6037406c869b02b61e3401a857127350d8e06e80c101020d8a9a8c08b03a2019406686fd0ffa1c8406c80c102fa4d440f7936909ee346c12c8d1ca6c31bfc3fb878908e601941f2424983a2037406c847301160204032869b04924fcc06682c9059a363c6be84f7050a3474019815a8f1b035410842498922074406c84730116019434d9409019a0b2416682491afa0e3c9bf828107be3384143878d08824d849f1540980ca1bf437f87fd0fee1c843c4817f07bd4fce24884730dfa1bfc3fe87f70e421e240bf8cf8a74703741b1c15b03a20364045869b0066043408c82850316061c1a193a282ff0744060808b002a0e3c0c58343049103060408363018205fc07680f106ee4fcaa00c0cd253e053a0bfc363010205fc2b753f9819a1bec37f87fb0fee1b943c48079000e0f7a9f9cdd5234e3562965c17d038e4b2c6ac93f1864e0dea9f7c0fd28094f868d392611ba9372e34d8cdf812e10da13cc25d1b0d05fe04080c106c6124c9f9808101820d8c244817f06ee37520bfc0c106c6125c6ee817f19be002c3238dae82ff03041b1848f19be05fc6e886df1b8905fe6e580c106c6125c6ee817f0596035404585f326e21e1c17387fd050e1d2413c4dcb86c6123c06080811b9611bc04580c106c6125c6ee817f059601940c193b7819a1bfc3fb878926e1337e060836302fe123c0408cdf1b960d8c24b8665092619b42f380c127f2377266fc0c106c6125c6ee817f0596123c237808b010201940c180cd0dfe1fdc3c4874127e2086c9b8824b27de37420bfc363092e03040bf8cdf26d6002c6cc4cdf86c6125c0bf80c11bba123c249846f0cda19942f393b719be060c95c4cdf99be4f3616282cf1afd05fe060817f26d64f346cc417f81820d8c24b8ddd092619b433285e702fe4ae25b6c6a90d4e0264220846916d905fe060836308de022c0408183030250042f6817f26fe4f820bfc0c106c6125c6ee848f08de338c0bf8ce0a80303041b184971bba123c2378d9f1b1205fe167817e8bdb00f422080a10de21ff43d0926881830d8c04085ed01da03c40609401234e2a4c6ae5407861e500e2f98afea803154c9624b658912124c6f440c186c617b407680e501e2500c04880ef27fe4ff41a180e3010201d433686650d360f74060856b280a4c3ca0085e723a610cc6b084530b1610345b2540580e20382060c363091e0302a01ccf1234e3372a00c3dd0cda199434d930f0bce4bf48d38d5f27ee359a97ecdef1bf217cc97e53ff9aaa469c6db53fda7f6))) (q (ReplayFast.packedGroup 6 0x109e060819f08664dac0bf800b18d64eb40458065019a1bf43fe87210e92109c674834319f7191c6ee4ce98182022c0c5801305b609d2635c69b26da50246df44279b2a0e4e3238da682ff10cc040849702fe4ec49f8929282ff124424b843326d6067c060808100ca1a6c0bf837b061a0c6c1938393084e0afc4a58c6b04e22dfa213c08b00ca033437f87f70f121c542138dc919f64e124a5cdbd09ee34821c9c3dd1b4a367c68f838f19d213dc38c938307bd05fe248819f011601941c9849108664dac0cf808b00ca36646ca82c302fd10ce1ee819f018219b4332869b0866179c6c281d103a637743238dbd1296123c64585f31ab536160cf84331b2e022c0408065019a361437f87f70e82375c1bd830d25f223c26ebc19f0866361413583dd0cca19b42f380c11bae09746c18d9106864ae26ebc3dd0cca19b42f3936d1711365e3a193cd0d9136160cf84331296191c9f24433833e125c21981d327b110ce0408377086533ee0458065276d252e91d8d7e886712440cf92b1033e022c0328dc702fd0e4e9e8817f82fe03320cfc0c101021a6c0cf807126d60e4c2378c2119f64c3c9d784331bba11f4676810b01c218d44a54433a75e0304040875b152610ca67dcc2108de0f7423c847f19da4fa498792b299db37dc6f78dd70ad53086237847308ee11c467692370ad618c46eb8de68727067c040839318420744965926127c24ec2610c08106ee30841c9819f26d601c4060808116ca4c3c6cb936719f636126cbcdd51bba042c9f492dc9b0b2c2c6d34b6596ca36146cb8de50d721d6a6f2cdd5090e373a6cbcd851bf2121c6f64d85891612546f44c21a4d6308265ac0cd24d21bf2610c393033e4dac060808b01020194610930f275a033437e87fd0f2232d497d819f072630849878071018202046c28cfb868622f435c80e1021637e2610c393033e4dac0458065184232c49d680cd19f637542448dd899f71bf43fe8791072632c40cf936b0182022c964929d0912123c9ef843f1bdd32c624b848b1bed30861c9819f26d60304045808100ca30849d680cd0dfa1ff43c88cb1196b36646ea8ddd27d210fc6e84cb18116019406686fd0ffa1e443a487210726030434d8d8506862e2c9c6818b03121ae435b8de5002a004c08b8115196a37e42b4827527ba0d5c30a85f52752108a610c08b0d3612442458def1baa32c46d0838f05920d0c0668b8b0dfa17bc2fa86b70ffa1c843a48791031633ec0c44393833e02049f5839303a24b2c93086df8ade4ec21c9c393033e02041bd8327061a1b7c930835927d64dac34d8c21254d0e4e9f5819f0102365c1c9930f26ce37645498dcea6cf4dac06080810f0b15bc3adc69b1bd636946ff91e506861e146f84393811601949f5819f1b2e4eec06686fd0ffa1e449b580c10d36355c3ad8cab1b3237746e791e5072637426cbd3eb033e4dac060808b010201946cb930f275a033437e87fd0f224bec6cc8ddd1bb210fc2b58dd71ba14bee37e87fd0f22067c9b580810ade4a76060808b1bfe36949b3843f1be1365e9f5819f26d6030404580650d36355c9d680cd0dfa1ff43c8875b1b32377421f8dd1012e4a723add3eb033e4dac03880c102fa02043ad810701c222f435c93868eb7154c35c875a9aaf4fac987490f8882243a610c08b00ca365c16580cd0dfe1fdc38a8d23184205a46ab4dc3892a370a359cd3d040510fe1c792fa884f0f7c00a838f02aa34aa1cacb870ab22dfa1c9c5f327022e2c2138393072a0d1419e86b3087a10fc33154098c5a2e2a9e7cda509263672964d36b1b4a123c37f87f70f124dac9648d9e9b0b1ae46c24cfb884615140098117022a33ec13a53b183a2074c6ec539b89361aa435281f10aee169c34d8b87190609c41b58d9882ff1bfc3fb87890dfa1ff4390937119f205fc6e8419fa4d6067a953c63b1bb907be34d939a833f067c0f78dd502160304040869b254e4c3c6ee93031b9e01cc8f292dd9ba24b7407053a98a8a198a96ec69b012a4b744a553039bba19b4332869b07ba4fca953c19f03de3754060866d0cca1a6c243848b281107be04081ef08de15bc953443388de02042b580c102fa1aa434d92b31bd2025c21991d3234e129c0df93cf14754a9e34d92a7275e37fc240847d26064ef2953c46f261d07be0f7819f27da030433686650d36124c24b93f327bd07be0f7930f254a067c0f7930f0e86030434d92a707ba47949d4940f06864ec45c5540f80e60204a06c6b91bee36940858ddea75307440458065019a1bf43fe87910e921c840608df91b0a48dc08583430436120c21188bd031209d421c809d03320a1c05b8cf6a54f030433686650d36179c9cd80c1049236120f7c19f03de1d0c95393bd090e4e8e6fb86b91bf14a9e336866507ba179c95281d10116019406686ff0fee1d0406c80c10d364e8c5c4834306d21ae46d292a704954e8e0e8808b00ca033437e87fd0f221d2439080c10d3637fc65a8df91b0a12149ee83430436120c5c58189031609d49b0c4230bde17d435b8545022e045467d41ef83a2067c060808b01020194248848b092a37bc6fb8d8b1bd20b3406686fd0dfe1ff43fb87210f124a6c69691b12745067e91c819f03de02042b780c10116124c24b848f1b9e37746e8838f26e24e043c392698ffa1e420cfc19f2473) (q (ReplayFast.packedGroup 6 0x65c019828525a6046c086803501e2126c237800b00ca030424c843508721b8c1b593c9011a033437d87fb0f3e1e1425049e99ace49ec67b47858ab231a2371c00b01824b4c0328da51b1e34bc68984f584360c3c0b2929686d74b4c0788065274e02341b544f389ea13cc33146df80164cf21b5c0cd0df61bfc3fd87f70f3e1e2493840798016020435486d70d9a0dac69f809324c6065c013811b0dc6002c9a38d3f012602040cb811b1a120594996806508de124424b84951ba237646e7838f00f10dae34d836b0c75108635486a70126024404b8cdb08d2243c6a2436b88421b5c366800b010203642378491092e030436f87851a8e32c46f79241032e023c696810d09ee2dfc1b589e88dbf002c24b80c1092a11bc06e80d90dae1b3404080650dbe350c04682c92482065c0668d29021a046c37f8d0b0fee059438a814d18d60c3c6c347858016125c060849108de036421086d70d9a02043c281ef1a8a37c404682c92482065c695810d09ee2dfc4f4c36925bd1e163c2936b0016125c060846f01b21b5c366808100ca27a49208197021a046c9b880770f160b243f58da51a3e340c38b8ced89ee4e524f4c78526d6002c24b80c108de1b5c3668d39059201da3c2c00b092e0304248846f01b21b5c366808113d236240f78d451be20b34046878493d3002c24b80c108de0364040869b13d2065c019828519da0b24678c2cd1af933b636b86cd00ed27a60058497018211bc36b86cd1a6e0b3403b44218dae1b3400580810d52108469f809324c6065c013811b0dc6002c9a38d3f012602040cb811b1a120594996875d00ca11bc2488497092a37446ec89e91b9d32b60499263032e009c08d86e3995a0382210c69b0dae1b34210863a8d9b002c04080ed01ca03c46b08cf124f6351a210c00b092e030424a849108de037406c86cd0592023436b808100ca033437f87f70e2a108463586e31a8e32c492081971a5a043408d8ce989ee4e546874c6b801602040328d432482065c6948033021a046c6858165184348d40a646e38016020403280771a8a37c492081971a56043408d84f7272a3432210c6cd011a0b240058497018211bc03280cd0dfa1ff436584950922036436b842118421b8c6f74421811a002c3ae808100ca350c6c38de7032e086c210810d0236006401f8d0a9843002c24b80c1092211bc06c808100ee35146f88d890f0b49040cb8d2b021a1d9e18787668d9b1b5c00580810d521e14366936b1b4234e4610809324c6065c08d8c6b280a32b607e8107038531ae0058d392482347c0498081032e046c6818165007e1d740328491092e12540f78da50dbe27a6210807989ee01e41ef8943a4da1b92478c00b01021a6c69f8d9901264a0a366d30f0f0a002c06c8491092e125436686df03de030416686e28f0b039407893fa8dc7023c237800b00ca033437f87f70f1201dc6a38cb124824a6c69646df8016020434d8d4325063672366c00b01021a6c69b92831af907be00580810d3635149418d9e818307540ec8d2f2482352203bc065011e4eda005d26b001603c407780ed0dbe1e14060800b03de1b7c3668ddd01e2020407780e50dc64fa46e885f30d3601dc4f448898cda199434d85e719151b3636681ef801603bc07886df01da07bc3c2d3ff1b0907be00580e501e21b7c07693f527fa0d8c0f7936b06f907be00580e501da03c49fe86df27ea020406081ef0f0a4ef4039940c8f0b19b433283dd0bce250ca0641ef8102030400580ef01ca03c436f86e30cda199424385e703dd1b8e34d8db71baa37e49fd83430d722e2c6fb85f31bde123c67646df8dae002c07880e501de36dc6ea93fb0d9b0d0c00580c100ee268a364c37f16a910ce1468a8e87db1b8c1f644278d361b321c9cda7012a4a0492e428fa49a36fa145d1e50bcd067e2b793c8801709a4005417f887212ca005c19f00160a2c0bf400b833e0a2c0058db71b0a12249f6428b833e002c36b8db6801748e4005411786860c3c57b41158d362222005c19f022a045c005828b04ba23c2145c19f022a045c0bfc00b0725045e08a817f0182020408b828b084e4dac67d828f0d721e12147c115084e4dac9d6808b00ca045c67d81d1019a1bf43fe87490e4205f41474427822e109c08b817f08661ae412e93e71b1d10ce08a925d022d0a2e08b81150d924dac9d68cfb03a2022c03280cd0dfa1ff43a4872126d604540bf80c102fa0a2c24984328d93045c213817f022a0a2c249825d254910ce3ad86b9051f369c9c38ce88517191c6f64117833e04540bf8daf1b6636fc08b93ed051d045e0cf8493051d04560bf8081022a0dec364930f0636370a08ac17f033e030404580650d3610cc36f936b261e231c24b8491092a4ec46568de71bd6373c6ce80cd06861bf45c587fd0bde17d435b87210e921e44241818b0846004c08b8115087a0a2c13a46df82fe1b26219930f092a09e2219c19f1b661254318839384c235fa0bfc19f018219b4332869b07ba10cc0bf800b27e61b220bfc17f01021b7c2198d9726d603040cf8c6b19f610cc6cb936b275a022c03280cd0dfa1ff43a487210182067c6358393068633a26cbc19f086605fc040856f1b0a191c92e4d859b5e356e1478dbe886705fc987442784ba360a0bfc19f018210cc9b5817f001631ac21381d119f5) (ReplayFast.packedGroup 6 0x12640cf44f580a2040c037807e893335446cf8da708fa35f403481ef086e033407a8da109122c2c6d244379b4e11f46be80690dfe1fdc3c48b0b259e4f3a042c05701090db6037930f1b3e1b5c6d084711afa01a40058cc503de4a4424b849506da03341efc0eb19c60e4e02892e686db367c6ce838f1a72369429184710016331494886fd0ffa1e44211843b0882366c671805725cd07be0f782c9058e360a0f7ccf11b31045613a80130436062c6c485231b1d020609880798fd61c32005d26b00160204032869b00f2045469f8daf268e024c92081971a0200cc01a810d023607bc6e891e5086e373c2378491090a123c4788285275a37746ec808d03ae0e4c06641ef801604549a38d3f012602040cb811b1a1205940868027006601e4680875d011e07bc6c1936b1b32231c2f98ddd06d609e40eb931b1bb109e6032827901990dae23784790c62373a13cc0650dfe1fdc38a8c2083df01e492f811580f2002c04081ef022a01c49b588c727b609e493780c084f31a6c8f28097082e002c0408279246e350c0cb8035086e123c21342798d36025c040806504f20dac0cb8d01006a043408d843708de12142478d5b06da0e4c066808d0112347c6d28ce324f633f21c9c0650dfe1fdc38a86471a5a33a46fb436d80ca369c69884991a290dae005808100ca34ec68b92911a9603bc24080cd0dfe1fdc3c483931b960e241ef84f70ade352213cc08124820e4c6e5803502b5045603c869b03de479420b836b04f204521b5c07903de0db434d8097010231ac0cb8035086e0dac242848f27450e4e24786de86db002c04084911b9600d45738ca083df002c3ae852103de4dac68992410f0a14840f7936b1a26024c0408197023601e4680924100161d74969836d00ca0e4c91b8d2b1a1a367c01f8165011a13d431a80cc89eb019491f43938a4207bc9b58d13012602040cb811b00f23404920800b0eba106c9698065011e1b8c1c980cd08f611f420f84711a2a37fc6fc8165234e359c1bf89b28727002c3ae936b0dc6019437d87fb0dca0e4c2f98d851a050e4e37d87fb0dca01946c28d1483df0db403c800b010231ac92081ef03aa03045498d2883df01e41b681ef170204520f7c5210e8601e463580932482340404081970066043408d81ef0bda09ac27a828f08fa0e4a27ad333050e023c0498081032e046c0869263033234049208065019a1bec37f87fb0fee1bbc38a84f504ba4f0c04f8ce1054e4c4a27ac0651a42341427a8d7e8bdb1c5c9f68cfa86db148403c800b0eba0db49b58d132482340420d87851a26024c04081970236490496983dd2566019436685ed16fe367a2f6c0810ade4b4c032808f019a1bec3fd87350dca002c3ae92410dc6024c04081970236498c0cc84891a1e365c2f685f3264e27a44a5c37f03f91b3668980930102065c08d810d24820f74959800b0eba0194366808f019a1bfc3fb87150dc6252c2f993d7272a34524a5c0651a0633b46d246e38dc634c2366c0651b3e34ac6868df1011a059427b9400883736d46ca85f31b7d0db6290807900161d0c1b6841b0182342c1b58d0e883701e4290874306da024c04081970236043401992411a0207bc2b785210e8601e41b680932482340404081970066043408d81ef07ba4acc03286cd019a1bfc3fb8715195a148403c874306da49040498081032e043468083dd2566097420d46cd8cca0f7433685e7011e34ac6f884f71265106e6da93971a42252c04792de83df1a6c14281ee86db0f74332866d0bce4acc0058d4b1a8a34dc20d836d2571106e047800b1a7603bc20d933a8a431b34987451d8a4214743314d0b801602042b780c09a03020407680ef24f24f52656cd1d1a024b6c9ca4c6b80163282366c07900160204032869b01b20374237848b092e125436680c1195a49040cb8033021a046c14288c718d636cc6f38d291a16023c0b280cd0dfe1fdc38a825d029a48d46c34c6b80f21a6c06c8081195a065c0198285118e046c920800b092e03042458c6a918f4f444638d9498d731ac1348db69b2f1b340328d031a3e361601f939c995b002c24b80c109161b3424a846f1a7635146a38d43058601da03cc00b0eba0204032869b00f232b469f93471bba024c0cb932d006a046c68481651b0a023416585f31ba210dc2378485091e1b346ec81d7269d361665688f08e2f024c040819702360434920800b0eba0194047847d0be635f46818d1f02ca0c3c0a687170fd61c0406680ed01ca354493d8ce299f7002c06080930102065c08d810d248201946d38dff19f602349d787170fd61c046c280cc995b4fac040856f00f24fac0408cad0dbd361607680e513d132b63548cac9a27002c9bd4d0f81b2002c3ae80810d3612249ef848f1a8e37bc0cb85f300660a146d044278d72109a0f7c46f00161d7403281ef011a033437f87f70e2a33ec2f98d891a5613d46864cfb80ca34c468a84f51b2107be23780d900ca01d40f78d7d1a3e023c18780cd253e4bd2635c0f108de0364032807703de2dfe6958d0d0933023401f8165269d0dae34d80d90102065c019828502360434920800b0eba0dac24784990f0b07546988d2b0dc717cc68f4499a5a6126227ac30f25e51266078846f01b2019403b8d8903de34ac27a8d0c86d7490433283dd0cda179c34d80d90102))))) (q (q (q (ReplayFast.packedGroup 6 0x332a060c08b0182045c34d8095050a00a4140828726fe4da40e88663115622640cf45218d4e1aa4234852111e21d9c18786431b1523c66c8830f1bf24fd49df8441163d067e005819f199d22ae085848701c1226608b80950d361c5e38b8284833f002c66a847d198601a40cf47678d362cf45a5841d1641198e08b869b012a0a14014936926fe0a0414380c1011607443b3810306f90cee1a0833b0d6a198a3b3d2b32552002c667819f0d9e1d76085875b8912038238bc103084d1b3e0058cd50a3b1ae466940c1822e1a6c04a828500164c3c06a80c1084e32f2060c117261e125406a869b012a0a1400580c1084e332a060c08b01821b5c34d8117012a0a04143937f26d24aa4945851d261e035434d8095084e0a122f6c6cf0de5148635386a908d24f146968cd908822da41b48b1e8a3b002c0cf8cce884f00a41bec02100f5067e0058cc319a2330465b82cd008e11040758183a57a028a08bc66d0cca1a6c08b80c10d9a07449d88dd11b32377454985f30bce22240c18b9a8183067c69f931b0181067e98d93b0822f4a44005819f022e1b341be842700e614746658dd11bba040c2f985210bda15bc35bc00b19960f74039869b27721e141ff807f00a6014495a930b14c117b624985ec8a43040c3ad82088a3b14746f986b9152637c228ec34307ba19c433283330d36147435b852117161b8c2f9830f1b2114861ee851d0ade148235bc6710cca0ccc249863587da148629193c5061e363a28ec3430d362bdc57f85230be6327c6ff442786fa045c3668665001619b434d85e7084e332c6e88ddd00da040c2f9875d1111109e33281170cda179c1be86cd0ce2067c1998343084e362469584f5861e2bf2213c37d022e1b343388665033e0ccc213449994160d9450c44278686109c332866d0bce1a6c21b8d910be64e4a21bc69b061e1b8c5cd44278cca19b42f38afc8843002c34d8cc31976501c66a4395868619c4332833307da148c31a8dfe86fb045c36686710cca067c1998d991b3e35f468f8da7061e0cfc549837c8723014403f433f9b4e329c33686650d36179c57e8b3d16960ce61a0833b0a4a147c35a85f10bd6198a08bc6710cca067c199800b0d521a9c36b8117132e34fc6a28cbd1a6e34e468b8d4700da040c1878339092a0384048842708410ce669b8d17061e265c2fa85ef19464c6c6a18d4909ee2bd459881ef8d6e0ce419f851c822f067c1c881ef00e60f7424a8a930dae19c433283330d521a9c08b810301c2024423483951ba24ee46ea890f19d50e5634d8343111e22f446488b5278a10741878d8883df1b5c3388665066607bc94892a9261e4c6c2378117072a37446c18dcf1bb234946ea838f09ee148c1f3935123620f7a1cad31b261e1b5c1a1839507da4f1421b8d891bce37c418784f715e910de35486a70d364f142918d8f1bd60c3c57f8af5083a13c45788dfb08d2118c02891ba872b11bc95486a90d4a169c1ca93c50932044c6c48de71be210dc3b3439595ee0e546c7830f1a5d12662378523278a363c6b28cb102260c3c07a8af9019a1bf437f87fd0fee1c8438a818503ea053208bc6710cca0ccc0058cc31976332c8d4811687231b5c33886650666002c35486a70d3633146cc8d9f1afa347c0368103061e0e4424a80e1012222ac450842788d2107444c43919a3e4c6c6ce8da509ee148c598419f833e355c36684990a42067c6ab86cd07221c5c54983dd0932040c0f7869b084e37446ac93b91bba17cc3c283ff256e13d4530819d19d51e166ec8d590d521a9434d85a71baa15dc641442795260f7436692910f0a109c1a18a9307ba1a6c23e85f3118a2e2c291821f1aca1ff437e80cd01ce03d467a92c507fe13d23c2c34315260f740818d67277e1b7c1ff92b709ea287c0ce8cf68dbf37fc35486a50dbd1c5e332866d0bce1264081806f0d361c5c6e88dcf1bba4c0c2f9875d97360604536875ba56a01ea38bc6650cda179c1a18717257237ca38bc56f04930d0c31a86650cda179c6ff852304911b7e2d386df1bf11b3698f89968723355c0cf84990a42067c6ab846f03de4a4433686650bda154c54984892552179c3668dd1195e379c21b8df3068603345c486fd0dfe1ff43fb83911a4d1b366ab9291033e12642f68a93255212242a9846f03de1b346e783df0e1b0e3c95646cda55211bc06a869b06861c343668b8b0be6359c07a80cd0dfa1ff4390874927960622386d2fd25891b361a186650cda179c954869b27ee11bc06a806f1b22359c10d80f5019a1bf43fe87210e9209d413d8287083a48f40c2800302224afc68a8cf700b24b9a2f6c5ed07ba121c36686a50d52169c23781ef0e1a37646c78dff1aca37dc3ad806901ea4de410f470d8d36148c5b286df1ab237742bb85f319051b7e1a186b9170e15dc6b345ed8bda1b366bc8dd08bdb17b46ec8dff068618d62f9938a8bdb199433685e70a46092444485f31bb91266005866d0cca1a6c6658ccf19aa0d0c2f98b8b23522a4c9ad415989320562290c06f02b6126600f9226822b1e443a487210a46002c6618ccb193a086c1a1848304f604540c59361031110de6f780f51abd0f7e6ea80f51ab10db60058cbf01ea33420cfd29106da12640cf800b198a367c6d3847d1afa01a403781ef086e03349e491a707be368224cc36d2522) (q (ReplayFast.packedGroup 6 0x13d414680e9151e219c54b8523083e363c066821b0e0510ce00591a9086632da03ec3430212469c00586a70cde331c6de806d0a4622f421082b71ada2a3c1488ce700a202d4947807d2346473c9128d051b6236e42658b749417469c6e381d1001633146ca8d7d1b4a01a423d85230e2e002c662806d234e3694084808b19c603a406687010fd61f44505820b0ae2166c2b18da309de13b468f8d9d02b600d48cf4a0ba56a46fa4fdc189091615bc3b349e9894e01fa4cbc00b0cc6331a487c06903a2022c35486a70d360ae40df88f10686086c4878889132e337414680e9152e09d420f92ec932f265c1a188890d521a9c34d837f261a2d748ee841d00aa2d3c8d1846a932f002c65f93d3196d243e1a180690116002c34d8cc71aaa339c036810501ce06744fe8a23143e0a4420e841f257e011467f48f183a2022c34d8d9519c635440ce80e906fe08045188a2b0e76107c4fd48998e0203323b3c0c1072a198c364c6a90d4e0ae40df86c906861d9c44485231aca4f4c67a488996aa2a3c1bf828d19b91d9e6aa8ce71b7a06742918a1e8d9336546718d511b4a06741bf852314550e560058cc5198e32fc8d483430d9106260608395031235f41a187670e2e35fc6be8d8b0d521a9c15c846919c211041468a888ecf06246be8343018235fc6a7837f16aa148c08b8d8e831303041ca8189022e18d23a1c47125b118d631a871780a246fa331c05100da4b9a31ac6a90d4e0ae42348635068613d43318db71bee0a342918a8e89eb1a9c15c8ce719ea148c27a8a8e8cc711045448b69051a148c6de46358d4e0ae46ca8ce31b4a36842918441157613d68ee842180aa46fa0c4c0c1072a371c210811701f201a40e8808b086e0d0c10d85ed0dfa1ff4390874904ea0a1c95d84f5033206240c28113278917b62908db71ac237dc07993988a4311c406680f701ea355227ac0f900da1aa495d81bd0232056a21bc6a50d52169c6ca8d511b4a36841bf85230aee2f5a210c0c10d521a9c23481bf022e1a9c15c86a90d4a169c21b83430842148c50f8b69170e2d54547809d03f2337221bc6a50d52169c6ca8ce31aa236946d0844106fe15dc5da43959b8e0744045800b198633446628cc700d203dc23883430436033437e87fd0e421d2413a8287051a0a2465b8cc10122016c1ca928f01f632e40588111033206121cac34306c6045e24b856e81831a6c06080d7038a045c69f8d451a6e023c03482cd25c61b346a5936926fe0a04142847d1a6a336c1438021008e0e540c180e70d7235aa1cac00b197a11142208d412346351a08bc0c1022e002c66580d301b619c403d88ef2699067e02a91ea822f045c06080d7001619c433686650d36198c0cf8ccf1b1237cc38b83331a560c3c1ca8d9f050a00dc2ef91a50c8637ba1cacdf30d360d0c3168afe833f198c3a181170182035c35486710cda199434d8717066614840f0819f26d24dfc14281bf006e0e54444808b00161a6c6618cbb19aa32fc6608cb700d20c3c23e8047033a039c50b92bf083a284a1cac0c1033e1aa429081e126fe06fc13586710cca1c5c19986630cda1a9c23485df0ece0da42f6830f1b162db4a05419f818214840f086710cca1c5c1998663022e034c06d819f072a0ffc1c886710cca0ccc0cf86a90d3606fc21b834309ea17cc51188ef261513d66c88d6719ee34c4187819d141510de34d8da7194e35f46718d1f1aa20c3c0ce8a1314160ce450b439583c219b433283950bbe10dc1a192b90cda19942ef8d9109ea34c2290c6710cca1c5c1998663022e0f7406080d70cda1a6c31a826b26fe0a1401b85210d9e22262ef91a48a430f7433686650bbe148231ad3ab068618d434d8aff15ee17cc9df4717818207ac33181170e2e1b3a36fc5230d721b7a38bc0df01a6036c336866500f6008c2ef83f48cc74b8c060443781a6036c005924919890e5635486a708d206fc21b8343067e17b41878d8b1a9e0e5467045ed9a3234b41ca8cd8886f36846a88d7d19c6347c220819d061e2842210ccf51aca37dc1cac19d088228721b1c6a50d52169c00591a919a6334465f8577170d0cfe34d8aff15ee10745784117811603040e280df25524c3c9598743022e37446c18ddd1b9e4cdc1c7833f1a4a044c1ca85f31b320d8c9b48d71008e006436587fd0dfa1e1c066929b01ce341a1cac66501be4c3c0058ccb0cda179c354869b11122e6c29181811bb229b40f088ef03790cfe06f930f1bba199433685e70d52051c0ee936f1ab2148c44485f31b320d8c9bf819d037e297a08bc6650182037c987866d0bce19c434d84370182037c98786650cda179c954808b01ae1aa4338869b022e0ccc1ca81e10cc60cfc135936926fe0a0414281bf050e085421087171b0e34746a7940b1ad20e3c089819d008e039c00c85ed013d1c5e187825b1a35108657e8b3d0302285219fc6650cda179c34d833f084235f41a193f68cc7199433685e70d523644698830f15fa2cf49c3818126fe06fc50a4395822e030406f930f01a6036c06b869b072a1b3c9e4837d050910de6c48df3086e0ccc695830f0c5a2d2a21bc1eb278d108618784370686347a19fc69b067e09261a19402833f002c66283430841045e06080df261e035c34d81eb0d9e092438b93c881830304005889919790306060800b1132) (ReplayFast.packedGroup 6 0x71c6d780f326d6231c19d8dcf00d6033438087eb0fa21bf43fe8791071e366465586a50d52375498784970b4e376429185770f0a108c5c385630bde17d421e833d068a13ca0c4c0c100fa4dac34d821f1b6a357c6cf837f06862d740c4931b0c5a37ca10fc07d0182087c14782df06720d0c1c98071067d0d061108244867304149b588c700e236546d38d5106fe0d041ff83911aa2329c354869b037e0ce46714341a6d636546a8837f0d723694079847d03a24a446ce806b019a1bec3fd8735068202444338564868301ac35c8da50d5206fc6f188f085bf01f4060821f26d60a3c16f834307260d04038807b072b034c06a856e85bf0b7c6ca4341886e1b7c1a18dbd1aca0dfc1a0428f8d364c8414743938d521a9c34d805300a24ad402b930b08d6287c511841d14390cfe082807a851f01f419d80c103a24dac463929100e24c3c06c80df092e1b2421b833f0e0617b437e86ff0ffa1fdc39087490f12120c9b5833b067e0e4c1f0864d1bd1087e9b5800b198e0e5498d873e8183030403e800b051e332a060c0c10016333c147807c818301f49b5929101820a3c0e8936b275a002c34d8cd5198a32fc23e85f306862e2c462821f0ffa1bf406680e301ce32dc005936b198a0d0c2f9869b0cda1a9c17382ad0b8e2e5a060d31b01810e4e23c84711bd10df60058cc506da334466682c908e201ac38640c180fa4dac948807100161a6c9d880c1199637446cc8d591bb2040c23d852306fa37749d685f3128e1adc6e7843f0f221ff437e80cd01ce4924675437d9bb211ec0058ccb020635649b580710dae0cec6ea83df1b9e4e6c035838f019a1bf43fe8791084610ec6e6805700f5030603e80c1051e1b3a1b1c2bb05cd030603e936b0dae0a3c060433f8d4a1aa42d3806b1b3a37ac6f48d5d068615dc45f433b892a18c2147c19f02064dac03886a705ce09d692482ba8183002c662834306c501f6060807d1a6e097c69d407d80fa030413a42819bba19146d742759b06097c6d74249a34e0cea08ac361067d01f60608115049201f48d38275051e0a0419d806d07261084080806d012a1a9c34d837c851f09d48d3828f1b1a469c19d842111110cee0059294851f0784005866d0cca1a6c663841b26da01b408088c901c24ae424985e684eb002c66a833b1b7d01f612480c1001601f46678d891b6a10844fd407d8182092408a807d04ea0a3a1bec2bd06fa0a0a219c00b0a390cee210852485030254005869b198e04042108281004201449a982828503002c8de8cc680fb0454124807d04eb1c5c367407d8182092403e811508664f2203ec00b198e365403e86348493045406086710cca09d41248db51be6357c1bf93dd1be207ac19985ea849309d406b80c1022a1a6c29081eb04920a0414782a70676353c9758d54867719c4332833306760dfc99f862d0a4917ae316933e8a4b1ad46c8433b8ce219941998d7f195236fc9cb833b0c5a2c4a19dc3ed0a3e149419d933e849319c433283331b8e1a6c3b385eb1a9e35446b38d19061e09222f5c3ed0a3e14940e8808b06fe03cc99f841f0dc6019c06687010fd61da437485f30be217ac6538d7d061e3294576867f25c11ba60e88d911b4e0c3c37447678d36106c9b693928a43030408a85211ab50d0634d8b5516ba148c2f98dfe84eb030408a82751b1236d46f9834127ba37c4487828e868336d46af837f1be61a6c6cf83430c5a2d7213ac0c1022a09d41a085210ece0a3a19dc5f10bd60cec57647678ece15bc6c884891b191d9e3b3890f8ade025434d848905020a9c444c64704ae35da433c57101f201440368201033227a40594767812a1a6c14082a70d6b095c6bd4521822a148433186ce8a431aa40df85211ace1ae46b245218d360dfc29086b9196633d419cc19d1456286419c8a308a4337fc67b8523033a28aa1a0c997051f0254353869b24ea0a0213ac0c1022a0a3c3b3873f00da09d404880f901c2122424982df0686193435a42df9b4e191c6d042758182045414786a90d4e0ae40df834105be1d9c0608dc704ea12242b58571121d09d60608115051e1aa40df834106861a9c15c88890ece15bc10d80690686371c0e8808b08de124c13a87fd0dfa148435ad2fd1bd109d61a1808b0e92087c13a828d19ed0d0635382b91b8e1a6c6d38ca71afa3544671806906fe06744788a2b13fe286451885330a4a18541a783410d6a48ba39fc00b0d3633546628cbf0be60d0c6a6428f9b8e1a6c20d8d7f1b2a4db41478dbf118a2e2c5ae8365043e1ff439f92f8822b1a9c060869b022a0254140828504460af4014802114164b9c34d8095050a088c4334a0b80164b9c66349fb84ae35d2433c00b25de330a381c00b0d521a946638d551b7a03e429180e10916169c6db857717ae0d845c341158d36045427ac0df0c750b7e6a793d319c104560608dc703a2022c0058115199e36246cf806904360d0c16f87171b3e36d40058ccf0d521a9c15c8cef051a03a454782750e921ff437e80cd0aba37c48d38def08d211cc5448de7088e2a1c1fd8de085bf367c1a18db51abe0dfc08b818996aa37c42ad8b52822b03040c489fb234e282c03e84330e2e0d0c8d380c11b8e0744045800b198646a4669806908f604543fe86fd019a0b7c5aa4433868603046e381d101161a9c34d82b90866))) (q (ReplayFast.packedGroup 6 0x282052c0890149112624e844889a319ec26844d58cf61352269c67b09a5133e33d84ce84f7023413d4429811e10a2266c67b09991cfe1a991788e7701bc94347338ff21eda38dc7f90e351b1e40186c68e63200c3a7472d90061cb2385c7f70e151c863fd935e8c171fec305471f8ff61e3a38ec7790eed1c5e3bc87648e2b1de43aa470d8ef21cca381c7790e391c063ee87da8dff1f743e546fd8fba1ec237dc7dd0f391bc63ee87308dd31fcc3f246e38fe61e6a36fc80f0fc11b6e3b587c08daf1dac3d346d38ed61e0a367c7eb0f7d1b363f5873a8c1b1ff430646cb8ffa1df2351c80b0d451b2640486a28d8f200435146b78ffe1a8a35ac8070d4518d640286a280331b6c00c46318da60062306c6cb0031182e36380188c13044c033927e8723071c1c846078d0a4882302c073233d10be04b842e8173024405c40b5812202d2127c071049d10c604b8430886b025c21a45f58d36181a129c07104a50946038825084ab01c412a4285812a0a1213fc09504fd17c604a91908507025414145ef8d36182a0b0c06f02c1020e03680828167024405940b1812202c205bc091016d056e037815a8bdb1a6c30445eb8d361832292c69b0c0901fe036807e8323024c0c8418f8126063a0cac09303290fc603983f087e701cc1f94521873e475228ec055236513ce02b91ba8907002c669443f8016334221ec00b199910de0058cc68867002c65f441f801632ea20dc00b19950cfe037833e87eb05d40ff43ed83ba0f7e0379258872704640aec06f02b90e460458111033606121bec5bb00710db63f9875086d7117c2cb436381f608221a2c345033a066c76043459df606847b8415980de07740ac433f80a2489a19ec62708c50ce62cd820c862307842c5820a85bf01cc1fa428f83c215ba140c621057107be08484b2832f156456841898ed61e5a060d3a106ed01f63fd871e80f706246e2807b0312370203dc07d2482062403d81db0ce2199419680c10126065c066c0270066093a060c07d02fa19c4332924103120cb418880c100f603340ed927b0d521a9c140828f08d248ac235407b80fa062403d82488313030403e8093001606240ed8197004e007c9138ccf1996033604781db24c606ac0cc927b2482002c6638cbb25e232dc65c82c300ce075402281ef013e1bc43fe86fd0e860334668847b234e334a0f7c00b050e0a349998cc4831301f4005833900fa002c16f80c103124dac463807d00f6023c920800b198e4b3465d8cbf00ce07541bf81ef1972043c0b1833d03ce334c23d80cd0df61bfc3fd87f70e6a1c54101814d029e0c342aa83ec867b002c9208cbb00ce023c931819903fa1cec3f58701019a11bc23d856f19a507be0058cc5198e3274353932b023632dc15c8ae7051a2aa455181e7150a17bc2fa81ef19a5062603e800b03120ce603d8cca831301f4005818905bf01ec667418980fa49043388665066603040c4807b867a0ce403686a900f64b9c06982de867b046c4778ae683130fb40be8311083e023c6e392410312002c6618cc7259a32ec65f830f03aa033437f92ef0fee1c549828115821e058c0a640c1a362030403e81150016332c19c807123d104560608115020601f419c92a0832700d41ec4115818201c403e800b199e045466a81930a3a0cee04981e70eb9064e005936b198a17cc23e82c9248232ec0338cbf0396023c668836d019a1bf43fe87490f22064c1438277002e08642128cc108824d6465b4115801632fc0e5808f26d60cec36b837c818301f404980c103b6065c01981150d360a1208ac07d012603040ed8197003e009c08392410ce21994199800b022a01ec66541158126076c0cb801f004e49ec0be831124820452147c28f07d90a061408d228493002c6644115820e01ec1f6800b0d521a9c6618ccf19763314187841d0be6045466a86d708d1030603e80c100160924665433980a6024c354934a85bf070c93140c180fa4904338866506660302147c41d02290a061878d80822b045458240c181820926081806d01261aa403d9249003e014c99c418980ce01a468e40c182fa0c44920809300161a6c6618ccf197e32ec16681cb061e030466a85f3198a0a140198ae703ce1472060c08f00d2002c34d86d719a20db423880cd0dfe1fdc3a0824b042a086c1428cc480fb01f49b580c10d9a06240058cbd263a34ec1328d34831303046a2807d26d61b3419d8d43071e11e469f8d390592002c65e929100e2040c36b8d4703120a04699418980d6072c07a92ac8183092403e80c1031236bc0058ccb02024dac6cc8dd100e21aa4353842100f635c415b805300a24ad402b82891a1233ac1478dcc8313002c665810126d601c4353818884930304124810100fa01c4338842100f6014c184427588021772124c2df068609d4060807d26d6002c3538cc704920cf45aa82d9151e332415b822106710cf6005931b235109260058cc719aa0924219433980160cec6668071049e0c7c98d8cbb23522dbc66942df818201f49b5827500e2002c66281011b3e365435486a7084201ec15b805300a24ad402b8d0319c647746cd828f88d606842228a0284eb46c40604189831209d48fb4281a492041c9b586a703120d8a10fc1dd01c106260388055244d030603e936b252203040c48dd105021a6c990836b1ab2) (q (ReplayFast.packedGroup 6 0x63a225c52f10be33dc22547538c5a1af2225c44b0fce244c22587e70ea624243f4870d01160224297885f198a06a409686ff0dd2210c4a98ccb11d61ad433d89228ea7112c3f3893312d1112e4b487531986112c499c6c31086254a225c7530896242666286f1011214bc42f808b034e07c437f89131212210c4a98ccb0b56129c67a4913998a24ca225c7530dfe1bec3788cc50a5e217c045808f0112069c0f889451212210c4a98ccb0b56126c253844b1225210e3788842928b33143a989338de20224297885f011606a404786ff1266254c2958944926714bc42f89690a2234244914753998a1d4c491867b1266330c36449339a2a023c046890919e2185c4b28959122616bc1e085c4908733142978ceb10bd1d4e662852f10be25a404580890ea61a7c66d84fd0a22254c49988430ab207d490f81a70e5a1f5a66dc75319b6153467ac6171225336e67a8958910f0efc2754753998a330c3648d150ea6023c0468653110e336a662c52f10be14e44a248879986022404689590b5e171c11a823f053a221a661ccf90a5f14bc4ac48c38cca1ac2297ccc312a6152c4b486c311862514045808f0d2224cc33284c10ab614bc3e486e91a09330e48489450116023c04685330a561f2437186e91986256467889650b5e17141d583c10892244a661c60f198a330a67ac90919ea0f0c68bc4e30ce61712475c90919fe2562461c94511d625a4045808f1a2e254c2888933124619fc2ad8cbf0dfe205435f83611185345e27e808b011e14cc2ab852b0f8a1f5c2be81fb1085345667a89589a070d3468143db81fe12d21e8c3d100460f6a689c0ff0169343e34886670b8d343633a85ca8dfb1bf43644d0b8d861ac2684c12f1085341e2ad852e99e318446784d0599ea1ac2681c361069533d6047808d0c1e187467a4d01847e0c22675c08b011233ac0d345f98c2a1adc36f85f899ff0f0c2754cfd8d6a1ba42fd474d8dbe1d3267dc3c90b9533e642f8cf786aa23aa67ac96519e318b42fc475f8f5a1d7a676c5af0a4933ae0fa884299d30f0c8f74ce78b6600e2670c6430d7514ae2ab852a99bb1eb42674cdb8bf6259266cc49d0c2e112a66ac5b30b6200e2660c53f198132fe29a8cbe99a7081c10280e099a305041844ccf85ba0a6a666c60f0d61332e045808f0a62151c4a28cbf1245330e661891299931bfc2964cc784460a0a661c08f0112330a662c62312b1330e24e844a9983022c044835503f2069a65fc4bf0a5932f6047847d0e4132ee1cb83f923bd32e602e80b2996f32e40e78cb6997332e47dd81d7209d32e60ea81d103b23efa65bc1d303a2401a659c7f50f0d32a66548e7f05a23a1a3adc1e102121d6a3b2c06709ee1d948ed81549963011403380e7195a0454657d2850ddd32b60d1809e995716d42924ca9858a0b0c74d4ca78a96070a652c04319470f84650c94313c1327e77d84472129327602880b298d7078c090818e9843189c23545a98b6a18ea2d1c5a90d5a168a487c09f121e07fa5dac11b03b606ac0c74b9b848a0bcc1824b97872e203a5c5c0eb0092111c05148ab8c3a22aa5c4c1df04212e06204808296ff04645b7c1e902b52db608582e686fb16f41be45d5806a047408f82df0b9f173c2ea867896d304640ad45bf8b7e19e25b2c09103812d7608c938896ab129c03f43a387460e8433c4b4ba51e06d41588b4a8f2b023416487949697165c1064b3f873a0f4a3e5c2b10f951ede02892c3055a1eda598c2f106052c7e200807e9627042c1754b0b89260b7a57fc4750e412bde01e844713c22bd69aa80a0955307ac0b04a978c3e17ba547d20907012a1e00f91bc94db4a149324a61803a46f2518c5af0b89087e037821e94470ffc03f4a1f85964aba50ec54d0d61285e1a182c900fa1d1c50a801304f528561a181d1030928460f6875c941707b48e54a038c7a18ec2da85ee93f70e2c1f349e983d201bc944499782b600d48ef494783fe0284487c7f50e6d23c61ce83d6918f150435148c5892e18f245fc49307e522ae2d785ee91131c2c3794867a5d207fa407c49323bd1fe63fc81309017111c05048098a9a1392403c1052379201624391de900715e40ff480185f619e21b1c0fb06c51ffe15986b08ffb00dc1ea47fb844a09123fcd2850e0d1fde27b81548fe71c8493247eb899604ca3f2c73504011f861cb82de8fbb01548de47db87160f823e8c48705bd1f2e22f80b48f831c7435147bf892a03823dbc0b50aa206f23d8c79f09411e9e30f86b08f3b07a40af479b88e6060a3cbc0ff08b602d23c8c6a30e3a0e0a1cec39d073619e23c7c05b0566118405a478983a61c823c2c05323791e0e36487010af51df608484b086d705a43044363896e0dac2594331836a0d8a194c3290cd60cc213cc07104f1060e04481828ef3039c95f407788f201da3bbc08d167d1dae07884a08ed3154c67e4767859a32923b2c47b25351d5608893748ea315448f34115839204523a7c07311551d260e493908e8711cc67c474181124f8a005c00b235106160458184814702240514277811a09da0c3c08b030d062e045818a87c701ac1f143e180d60f8204fc089013d1096047842487cf01ac1f343e580d60f92125c069049505560338154829f019c0a7415180ce05420a9c06702a50536033814c8847023c21140a18112) (ReplayFast.packedGroup 6 0x3dac7df816d082620ba6ffc687066a37fa7dfc0db01a2084403782eb1f853dae2bc817510713bee194849b01b60344039806f00da084477d8e290826240277dc32901b6034403682111df620e42bc891f1ca53bee06d80d1042220ac0368efb02ce05ac70b83011c8a095c1758e4890570ca406d80d100e201bc036821110563dac716816b1c8d3dae038806f02da05d47e0482b81a20bac06d821100e220ac41c857905c24192750c2e1070d32961c58ca48653247c19448379c5e059c70e432986523dac8b988371d4201c487b825d162644e27b5c329106e01bc7b58fbf20253f8e36583ac9f7f3a8403780711fc609745898ff29ed701cc41b84f122e20ca4750807100e643cc12e8b1322613a86039806f00da3a9c71c84f11d4120de4958f6b11b620dc7b6c0db01a201b40fd82111ca53dae49588db1ed620dc06d80d100de07ec1088fcc9ed70ca446d892b01b60344108883703f605b48544efb81ba036c0378efb1ed605b42b68ffc9ed7037406d856d22a13bee06e80db00da15b47474e279d1a05ac7184da38496495c0aa49319c6a058c711491f81ba036c2b648239c72208c72948a781b60344108482382c6389a194c82301b603742b6806f123e0ca47b588a71b4624c248fc0db01ba15b44118f6d00da01bc48f82611c71247e06d80dd0ada208c48f80db01ba15b47b680d100da0844729833505d60de477d491f81b603440b48211123d3db606d80d100e201bc0368e711fc605a4108906a9ed7037403980710d0a3d9e2f185a90bc9208e7b383291046037406d882b06f20d942b691428653036c038806f06ee0ca27b3c83909fa3d9c19a88229ecf20ac1b2920b102a1c042bd82e10d4220ac7aec36524163d661c08f578e3a205a448c8a303f622423eac7d523e52406480882f03f623427a0c16902de3d3a77fc92b03f6236a77dc06f00da096c12f8e591c5e39fc180830f1c3a058c4114ef79c8e097c7244ef181a20baa769c26104d2419248fc07100da41ac1308e5291af38741308f78906b20d448f81fb11ad3b2e12e8259216d3a1e312823f1a1a0c0a6ffc07100de0bc41974dfb8b5a178a3eac7b50fa937e68de8021049d37de375878b07ce001c4f04df38c02180c2ee42338ce619dc1194df183c6056a6f7c54f09c537560288dd49bdb015c9224deb804600ac018803722fe139a6f4c77f0f2517ae2da85ea8f1b037c3c647778c6e16d42ee474b88a61c9e1cc842e8def08b4127400586860a3400281850006004c37b40058e4e1c943a586f50eee001404f418b8a46062a37bc2bf0ded379e0e7811302a937961d386789bc30344067839900c200e26eec2c70495376603083d507b2137c2094dd783aa05526eac0f900fd1dc63d687708f931ba43e44dd180de056c01680e08f871f0c0d347d188221f4420a4dcf80a648b26e6c4c307a9372628992249b8f152c2d3485f8a76217a6e2c5ad0b89370e17a813b061136fe31380af057136f61db83c70071064e00f81929a5f0d946974db980ba02e26dbcd7712c536d63d487b509f136ce0a58da69b63150c0978d7e9b5f171c33a83028bdb025c04a85ed01b2025c04a8a029b4f369c76b843b1da5369e22084452019368e0a58ffc927f15642ad893e9b4300bc1274d9d8cee0c126cdcd050af9366625385aa9b2f19d412283029b2b15442344d919ed63d740ce8eb89b1f1a8c38b93289aef024404a8d6d8c4a35b26accd771ab20d0c6bd4d8d8a1e138a6c5c6af0571362604880930a9e05040e04a61819e29826bdc091012635ec6ac4d8785220a2478c4d859e020a3485c4d77812a35dc6c2819d03423d9a6c2cd770122025475a819b1de1360e25f84ce86271a0c1894d7f897a14042674d7d805a00740a24d7b9af60c3c7a08fb303463b2a6bdc091012640747ab81a31db535e637487609aef024404a80931dba407c0d18f58912b0da41b088949aeb0ae46b8c0cf05d535b611f82ba9ad7280c2f6480d901a1af2118c34f046135a635a86e10c9d359e33a83089ab302440498d579ab2355c7b681a11ded204e8fa88129ab335648124d65896e11a26afc03d13c24d543a04d5d805a035c0b04d5b8346066c7744cdd99ba18d237ec6fd099935667af81a31dc5355e0cd819d1d7535560d08efe9aa308a41284d4fa4aa05326a6c05d016908c630a826f0d6e4b5c1a3422f845e08c433c4d4b8f8a1f5c2be4d498ada034c25a4d478b1615b26a1c10b0969336e0898cda9a83023c23d87209a7f03f415180b49a77041c0ef80e09a6f041c69ac1e101c134ce24384b285430a84698c22304fd34be1a983829a5b018c4784d2b888210ec75e4d2986a60b748ce4ca199420f9a693cec502da3aaa692c4210611348e59b85289a43142c36d86ec9a3b09747594d1b821203ec7614d19807a345622080a09a13148c21146f7851a027c37b87aa9a0b1c0436447eb809a1faa67cd1e5235a187c2fa4cf78996141a384c4cb0e12278267ac10f02263ab2384c709026533ae0938ae699b7019ca004ccb80c600e2662c5b719871a2433c496989020f824b2c1e302420582158c2b112b303f405a4953856606d418449458aa202bc0e149338d4213fc9084923897a13fc267485f897a217a489c559266a24262be88eb8e02205242fc4ff266a133c3d688129087151c271452f8236)))) (q (q (ReplayFast.packedGroup 6 0x4bae29d853519094b9e29d853517ad35960488097019e03646b246fd897a1bf2971c53318a94b86036807301a2037425a840ea5bb4b748b2857921254b762ba8573211d4b6e84891630aee45a25b2c09316c94b6610881bea5a706f40e080fb0421495e92b846aa59f0b741c052cd826649440ff51858d6e47e48c252cb873210c295dc61125752b7e308861915bd2bae3088aeaa5931aac3484f599eb21af2962c5e30bbe4afe24a91dea47f188c91f52bd99fa0d947ac525f8982497a90fc6c70ede0e1a41ac4ff106947ce988840e95d718645754c538a7614cc62947c78ab2487a399c7c70e6647ca95dc6170c322b0a95cc7330f8d4ade02c80b0a4ab155c92a52b586ca4cd2959c6890b7219e2958c05901fa02c2954c55b0aae31ca637c55b18dd483e9078382a54f0d948ce52a5964e14cc59452a1958e14cc564529fa53e14cc29c8a4aa53f313429f8a48a53b12fc25e8c6ca537150c94d41b383660aea641c5350a76320a94dc5350a76296a94bc06307ad4a5625f86fc985f14d42a0853b185d37e60818df8a527156435d46b58a821ad2673c5cd0b8e0f3467352919eb233f2945c689065d4a1e38e93648dfb19ec37e528380b602e2940c62b19f949fe2188de5874a379214ed18b053949ee02d80b2a4f30d941c1492381fe02ca41ac559106a248a93ac39f091a10c2938c40b00ae104a937c4bf097a319a790cf3d0c9a3c82935c0d519bd49960fc81f313d9497e2ad8526a4bb19fc2ad92c6a4b323ac2bd525799be121423651f5a3ea28b292ac55918cd49360198284a48b037c9224925924a0e1a924c17d037d33f634083650d790e9e1d38cde8f9304240df465f892249122fdc65f0ca619542fd87c90a59197e35b8cfd23f2197a922c285006e337a91fc3c11b8948f608484b6a47716b491cc6850bb9445688a90750aee446291bc5570ab2310284ac505212948d62ad8c70a45f1a142ef5227894e14542d052218782172a908c3cd241309042e5520583b603828fac1f5136d468e1148284a12b13fc4e1420f83b6083a002c2c30009243e073890e8f2b07443ca47b781fa1eda6fbc04d2345226e073889a9b0f03c46fb4d859b0e36121fac0ed07e935262448d488ecb075c3b245d5892a175203bc0f100ed22260489094834b0d440d24047808e22220c5c1d30315202e075880a9a8f07846a34cad808a32b2683c4c11a0d14ae299852a95ef03ac57b475582de1d526c6c5471b1946461159190a02711c48094f6d83ce3db28f7c1e7031d229e2ce88a691470114451482b8aa220aa8f4c1dd02b546de0f493f09bfb0d949054d4583da0de2491c53b12451f2e07f87ca822b019c08a474181ca1d0269cc6c3236d179e045869b011e35148f2808d1a724dac6fe866d0cca179a21ec195006a1a6c93180df19be079403d400b81b601b4039843d01ba002c2b7848299db187467651e783ce3ff22ffc5ff08ae0aac8f380b500420a0a32fc65f0a59479e06a8283006e10c22f3c5e7089547762498cbaa3ab12742bd51bb8a1e1682482c515120946ce8c5829aa353144434a51a58e620a6a8d1c4cb0269467e9fc8001002232828c8c31704a545e61108252a2e716bc30e85c687c70e2c1f140b781fe02da6eec21b1bb9355629a85430a82290a66dccdb1aaa40aa8b8c54709c9454608581070b4530763168c1ca2871a242d685dca1e7040c175509580da03e48e5506b8812375264ec0f91939409e02991b88a5f079c29741a58a72069280fc5b9007140761cb8804a0270e3421d84229ffb04a4573433183ba0cc27dfc04f075d3db6247856a9dff187c2dd842d0a493be602e80b09dd714042818c5c9dcb020c91680d51d47008c8ef4e398aa2070a709c54d09d137fe0d680b29137011444d4db585c2080a682cd050afd360e2c3856699b7068c0cd8eea92570e1c2bf89258e021dd248fc6232331246e22784b28b2716642c986b09203075c47fc4f7029d228e0d180e701411c8e38587229137068c4a344d1808a039c26848978b8a224633984e8883f037431e400b8aa6037406d806f00da00ac013841f1b962b9c27b800b1249222614a80a290733a8c2228e12906714d46c147798b5a171a2f2c08b0ef117862f286670bc113460d184d0905f20bc81381a11df120be0d1819b1dc920ae31380af08d913560e78cda89a302844448132865320bc415883309aa052c1948513112d0ca6419882f09aa052c41c816502d220ac27e8329093601cc0368517081e0eac44884d11bfe226a268c4bd09a220d69a187d7106922466ff88a2906b14ec2be44d5907220bc419816502d220ac27e8329093601cc03688ff1256144c207891b075614ec2be920509a920ce41c80db01a220bc108882b09fa0ca424d807300da20cc448890102de144c207883507563bfc34184bd1b6a1342448c0dd01b601bc448483381b60344417821101ba01bc41988918ada3f3241cc83900de01b406d80dd0ada38e241cc82f1072052c46d892b123e3db241cc0db01a2084406e806d107215b47294839905e20ce6ff8890905f0ca441c882f00e601b424d840f10660f0441e4833893a20ca7b5c04313c20ebc36586e6912f37fc44b4efb99660282415c91f1df620ac038826121ed3bee415806d123e3a9a266c4bd099920ae4158efb04ba0ca424d807300da) (q (ReplayFast.packedGroup 6 0xfc088819b01da061ca0589e0a88b10ec7df5443a3220b7c9a980370642094aa20c1d709de3f2aa1fc47f13f550f623984f113f550ee23c838f07cd2e5e1fb8b96a87304440e38186a86f15d40e683f4a86b04848f74709807e1c223fbc1d70fed50ce1c584cb075932be4518caf022950c6300863aa85f03fc2428451285b02cca15c023085d41168228fb909ee4122a14c16f02d23d22a13d08320f613dc7e151d58b5e17d27ebc1691fad3f3e3128dc49f8319fc40993349e8f3d5c9f149578a7a47524a8d2e913c116a6038806f00da38b47e0826702de3f3c1808f46883f19e426c830881bb107c4a880dd00e601c44ab86850b52178a9e1c5ad00e601c49e1441f883e25464a8807100e61782a12c22f05094a7e2ec8250a44f15249134ca182c63282610c0af184136662a48d98a5374a6c94f52118c4e484232fc6010cbd33ee3118cfa911307b4444404781d2011a656c0e719594aa631292a8a53304648f44d8780ce4a62233c0ff05d5119623386af08c9012e025838b09960ec2650c1c91f951d260b48d8723b21d2400a8003194123ae2bd88eb0d7d508e03091ed028950860f981a4a83f014c03f541d85c24672a0dc06107a5069629c84bf025e133c90181a49f27184430b8c3e9d1b3e4c74681651ff550662ab920aa5b3024c04892d8a82f0d847ac446b8122025c23553bb8126024406780d727755056334866b0255504e07c80b4a82316c41de85c4a81f03a400252958a6a4a52a06c16f02c638baa05d27d0dcd50262eb867893170d844c554078d12178a91bc3cf246d500e2628ae6a8030ddc0ef81e5037d4aa62d982390b8d32160ed8ae698db4aa46368c84a7bf090c9ef53f9838606fc09b93f8a7ff0bc4662429984de0a629fec3c908d94fee1de84c309d14fe60498038a16b361487d8f0d052a42d296cc0cf01ae4b62865d0cb1e7e0a5489c53f786ca0d8453953f586c20d229f9c0cf05c54fc602b922ca77b443c791829521753d4617a93bc9c6f1fd4405c0491015389671b8f751c4a05a47a84fcb821e053a71bce511c6e05bc7e54e5182c6059472842778be609da9f6c03700662b9c92d80df27d3372c03d53e7874a10ba5b7c32f16de0caa967c353259d31ee33f8c7aa7cb06340de81dd0255135627b84d4a7c70d341b08382a7c30d349945095a12a3e5a9efd19b27a24f7a58ac68921b219e2580cb0116294f7e09b830495df0d8457753cb82221e52765d3cb1cb63b2c85753dd97920d845be53db865e049433c53d98b8e19d42d885b306124f5e09b8038a7a30bcc17a8038a46f0ef491b50d985ee43623cbc05d0f2d4f2e9e893caa1b30be401c4e85891212c2738ce8521b209a47384e8584be0984742523782824f4a58acb5f06d22c52621d23718854f561b0834d0d7e4d141a553d39b860c241798038a7a3098c12b8e68a79f050418553cd8a9e45fc01c813909c945ee185830905e20cda388c3610e21425684a9004989b0d848bd4c439886156c626509582ca3a5a4edc9db13ca156c4ee4bf7a12a2fda9e5d0d51d9639f28cfc06b233d4f260dc86b0a78f2d441b48b0696030d941b08b00a77f1a1c9df53c58a96342a08ec11d023e19e29e1c6850bc54efe17c832aa75f4ebc86a82611cf930862a88c20a77b2b9c0dd53bb842206ea9dcc2e11eb94ede310823f276d497629b925ca76f0aec15b80a705d54ec62a0919ca75f097c9d6c2691cd14eae9d58ba2a3e347c45e453ab935a14045d253a980b602d29d3c01b005601b403983d908214ae62498412a3e32f5428089bc8d071a0c260841d0a6e156c8f892b90a4d49c6209927123794e8e2a583bf094e489427584c327461aac2368463036a1d142d153a38a9616ac2d081b50e8a11921f8c39707e147c62ad84c123e14e761a993998d020d949cc539b8cfe1ee435d53998c5a0b747ac53979eae1af23d0d2690f414e563429392a3f747ec29453938d8614543484d998d8614546cc5391a72214d429b8c28a72331542a08c32895712ac25180e0a71b153c272538b8a6a2ce28c2c53723094e1e33984c32589407e2db901ea70b4acc01c5381877213a29bfc03704894dee33f814b1bfa1ee63dc84f8a5fb0d4c97e535ba6b60e029bcc7310edd4dd69b184a0a6e31c7c377536f866e0c129b5c33526d54a461b2862d25214db619a91c29a4719fc260855b1a461afa484c9090d7d4dae0a083048f830d4c3e08d2ea6d305947f853678a764a820cbc557032d276e2ab855913b54d8629d8533189d4d7e38187dea6b71dbc3988298a6ab12446f28cde8f7f01cc3df47338982155439989baa6a70e8c16f4bf797ee140c4e05351980a14044e3534f83f626129a6c12502b91f563ea857aa69719ec99b53478212084499fc0df09694cf61708a9aa677058c2be5339825a0c226b4c2dd06a635a299bc35303f64a1e94386a2a65b0cd434b532b891e35ca636c55918d94c9e2428d72a63f493c3c3531d866a486a98dc13d04860c22989c49d1a094c36979805d03814c2e24e864ea60b0f1c2e4530385c22a9297ec2d91eb94bee11085e2a5f318e488d52f58d561732617c5ad0b913096220864e8f5f30bc61246e38dc61eba979c1bd038203ec05a52f1804200dc1e94c25984a14f42998c22984b309429b8c4c998716b466152ef8d021af2976c2db0531) (ReplayFast.packedGroup 6 0x9c48ef939505bd09c606b837704e223dc1af88ce8a3f189c8cc435f869a25b41af80d9012e024c31d862d06c2376c8b09051115a2044363851f129d22b63a9867f127522a68fe852c8bd7025c04a85ea914319ac33a85dc86bf18444b188ab12d90a2630c8d288137026c144835f11421a1c0678091012a0cd417588c10d2522861af868701b2033c04b801d012a00bc17182f1066a0c0c349944b048a1aac1288a03228520be0f9881b9ed23bcc0d090208dab024404981bb01ae033c108854b16c918fe06782eb06b90d7ea5e802501ae0364067947504c20d7c1bc8097012a024c31f902f21a2433c29188bd11c60d6c450463f804a035c06c80cf28ea09841af8d5d01260de465b8065012e0244043863f206e40d476d8fb5206611ec07284f705921b74a1d463f81ae0de41348261004a036406794751cae0bac86b435f81ae0de404a809321a643bc72b903886bb0984134826721590a2647b827112da026c1348065019e025c0488087012a490c4678db705c6222c13790ff21fa3c2487d8479071e03941af835d255909c64558962813709c46b8809b12b625ac34382890d8648a2144ca610d0e18fc14486ad24510a2631182888c7f036406784b511da255448a82e1093a3a02144cd65078211aa138c09b12b609c48a1427388f20e3c6cb4271915652e204dc09b27e635dc4ad40e9905e51e204dc09b01ae0dca052c091012a38240528e050512382a052c28d0522396204dc95b1156025c0488087012a024c530863f103622b44b688f71aba233c4af835b1c8239dc7068e931cfe38cc138826f04e603a423c838f039e044c05288990daa1074392809b030d18fe4ad863f1c8623b231fc95b14c222ac72180d90c7e22a44b3862d06ca3a6a721c8ab01b218ec91d495f812a024c73c94bb1c85256e4af895a9caf0d0c4588365111d36860ce81fe92bf257c4b14d9780d603ac956495f92be1a1406c8da11ecd237e38888de92bf1a1406c80cf012e024400e8095005e0cd434986ab14060bac91c82b91b2d230635582b8800b067400248858122025415a895f110a09bc4604e099c12395c14a8e74a97b036406b856ea9770d0c74854b981b218ea673c62319cd221e2898886a96f188c2e248918a9a0f244488cfa9157025404b88aaa41318941e79208a96b0aeca59c0fd01654e5e1b0939727c552c6151931082a3043c0a854afa4da1eea4a1c943287552b622880ff090a12caa55d26d0ef552a622d8cb89df703aca1d84411df5529e0ea8fcaa78303c49e05433809a50caa52c621294716d42fa54a1869a4672a4fc417195508ae127822b060552761d28cdea9370cac19781e927b6056a14cc34f05311ff601087fca93300dc127549785e60c0aa4ac2e52927189411f8778a92318942e3548f8202082aa46c4971a6d3f360e781c703a63f32a45c0ef01e603dc727548980ca03bc15f88988f7319fc3dc86bea90f12f433f93350ab213fc3dc52cd821e07249664de9871a10946f483aea8270144a09548580b6344aa3fd3e9073201eaa3bc06109c53bd6a3f94771de9520e31185cca903153c274547f83463bd25adc1a303363b6a588cb5b06d22c42a3ec4f119411bf614884450df9484e0e580f50e0945f68be835b242542de85b826504b6435285bd0b704be42ba697c54d09d533f667e8f571a5d51ee33d85430d8d51e6a3c8ebe9eeb2014011807e9ecb3b147b2819d1ee951e67b7819d1ec13bd677a819b1dc151de0d09022a8eb36840704ffb80822782713ce2702ea05a47fd4fd79fae05d40b48ff09faf51d47174e619cc205d47eb547582d63a0a730ce6102d638aaa39c25504a20c84116547180620f52a37c03d013d51b6089814ea8d7044c0c35469891e1c9aa33c16b28cb13c44b84fbb83963eeaa31c4f10a0d40761fb901ca8c30e3c23c83e0a8bf00f44f0545d8c322ac2a2dc0d301be12caa2cc12502c1515627889c2a59712149655429803e51521a4c2ef069150360f5815e9c3b50a4a068e1ca8af02340458edca8ab00d41ea46b383921acc0a65453888e228c7df86d30df12e060828b80a8a318942e252db8c424f12517ca6712f207ec51752d38d8616aa401c0f51005475696e92da958308a41274abd823223bc0b04ab9a5a607740de4aad8202084253cc48d073e0b7a4d8c5591307260c0fd81f912e1260e4d881f5145121ce9f5863c90e318748ea46fd958a1bf456094510d0a470c34986ab157e2ab42d68dc51b5e48c41fc85e28dfb2b04a288a79158a2afc55686850b5a4e5454e8abd05c221c42e385c90c1e1aac1d583c30d22515455b84fd157214ec37e487193062a7443888730476090c1809453156e181c8bf85130d5a1392a29d395157a19ec29d94531b8a183ca2a92a6a8a714ec28283ab15721334a2987a8a8ab0d345445453a3064ad2a28cac5066a2cc4560868905e221c44398ac5157e2ab419a823b0d261aac3528dc51986486c08f8dbca89f050490d5279891e10ba3e7c35524f1158e2b1818724fa1f3a9b5c2f126d551362a6846c99c30d4436343db88a20f6a371c7d7102233842bd44498a8213fc22486e30999512e03a93ae9027148c81847ab8d02204c90540a5871e11e4035808f039e1c149bb818925821fd421187ab03020292a24c62705c918c61c6804f0c61511e1168252a817))) (q (ReplayFast.packedGroup 6 0xb3495792ab03d63b1c7b28ec509da0f92167ce451d8611cc2138eb300d2071447f8ec50ece3abc07a82cf09ee3b1c0f681e71d763ab467a82cd061e022c9578d87255605a470090351ecb101c3ed8ebc859f391476187671d5e03d423984271d6601a40e28f651d760794756808b059e4abc95583e4859f391476187671d5e3d9475d81ed1d8e15dc23980f50e92380447f8ec5084e3acc06f82cf058e0b047648eb51d6e40cc20383e51d7a4aac3d184a1286224a2819ce451d861d9c757847301ea1d244298e009ecb391476187671d5e11cc07a84271d660b346d147679c8a3b0c23984271d6632bc0ed81e103be38047568ec71d7603c427b876691ff39147618473084e3acc27888ff1d5e32bc0ed81df1c023ab475d80f10ecd23fe2788e451d8611cc7bc88fe9c8b109c75990331c8923fe0b584271d66054c47f8f64a06b034c0415033a0662c4c75b5033884e3472817c593096d40861308eb29f8b0d348be4fb58b6a18042ef4f65861e3aea784ceaf1c96380247fc1c503d207940f68eab19ea23fc7634ea396ca3aea72bc0df01a601fe2008ea300fd109e2138eab01a6395c70091bd00422de41274e57884e395c75544279eca109c7844f798e324e0c1f24f65849e008406991bd1e11109e21380d3049a051c6b28eb71e8709943ee8eb0884f034c21382509e133804782c0d304d2391a693cec501a6349c7008e4b1d5e46f40b580211d563ae47828eb3063e093a782cd271c8b380406991bd00aa3912693cec51a4e05d40ee8eae9def151c2744ef589ee0f9276ece011da709a475b4e93861a093a742cec30216098c75b4e798bb239de24a82de9cc7099c7584e5b84522b045bc8d649c1b0b0c1688eb71d92042c24594049acb040c12891bd0d123aac7258eaf1c1a008c01d80571d720c6c75d8e5b1d7a3b0c7258eaf01ea019c08180831cc6100475f847307160f843c392ab0d9635941d78eb5087224a473acdf30869398e761840b0bb230c272dc0571d7a392c7578103061a2e04762816b01060ffc75f84f102a6476c1f14e59849e00cc0ae4e5784ce3ac475c8e55863e48c2212c471071a1092725c10108423ac41328e4785d63ada657ceb3195e2bbe5778eb69c8b096c7584e4384be3ada720c38d2889368e0ea8067061e003c95792df25ee004c125400f801a003c6d14e0d8392072c75583271d75382e06a80d3019e099c7008d97196d38267608a791d7d38161348e009b6f3ae49338eb09b6701fc02a8eb104ae214c75b4d9780da040c0704d918332063a6bdc1cb05861c826b2c08d05924aba587cb0f1d6d18161d186049abf0e7c3024ccb873a332a6aec0d50c79356608082631c0134a623b8ec899ff3ac465bc2651d6d32be21082571d6130c63218ec8984f015c8df4b79863e3ae25b5c48f29392d9618d8eb896b30fec0424b11889e4b2a587c5d915fb097c7594afb87f601fa577c25b033e3ac2530c6b91d8d291615687969437029c0e14a0180be05124c6c9d1148a30c46138bb728422daa4c5cef51b2125a65e1836116f1259e4b38b0f06d22d624b3c36506c22bea4b1cb1106ca0d8457e495fa7ee29d41b48a8492b74224725816d1f892556586836916ad24fe0b6817302ea3d0a49dc0ed25c924be6958f9e925324a47d484451d8524a6223843b1d81249678482c91e3124761c58968922b125494f85d9006e0b7a0a9c1c909e2054a0d2c08d034923b603183d891c703946af48df802a0f9a46bc8d704c2096c72d48d7a15e099c73448c99192382c12f8e06919309841348f049183079c93148bd9316263245cced31ded117607f845d1d0922d612d82611cc522b6456905b04c23912456c26704b6391a43dc36106ca2be2052c0a511ad21de093818e814b029412f8e1a86bb21ec1ae887710f60d7472c488f820a507a442ca390a0228da440c36515dd21ee132826704b6399a43bc25f1ca921b61aa834d143515f60fd89250af9216e1a983551401215e21c8cae90a7040c041484f86c25282425c613230920a61b6829a904314f498945eb8c4617aa40ec4bf025e133a20ec09701220254049809d1e223b7420e8181119118fe66d8f648bd715341e4846a86bf151c2878cfe84e3143c8b8409b8d461c749f1402584e2026c06c8031004a0b7a1a2c6ad25b1009606c8031013600948ef41a58592361a052c26104d23de2012c09b0d0a0d7c06c80cf0122025401785eb07fa144c2008cbb004a1abc3568693066a093c0d286d5025a0c0415d82e310420d7405241a581ae0dcc048802d019e084400e8093028a06946ab8345112a223a1a2c0970122119406b802d02b635ec6ac8345117220a46d988b4834b035c1b9802d02b6033c108881d10a6215c427885b109607ec1ad814b1f8d009604d835f0bd6025c04880d901ae00b406782110802144c34280250062007404a802f27f205140d286930d56280c90d83050cea51d42ef41a59ae200bc19a824f0bd6007406b80cf04220244012803127f2144c27e80d90ada39c449f89db125222e442b892f1306069448e45eb8d0a036406b80cf0122007404a802f0d221a5c45683770ada1aac19a82eb237a17ac12782b90bbe16b47388245127e221431f88df1ced2086436888110f621dc41081fb106922b634280d9012e025434886ab14050d7e04d80d90062) (q (ReplayFast.packedGroup 6 0x40d20c5c4d5001e3b1c23e80171d5a04a409380cd1d56032c086803319ae062c7008e4b1d5e072413c8ec91e0a09ec129830d1b0d09e60668033049e35943238eb68317033475584d5001e3b1c23e80cb021a00cc36c827903aa3aec019818a8e0b123c8e246d9801e3b1c01a807f011e000476089e1091e10bc376856708721b5c2b884a089ab003c763847d042e3afc0668eab004e00b403f8ec30eb6122475780e103920414700816909aa13c46c18ec489ab085c75f80cb233d11f6013802d00fe038c78480e109123b0a007c033001e3acc74980cd1d56075c10b8ebf09ee032c08687f70e324e0c53092df00220f9a007c0cd1d5611f410b8ebf019a3aac0eb84f701960434530800f25bd09ee01a808d011e3ad47608491022f180466f4017822e3acc72180171d92045c75980cd1d56073c04582171d7e032c0868027005a01fc13d86d901c2365c083810b1c023abc761816908e613546c38ec7061a0c3c6a28eba8db3005c76480cd1d56073c04582171d7e019c065846f0922125c3828ec11d8e4e0c1c784f707cd005e08b8eb3019a3aac03f8b79002e298418783731d75005e0668eab022e3acc00b830f1d762de42134017842e3afc24080cd1d56073c065808b00ce1c149c193490db2045c00b8eb296f3085c75f8481022e3acc0668eab039e022c03380cb061a2984125d3490e0a1b649c180178496005c1f04a61842e3afc0668eab021a009c016807f01c63c240708ec30912121476387651d81045e08b903886f70e54070418b96ca093a08bc2171d7e009c016807f022e11bc239837b01c1045e066821702fa298413d8eab039e022c75f80670196043403f889923b2062c3fb81171d8d2986a0a88a10bba19cc0954429824e04a42ed4217819a3aac10b84291d6611f61878ebb061a109a214c18b042d086e57e8eb6842f085c2438ec3092a30c210bc03523be10a4700847d1d663b4c019807f042e086a23ec76708530ffc761864d1d6e086c6938d288437033475580cb021a009c016807f01c2365c07181071c023abc0b481c9029a361c8ec80010dd6278210bcdb3253e3b220c5c0331d250336016802700fe0334070818b1d763ae418e9232819b03540668eb304be391a0c5c0cd1d6601a40908ead0116032c086803303a2085c13d847d0e4a29842378495092e12443828ebf1d8e3b040c4852303160e3c1a1821b085129860668eb3005a173e03f825f04c23adc6cb8e0088fb085c13d81211d5a07440668eb300d2022c09281230196335c44c847d08e611c475f8ec10b9e29e223ec21702423ab40e8808b01960334759806904f62264016802700fe11bc070847d1d8e3b0c3ae81051d6e0974700447d88ea0dea13dc027005a01fc0718f0901c2122c7614217804e00b403f8ec9042e038c78480e11d861224530421b8bd20a1475a42179d92086c530827b281a0334759806902423ab404580cb03a24d2436c830d1bba092c75a821704be3ac41508eb684f7120423e8e08843701fc10d868902bd086e76481211d5a07440668eb300d2049409180cb006a00cc66b86790b6a0a1475a821b06862de413d85f31d821d145304b798116032c9609377090211f475f91e51d8103365bc80cc8bb7174c2ed8678819700cc72b80cb049d0dee761810b020a3b72065d0371d9239e475f837b1cae032c086807f19ae0c3417c90510c6e3c140928eab0ade3b1c3fb871927063bd2828ce57207300cc12850379cae00cc12782d120723aea73cce57206e3a8c72b803505a239e4764503996ca395a81bc0cd1cad0dee72b8033049e395c1bd8ec905a23a8a705c15523b650ea1bdce0b09223b0424b8ec7092a3afc72b810d006601fc1428eb505923aec1bd91b7061a1d947554e0b9cae009c016803300fe03841428eb505923aec7058db6a06b0944782c5d12811395e75982cd1d76391603f83769b6711dc240847d1d863afc76080970e9d000e0ea80671e1205a40018e450dca1b449369285029a003400a8db31d9224543a18ebe9c8b3c244f0400383aa019c7848001000e000c020814d1d621c6495187f127061d0c75f85d91d9236ce23b82d1255d368e03f815a9a4f1254657c07f004a365a213c07f06f10b3e076817513c109de165827680ff109c75987671c8a3b0c03f84711d820b3c75f8caf1d8a33d62008520995f109c7598e451d8601fc23a8ec703da3aec0f58eab061e078475781e719ea3c242bc816b206e1aca03fce451d8607146578eaf1e0a380403f8ebb03d207940f68eab19ea3b1c2bb8d271b463b14277814f0e321b6c2854da39e0a38041678e571d7d349e1678ebf084e3acc069816b1d8a10046d9407f9c8a3b0c7848f051c02368c6578eaf059e3afc2138eb300d2071406f80d3059a226436690351d5607ac7638577206e080c03f8d26a06f034c1bf8e46a06b109c75980691c8a3b0c7848da3038a0b3495792f7059e3afc187824b0026395c6c3816b1d89368e7228ec31e120b3c75f84271d66037c047808b018e3b04756839f03c607940f38eab1d763b1c6d184ef23be100476250338dae1282657c4271d6632bc700825d1ecb46c475b4f0981e203d478448ff93c2001c1f042cf884e3acc167876784c23802167d0351c8a3b0c23982cf1d56078c756808b038a109c759806903ba3abc07a81e91d76) (ReplayFast.packedGroup 6 0x1de2749c4150fc2104a746c36905de3f02040c0811131395e0fc8e569d0b16b498c85dc9cf30bbc1894cdd8cf63372739c67f06c24d5c7ab86be9cc751641ef84e49cb7148419e44b98d7a12e43274a618cf6298272bcdfd1eae1f3a725c61925d9391e3168c9a9c8b122c25b432783d20c9c1ef4e4386ae02742a2918b053d38ee33d8bfc97f716d42dc828497ef2fdc9a88bfa9c630234980477d8b361df2116c22d065d389e0a590049c3f419c7ed81691cd138361ba910e94ef26047048a9b1b9e0b9453b4e09866a2cc253bc2e114ee2abc1c9814b1fa2099c7174e058a22478a066c61d019938061b093349bbb07240ff4dd782e2200a6dbc1710fd528660b7940a93ff0f04a4149fd943227fc1a689fc94330d4c1a78a189b673a7c2208e9c9b47369c8054d978746477a6c8c021006605126c1c033006e4bc467383d69af304f409b901e9acf01844784d65a72a373a6acc47f0aea13b41f394af0a0d1e0e242842e888710ec22187829a9f05c440192510fd51c2608887089a1311ec6844d4b80be016c0e04d478bee35e41a34d4585e24ffc9c24d4199aa514269bc23f27a5248e02c89229a6b42842228efc9a5703ec686c05901651b6611f86af0db23434184480190021a4a694d3d127d219e2584c7111611349e619861b15c114a629985571a9614a268ec5ef057612443a54d1b806e09fa36ec91d09021b7267fc033003e091266bc055245932de66a85c8916b22d47398267216532be9e8830898d3359c2e44c318796384a5bcc5ad26092d96356846c963f08f4587c13d06112bfe0f983830e3a15143514afd87563a1a530c54314c12bbe2a18a3a94c304bc66e4999812e123c69a493b9dd624ec639495b894e084a49dceeb0a0a312a462c6431c7522f6634855919011fde0ed948e8fb727c44ec84ff13c51d9e74687671e9605cc718476782da059c70f475d8c4e12ca3adc07109551d26713895a8db30ef41e784e127a5173e17a81371a010a761ab861b013a151414e44d5877e34ba213c6250b950dee315887086d71b148cc42c7803e04dc97942c1847a050c1844279a5d64b8c62e424b81fe02c210dc6750cce0caa0ecc47503b21c820c5c8bd06ca0da44cc418780a62c7a0a4c47501d6110429181870e521c940c486f50846001c050407f8d5a070a00bc0f515fd003e31c863d092217ba001c00f031638040018eb305820b1c12c8eb71d6a0a847584003802e3abc0078427019e062c700807f06d63aec7068ec3000609e200bc427020e3adc00782c31d760b047598d591b6d003e0a4800f084e0354067810b1d86005c2e78eb28293003c10d8427031638041bd8eb11d0a005e00b8ebf08ea11dc7638ec90bb2052200bc24b1d56109c0c58473090211fc7618d1b1d92005c763437b8442062c70082511da6109c03f810b1b663b0c76484730bb23afa007ce45001d0dae5b28278801f062c7009021001e09e60c58e012462398a007cebb04f2003c759427b8b161c12007c00f001a0004186824b1d56075421380e3031638041bd8eb7020e3abc0b48d4f13c1003e186824b1d56075421380e3031638040328721255e1cd4951800f04f63b4a007c24b1d560754213818b1c02003c03f8ec31a36042c7578eb706d60dfc7568d91127512ae1108cca84f7109c0c58e01020e09ea252c4891a8d11f617d8cca884f391c1bdc18b1c090cee7788dde84f7000c757422d845a094213cc767031709e413d818b1d6d09ee7a182798206041475b864d1d85062e0c58ebf04f63b240128e4b1d5e01b403f802704f23b0c0708ec11e1211cc24b838f1d8e0f842bb92ab0f461284695830f80ae46f20c5c27b1d92349c75b818b061e09ec7648d271d6e1fc457e430f84f63b246938b0e84f709ec759825f15dd09ee13d8d510fe20c3a13dc27b0c560094036800f0bc20cec02a8221007216dc2ee868924610cee315827b0bc23ac41878e5b196d0c3e3218ec324563ac413d8ebf09023af41c583e10f0e4b04082802500fe3ad467f8219280a121476082e7050e09da13dc27b090e190c761427b804a01b40078cd7195e3adc12f82651d663ac475c8055044200e41d082fb0bb6510a13cc4911b2d092e0078da2842f11cc3ed418b84ca3ac20a4c49305be00dc12840039d720c3418f831b1d56000c75d40cd8b5e172a065c621057901de0e68d40804f042c94440179c02005c0138ef11d6d005e012807f0eba005a013c0711a39005e75b8e0104ba3acc237807f0ada3abc700816900fe161c2528ec5118a1764a2a8ebe801f01fc0168027006a085c75f80171d5a003c237847f08f211cc7638ec11d8610bc2558f6c801f003c763847d0196005c75682171d7e0334755801f004e01dc75b833b1d860524757874923d638020a4cf6500ef01dc57e40cb801e3b1c23e82171d7e033475584f11d8a01dc759800f1d8e009c01680cb03923abc725858b1c02097475b878d1a6d032e065830d0292109c75d4149819a3aac03b8eb3061e032e03b8eb3042e3afc0668eab00ce032c125800f1d8e009c016807f011e3b04247837a80ef01dc10b8ebf019a3aac086803307ca1e2c8ec824f061a375c751407789aa003c76382171d7e033475580cb09e23b140c5814904f63b2413c8e0102d23abc2c5870500ee3b0213dc0171d5a04a4093803319ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45320a4c0d519be05220a6c1c902d605320a4d1c7072a31b48a44005828e48c417887f10d120d64196830100da01541fd8025237a03543f892310d120bc41ac947f073a001439284ab021a101c0ea830d0cc6067c210922b03fa0b244928129072a168c4b880e9029228544ed864d226128560b18167213905260018f611f4205247d2497183aa17c4143897110ae336c50a8f350eca3cfa50accb12056428c0a490a892e3075444c864d1f1922664b884f102d62262492c02517f62c5244cce0b1ee1215e0b389708e4b37cc66f42c980aa46f43f881fd000a48c434482f101aa0d64a3f839d03aa0c34331819f0842101c1fd847708e604549148d51213e3ccc42b8fa6822b11c42398fa11e6245b484c81a31bae34f408a4005a46201548de87f10d12009403682f101aa0d64a3f84ab03aa051c0718663033e108420383fb11421744782811d025207f491482c908e611c48298f312256442c0029098859348c402a91bd01aa0d64a3f87f10d12009403682f109560fec203819f0cc6051c45085d1023a0cb419a8f05025248a475e81fd098a0434186842124562494164864d1a290b260ea814700ce038c16492df11321c9432683950b46411449d863f1429345683681631f012496036805507f6101c012819f2462198c8de87f1028e0d6406a947f11420c340ea814d0e261fd407181a50d123c14255811f025207f475e8d870586249481d90ff1a2a3e02450c6891142450c2ee832d09560d0433983011b16139415c8627032525c6928814c8baf19347dc864d1fe63d247e18ecf1fda066c0a4432388e611dc238916e83fb0c8c20383fb24560154210819f246246f4331830d01c606ec6b092931dae3cf40e88f91022a058c6ad92a30e7207f44b885d722c60dfc89a45d78bae13c41bf912c9f2340a4852909b1dfa06840b394649e7b015493b91bc9e43058c6ad897a9daf3ef48088fef1dae3f240e3817125120dfc80192671ff135862108663037648ac7b18f73000606746b08f4f1caa3e426b0cfa328ce3eaa191c40707f648ac94983231e9e3eac7d184f10842067c9188f73061a054c38c938328760f947d4848124523eba2ebd00309e24562191c3232526009420383fb245601540368421033e48c48de86631ac23f24852909b1dfa41fc18682f12436038c033816709e2022493383210fe2054484784ab254607541618129255e3c1424090a68647175c2c1822100da00946de8129076e17041fd8055246246f406a87f10d12450c1918d288baf4a4c012922b00aa01b414392310bae0d640cf8f3d237a198c06a87f128fe1a2479085d105e24a52790c30d050e19147908cb120293cf6186922b1e79175e918830d050e4a4c91585d7033e3cf63318fef19623c7a2ebd231061a4a4c012840707f648ac1698f3d24520c8c801915922c6457c08781c91f750c8e11082510ba2175c02a806d06464c2494ac679025212aa79ec30d050e48ac32290151962198c79e52938442395490d824ea513066c08880e7008a494a68ac04503423452914c39900aa01b4110809707f609442eb849124624c3c86c918526aa0f046f99229068106960ea81a4a4a313c47bc52298fe21a2402a822100da0bc48de86632612033c15c839d1e0a189c8bf83d8a44f0464477815a9f7713c47054fb38b5607842d04e7589b647222dec6210b7a09f42fa41d183a2073c0e481d52049074673a81c703a23f1a73acfbb1f6535465608d510d1239d28e5c09523951e260458788a43b13bc759520f8a8a150451b520d80ae0f628bad1750c8a44d2905d2c30615182608787f90c1147f692081ba9e1f02340448f0ea3b707cc9cb51b789da13bc7ff519f83ce123c57380351b95462e33586750bbd3be62348ef908c546162488726a2fb47f4295516186b648728a2c3c114613d7e00e94709eb712442174e219c4205b47a64e1582d638527aacf5f1eb60dfc7aa50fd946614e45ef50d3a1a61ce2868c365241d12668688498a1a74a8c75950d186c20da450650cf8256407a859c3610d6e4b1c96b865d19b142b60fd93e2a10b421483f8645214d421632686432109422689f910f0c8e4512828c2b51aa20d7281ccf8f210e058c7fb50378c0619e2166c2cd0592433218ac31506e940d60938194a0430da499a500b86d2482a6d0c1c71b41207629a881c9433071c50c415382d6054a7e8c67f25250a6630a82989ecb0234a444f578a1e4e8a7a5c1d1281d3d0e21d84249c8b042c7224f0988e627ea77ac2a3248d3bc6153920c8b0701541a0445d8b061172775c1dd25a93b762a69380910f15344434ed381224fba764c69b25b53b1e072945e87b712141ed4ec582ce5102761c4ed287d3b060cd94389d7f1b0c9134d2b836a34aa447c409111d28c630e8a309d7b0224a2b4ebb8d36199433686391d73178c75bc4950c753ad607f94a89ca30be49ed4d698c3235a26ffc1671ca133661a693f48a7b14f466c4c0f8ae24d9a17bc2f72565300e6018559181d03ee07d8dfe9b43039c6d04eb3839e51b2758c47b087615dc80987a10ed53abe2a485ab0d56118a756c28d28dd246e242891a83cb07946ef4eab8c02331a751c5470a221b0c2d046c98a92188c25385278782118a221c6c9252a1bfc221852691d715644754e9f8ab2395a746c14b1d193a763428dfb2462) (q (ReplayFast.packedGroup 6 0x19e425d806d237a033c06980d503fa108433183350306126c205863f0a32329c071830d046a09d40e885830be248fc51882e104e60d4c0748a63149e29c4523867b232d03a66ab80e9103611cc0f981a513a6364c14e4273941220bc4c441d18956499c08a8147084207442b88005033e060c24d82870c124f9c1394281895600142108115028e198c19a81830936174c3448055237a033c0a9863f01a60bec036828106451b7633d8c608c7f12ac1108005033e0bec02a806d22fe1d9433c8bfb0db9174e02a84ab24ce08848de80d501a6033c19a819f030601b494f84010ba60fa444c93e900722c542b784c50c7e31b439246098c4e00140cf92310cc60ae434484651be6468a139c60900061e6c1398f871f120124051427381120dfc1618f6f04e63dc23cdc64d1f0918260a381d10f3618243268f188c1322841bf81631e363b7c026819b0c111e6e03380451962028c3cd908c814711c422084a126c6028a3cdd07d2132327c161879a924b0234044808f1e2122863268ef284eb1a24086810f0226407c01c8d451eaa177426182749133060c24d84ab0442001417d842100aa102c2d191ab253e0fa41f585db23ce2284357854b0a92371464e834121e62262450c0050306126c20583eb07d2174c110929f084201542d581bd21e61aac6e2834111320a9c64e8cf91d5d226615c895b050a10bc65548578a1e1f6e2a384ea8ecb45fc27446dd800a1abc6c58dc50b051ace30b94a0830701548de810501c6035406980cf095608840029231066a1a241868663033e0bec9338421022a01b43ed840102a6060c28c917f2902330c33c8d451e0a0d042da810d10ae1acc1d3856f050e26c43b28cb11e75060e0a380670ae2329c3598f050322074436e90971ee63bf4847909b20fe40a402681a11e960b0c838865f0be234d4850828708f2060a36ecf211f163e547b1800306fe067451946b38d120c3403385dd2286407c1a0810d050e215c0e486b31f163e7c7ca8fa31f5e000c16180890db9215e03390971dfa429c847909b20fe022416281d50db91d967d18fad0eca3ea2359c16319621acc796837f1e3d1f6e205929f0ba60fa4694856f22fe168c31f91748e4b45dc32391388c7f24ec3ed45d189e213bc89841fd83fa2b9a255c30505e248c2214c42909ee13bc8ad4429a2ba13c48b443258996356218bc4cb009a0ec208ac11524620c9472a9227060904569188055237a1fc4344811505e20cd40c9d277065904569188193062e499c02a91bd0fe21a2408280d5019e198c0cf8005044201b408a84ab02a617442328149085245fc6618c3a8853198c02a91bd00da067c91880cf01aa1fc40c99267062e045434482210956054c21485d1844212ac34485d70e4a174491f83410c4e0ae22ebc3a527fd174601c8431025216d433c44ab87d24fa41644429822a064c180926700aa46f43f88105019e198c0cf8421000a0884036807b0592102c0a484650a32329c5dd89d3148e0b840f98fc285930fa421480388503102c28c8ca724c509d62ec8f05081604a428c8ca7031d0456918819306020c5c02a91bd0fe20414067866308420014110806d037609d42ec93091e0a102c8bf84fd022a00e41d2846502924c1c518898c822b001402a91bd020a1fc413a85d9019e0884036819f261248c40c983171e0a45fc31583010cc61084983840b0a3206ec01a8a31068204541408d51029230b45dd8b7113a6291c33f91da84eb01b402a91bd019e1fc49188193062e0c04191842124ce1a2408280d501a6067c002822104ea0b22191c673219d0b2620585d307d234a48bf82c91526168a164c567059247c449d89db05c23fca164d019202e1ae480241fd806a04a469441499b4e368c0a48ed4832748c417892310fe21a2479e832c8293111c80741158c4e256a002c05500da48ac1fd8025033e48c43f8868905e2054c2558005022a046408e85d106023fe432686431fe9045691882f1060a009402a91bd0fe24a4c0fe800524621a2403682f107f6067c0a984ab01aa034c3318421080e499c0a4856f022905260128055237a1fc494992310d1201b417883fb033e054c1ce80d50cc6101c9148725114104569338115200e3d347e38fff200a400476891b7008a068c77d4115a4ce043408a8f05025207442eb41158c9a3fd435c8ff2800b48c402a91bd0fe21a24012806d05e20fec0cf8153095604341ce80d5061a198c21084072456051c002814903fa04542e8830524ce22843928323210a07240c9411580aa46f43f883fb080e01b4012923105e2067c3448153029207f4255810d061a198c21085dd0cf248a4262812910ae0e5431f8115059118fe0a381c91f9a075c81642c9a456101c02a91bd072a168c8e186630376067c1fd82c90c9a18fc89791330eca44e231fc93b12f50b2631f82c901d1215e2038421033e48c4331805500da009417887f10d120fec0a984ab000a05242ee92290cf204a40fe8147021a0c3493381d1022a064e32681928593215c44c4193a24a447c42b8f8482a719b498485dc829348c402a91bd0fe21a241868663033e1084012922b00da12ac1ce811d023616d42d685d106820c0409d91c30326189c0a48153228e11dc8a5415388e612048a7414982920b2427883e50f1647640a98de720450b268a991170c8e) (ReplayFast.packedGroup 6 0x1aac61791730b563c842d345838ef21abc3558c2f22e616ac2d283f71d0908b62d88e42843752dc2c186670cea19b4339822d0232056c0f4821a9e770b941ae4f33a60e177a002c0050b913c868ee8e849a2f373468b4f1f804a285465885c4843716cc128821a9e370fec0e88dfa93df28bc0f981f913dd3bf626b86789c8716cc6e64db99b72504c20a49fd93fa390c1a883571509374601b8023048931be6378c7e82af1a2419681571ba134ee1608d3a9daf0f1476b84149dcf0f1420a805309d53b5e02984e6800b001420745db87d2131c2ed4ecf86a62a4218ec2f1063a1f4e3e9815a9d5f19cc2db8e5589ca37360a18dcc9c23384460c4e4386aa27f240ec81d18252e1e29a853b170d38463098bf29c1f51dc2724e0b8d5e16aa6f9c4871b2d379e08d81949bbf125c0704dd78c36390a6e6c13b007136f616c935694c312f4530492b8a72051a410c24d280d1b8e29d85591afe4d0c371464b8c2e2082324c6490c9624aa6d9c119065d369e30c82dd109d368e1aa947a97e3046c0a24845908a483c5f84d9d82c64b32601cc030aae156c6024d29828234a48b84d8f815e15440df4bf982963f023d5c14b0ab61eaa51bc1810a72363a3afc75f146e150c29c8bf88c6f18dc070488191022c0c440836916991dde31b8777091a32aa6c9d0051d2e05a48484d8380c6242a3e1c7c30a5935e648584e49adf1abc15e4d6185ca41d2450c4e901b61314261823d046e00e2436c86d11422d326a8d429199535160ee815e9a83035406f82089a7b185c5f94839898a165a1afc35f107210ec2238e108b2f165c0e04d3b846e242a69bc54f028201cc17f917100c6373269ac965157134a60a0867726dd1d966c883088017002c3b24d238016472a0fec00b03f90b2600582c88647002c19141e58016079268bc00b1a6d1b6600586d8996f002c65b4caf801632ba68ac00b1a812666005899899f3002c6c14ce98016407a673c00b1af1336e0058d2899ab002c6a24cd3801635ba665c00b199511f6005847c804f002c0134b1580162c52658c00b19a9327e0059474990b002ca464c6180164f625fdc00b27bd2e6e00593cc95ff002c9e84aef801648da54dc00b21b1296e0058ce6942b002c6de4a118016377a505c00b1a7526360058cd292e3002c5054961801628424adc00b2335038600580e08073002c01c490b801645fa483c00b2301240e1aa81f3070d229e1aa8afe90b7216c5138357153522861a68351144d21162a18541146920760fd89c88ebf14d45774349830220743af8348907b189c05782ba8f3702bc0e042b9a4e60ae207fc0ff09650df633c800b06f916a6135837a8b2f32140e143b98772488a293c00b027a4f5a1afcdb31c1d0b8e1c583ac81bb12f466e40db92b60c22068c14119a219dca4040738282334433b84e480e31a041b4890880570eac015406f8c46149a036c3011c4900ae28084cc80530b841c2401ba6d23e32005c79b01a201c4036801b005200ac171835d01ba0c04122884500de002c485835f0b2d01be03680d100560b8c038879b06ba0c04052883d00de22e470e816304be16a2005c8a1005601c403680d105c60d74014801b048a037400580db00e64b542ca88a7081e170c35848a192162116014801b005601c403680d105c60d7412280dd2786211428a8906908b034401582e301ba00a43cd807100da0d741808841003609149e188450b2e241a422c06d01a200ac17180710f360d7418080a5107a01bc45c81711c4921063f685110cd245c2194c8b90346232206ec83d0652036c068807100da037410881fb117100ae015807100da0344175835d047e0ca4170807100da0344175835d107a1e6c00580db00de0c0470e88b9042208249e28960805701c403680d105d60d743cd86ab0d5e189431383011206258401586690d1a13949d3483d908220f2015c02b00364e4c34885131141210642293c31081256e33b84e8927738a40b38e1691e7050417f48e98c421ac2214c429200d236e05786270579234631293c491430f64970489989ee3fc244bc0bd13c1165e005807300da00ac00d84130822129c2cb85c307b120be0e681fe903705046ce94808f370344038806d05d64eba31fc54723750ca631f80dd11b6156419488f28e4b10a4802463f91e623449ca88e88c1319d433586710cee1bdc2f145d380c62e6a2c1c6230792153444b44ab8a4233b2240c3c1296d0f4e1e185130d221aac3568d16875f4bd434886670b910bfe2a784ea853b199c334851319d10a0614081a1033a3dca140c00303363bf213aca5b0ab6294a139cc9d2622152419e41fd812648120eac3d707a6188c3bc41d1800a335a0d2c44700920e2c10b94ab075d064e0e481d5211d060e044808f1dcd054e7bc814e828f06046914115872a168a002c055000a48c48de87f105fe0c043448115028e064a074c48107c90016110825124621a242559267000a198c02a91bd019e174c0a9863f0306126c20580e301aa034c19a830d05f601b428c82810bba07f433c80e90c7628c41a081d117aa156c5ef40e980aa1a2425580050ba6054c17d82810cf212ec8de80cf0842198c19a81830936102c31f8519194e13f407489bd17922d7c5ef8a3321fa20740c091fa81d3015434481150956499c1108005033e174c0a982fb0502))) (q (ReplayFast.packedGroup 6 0x3e8e5bc8fa2864719d4191520f84a645e4a4b4fe185820c0c11b8fe0a3e307e48b0502b8c32185c5624c83990640aa8afc59722be4c321a8d1f114660d445af441f99d2107a64cc6111931134e94e84d2a40b008405851fba5723a4a8fac67b17853d065378545187924c67a08930a3e734ac49185aaa3e30d541a68a249ed338747b48e4902ca3f0a125d25700b2092c058846301aa0e9a7a2c1691e89408e8118462a3b71864571515f80ba3c9a4aacb570a762d4243dc87b12a929a68af91db03f629a28b4ce4d02ca3f1a504d16914122aaa8edc9bd22be28ca8e5c3bf2899471e4bd853f13e124a6a3d876e86bf0d7c0ba816b1c650d7e726816d1f8d032e05480ca829324a41af81650291312e6168541189546ee1da8dcca2b7456c4bd519b89ca19a49c3516ba30245aa827cc03169d0f5e86c83d69cc707747314cb19f6608242d54b4f9f32424c82787551d312c1630c8986879f0f3c6584af195e20da41b28b4e95e32bc41b08b0484ff0dd413f51018746475c9a94f27a336165a148d101217a0a44793519b816a034c5735181869e0d4c5af516b95320d34555509998ca42645be43a98b6e0ea42ee509d8cee427254bc881183a45aa2ddc5bb1a362a5a7fcd321081d2a265448ff89613379434d8d728e232c241b4871116a528261a9835514110adea5a82b6a12f425c62a8539149d45fe9e3836106ca2bca8bac88b04de233a8b8d12504be43b28b7c4a70c3e084a8b6c67b13a945a61ab83531465457e0fa81f317cd30ee30b8c3aa2bb15bc2d14ff782d63fda8adc9f103f226f234ac6c30d29274630b89d08f4f1a6c3d3427f831609fa8a9c9ef137109fe2b289db22d1003e13f800e952f10b454b4abf8c32185c55f514f99ae373c184514d856a0af43109424a297187c0074f799ef208dc11e8aeca1fb1aa4353869b00f651fc87e51498b56169408584890965451e60e8639116944ce680823f0cea52427cec4df284539be60e88b4925f3a0c12f8e6e86530ca40524929925224bc7ce4f5f84aa0d726c1d0f707a23d7c3fe814100e6360c27251318b9231a42d985b10a4d43de2a7855107a13a9e7538261049e43da4dfc9bf093a271a895c3cb095d445e129835c996f31a40a18cb6a21719dc2618dcd06111eae1b482ef0f55426e4f1855b13d53f8657f909a875319a41d44f7fa1ca05b47ed400f801e17d21ebc06107ad006e7bf825d00353dfe7bf81651fc143fe9bf83d6a1fb11b46b950d9806a008c0a250cf8746475c6cb4003807e00f4001420381da080a853c06100c60c2a852c4890b4936e633986691b713ef611d82431f79428e63b855b191142866e78cd70615427e184867709cd427633a83a8a1373734182509984de2b3a84bc5430a6a298a846c303060a017c8dc434986a20d22838d35f02f5414e6628ce91629411653c8462a05b02546bac0911ae93e1e04a809105753b3e6ea8e689aef08fc31383091aee19d49be4d77847e35dc1848caf0cea48421e6cf87069a3b3a1ddc67505ea0bcc2e583bb079a00e27d6cfad26c214d463f502b98fe14e45324e87847e35dc7438303076e0f1c57f502394f2103280fc237195d1b6636c8d77047e345468093fb079e2bfa7c3cf871549406611f83c31a2940561709356a0230d6c3ac45d39036174a807c2db154140064a28d7ba362236a3f2cd7b0fc9206e40d8d89077a2fea7ffc285057532c61de8afe827304fc09c8cb08ba74f3c0a085d310352a261a6835315113fe654e834f169d33ee6bb86250b8e19d467d4ff5814e03827f6c0f51b3933ee98d8c60845b33ec2f5822d112134566e18d15084e19d41604d179aee1894a0892a90b9a0f3c68b497792ee49948fa8be0986319dc6184ead81ca3ab267cc02f19f1296e79f8a5a95df2bbc7b7cd891edd3d866c48f6080e7153c0394e75873639d279fc5b11e7d060e04581829dbb130c76e4d1d9a3a17d22b1c1d30ac533e60108cf88e1305cc3844d7b81e635ea00bc1cd002d18c604786308db335dc36c4d159aee34525fdcbfb1ef13f361c98d3492ef28b44bb81fb14c92a2e5458a9f069e2d42545c353069a2a2a577cd8915dd3f0603083d8931b26340de4fbd8602002a7ddcd8901a23e046684c838a6614fc52e4c3185e637346188afe98a7303c6298c8304de2e1a629cc5304de3ee65ba853316ed3ebe952853b27153eb69b08c5698a7314c62d4e7986d239e2138c3c5076a373448582709f53138c27584c31b993e9e3168fd09edf0504068948104863dba694c50f1a513e9601a815c92b30ab44ac4907806e0e844834b7984862de27d1c60907d22bfa00cc0190da60ec251bc351146d3e8633b866b0dee462a637d25518dd3e7e209841507d20f627c8c23b1e3d22f645e855724693e2653c91f29f0f0d3c5ab4f81878a0ed457f4f7986060c2c09e8afe9ee3149c1844aed8a4e2bfc1824a7395da0d4c1a68a7295db2bb41a78a7494030c0c1828cff14011d9617987649b734bec48340b7816e36e27b7c23b12153d862a7814127f601cc27284c512b52ac6558861518313d563138a1c9c8716b47214f4b99d2177a77ec625047e17322e0c5c11df9303e60792a10a6a2b6279fc3bb296d3cf608e81449e43016c02f81c29d0b16b46fd83972589390e1e494b69c171aac7054583985e160c20187790d5e) (q (ReplayFast.packedGroup 6 0x45e41728cff02ba38ec42d945d139222146a0863d1a620dd4440867d229630747cd900902ca3a6a33ec1f1108a45c43c893aa8b8315243d3429589ce13ac33486ad0d21003e19b909f001e0c2433586910d561b0c5fb85c70cc64994041400fa13e0cdc2e08bf7052a1a4435583090eca19d4007880c8b831b0c34882958cd60c2205cc23b066e0c046e780b9052a1704361867c8b83373c2e0867d97ee171e1ba88812186099c74b45c19b22094c8c485c10b8e1abc8a882bd00b2248c08a80b28b8f46246e791f3229241422e0cdcf1a5617048a882bc8b83350431e86211cdd0a5611d8dcf06020cdc14a86c30aca0dd44408c03218a099c74c42959b9e0c0419b86910cd2210c23e40b99b9e0e4c1808337052a02e433487ed08fb0834601856512ee11f214ac2e51b9e364488b40b985ca373c18081431086138c2a6820d0aca02e453b8c031392432c14a847da0c6099c729442780da24fc411423b884e4fc419b85c104761a3c34683d3123e48d417292f123da094c23e835c847717041e985c70c3a16bc11d91728b8f19f42e08f61084e0cdc2e385c3278a2fdc4064a978f1a48f22e3d2510612171c33592c88cfb17047b0842706020f4c77c45c1884e0cdc33e868f13fa44cc213867d066e1a3c34682e50b82145c77c824305f6340459f45c1a7e20f3c26b85c11bc127f626f8f9d1a02145a33ec67d0b5e27f411f949093fb19f430e85af13fa08ee11d800e86530ca46ca896e93fb45cc33ec42727e236cc33e823f0c4a1b646bb87651ffe0174a598e028cfb36cc21383371d523d8c2e1867d101b0dd431c8a968cfb2fdc3618d011a161a4495d85310cfa27f41ba8639183a22046ed880c9ec70cdc2138db31d523be617293f119f2445a754c63927e221042b28c1d18063aa44e58fb102e645da6d9c639084e4fc41808db31a2e3644730c2531cdd36ce213830105ca4fc47af4427946218e46d9842705ca398466b8c1d06ea220489482691d3539866d98c689c0718e41ba8c1d110244a486382631d3536ce1808dcf066e36cc34685cd0b92189433982e51bc3511c1ae4db3866e0c041d74d018c46461a14ac17502d639847eb82951c0524ee4e2896f173606044cd44279a0208fc33a8426910b38949d5893f110a07cc49d4d959ed2029445c826904be058c7164c2182922fd25e3cf731c9e05947e44ba983ea07cc5d44b9b931e271c4d6899b23e225ba34ac6870d292dbe356807f14a707040ed8aac94a3122c31e496d954e485457145bf907a16fa47bd0df08fe439a467d3f3012a23dc467888b10660d8487d4833a2ea25b22d3c4930b4d001699080048c7f08fc59844a38d0e0bc490d84a304762cc209ec2f10d0e04f490d813b0fe22cc22d9c5b30c7e3632140c28120520a046ad8f629013155c52845b38c4a16cc11c85ca8c7f19cc904890a845f155c9038832844b0894117442b894e1524287863f16d63ecc215856e8d931a1c361869287371a1c1cd4213a47e129c364862307823e2410945db83e6294a1d2c689178d0e6e36191a8827b0bc409e921b094608dc59843078d0e1a4c3528b3124360bc418340a78d0e1a4c35686a50d562cc411b823d24360bc42da877729363cf408e85db0eb60744665840f096a034c57380a6860f339c7bc867929360e941cd83e903a23fe41d4413d85e204f4404830719fe1fc63f88b6e827b0bc4598921b027a04dc1a08b6e90133644251c2511b662dba215c61f01aa10ac2518ef8879702ac232413f87722e6c1e5813f09d50f5640483d509cd08be11782b68a5313042944be58122024c2a881c0978f4a2c08c8b6e962b4b9c61048e9978e14ec5f242e3a9560b8a46dc69b162920f634d88e888db02bc30f85511af620f446d8945037e09f4589811b05d636546f0846c98432efc2998bc08e93187c2a8846b184210b47bc406d80da1d2294ac551037a500c709525d866e3f8284ec3e921392dae2538549077e18fc2878d8d10ae16ac5b5928f08c9495602d830894a3156452850b3a4aa3ffa80fcba524ba2e9a58ac5b5162934561358c4c99f7008480f431d83d20c721e9c23f19f50f2611f8d148773130c1dc429d853a0f4a10dc3c904351b8e28186e282af0be40ab42c981260b2268ec34d216526362a5898c94c3140453047c38a721f0a3cec6211a390c7618e879c9d5f16e47574d379ec234da475c67f11d54a4e16d8dd6995f00d409b8caea2a30bac1ca9150814703ac0514a9d8c32185c54e50a5a14a16aa92ac05924a904e6339813929014a262a7801f027e165a939c26b10e1499e1e18c2ea4cb040c15e444d8a8a113292bc41724ad33b68d68ceca4af18ac67646138c26229a92ac285056d494633a85b10b663dc23e3c5030f8d0df634d837ca1f70b6487d4ccb826e0bc411b85271996175c6104d75812a4b643578d748f93034c99f40a7814e1f22793cd4b0b2e016c79345db8bb6433a91bc6230b8d23b61ce88eca4530b84914509986a64d6a06ec35501b916fe11285be9a97352c97947e39b12050445083c5076a407c01c45f78fc61b1c33d865318ca42642fb495980b6256255bc6190c2e2ada91acaef10363d847b782fb0b8145861a691609f8319ec14448ed9f8223b4184522985b62aaa68bc23f1a2d2ede30b8bb6a42348445318537148d48462a285391865) (ReplayFast.packedGroup 6 0x2fcc0a4899b131e45844d6434989ee0bd2194c375110201b44e442af855e0b92129c01b066e003c06e83d504a6145c18486090cee1a1419486f706910f5e2138e7f04ce42e21a4ceb723150ca6184867707aa1a1476482e50dee0d72129c3370d0a1a4436183d681730524578401b81ba0cdc0078253047616b405c884119ae006a11dc2fb0d0a48c41be40b98476145c12982fb19ae0cdc34780dd001e1a1405c8d9701aa037c6a0923102be135c2a4927b27d60ca205cc00f066e1a1411d825305f636e433c85b50a2e21b471d888101721d7c5d581ef1562507205cc4fd10da38ec3af88811c2202e43c88a3d0692266c23e898e84a7037412984dd001d094e129833701ba210400d425381ba003c12984dd9dca1824184425381ba003c19b839d04a5135e6cb8df30b4d0e763428c691d0a33e4127425384760cdc347888109fa145c05c875f06ea38ec4368253073a15240f787a71562109c8ce447d946e27121cece3b147a0e744cd898f138a274451b439d83e6417c1338e4c84a707c42ca8ccd0f2108ee06e8337001e1a1412982fb0d221ab411d919b052a139411080631b721314867423b866e003c34286910d86094c66b80dd17ee08ea17ac2e1201d09fe16c909884a7037419b800f0d0a1a4435686c30612083433b82f50c1213940ae8ee517ee221413f40dd866e003c17e830101ba1a146e78253073a19e40a089072391109e13282691cb9107e83b8fe902d239fa1cec6730ded094e1be825319cd0df633c8907258903766e7830101ba00bc1278253819e0bac1ae40dd86020bf419b800f0d0a094c347837d01ba370c0a1841e86fb0c044fe8c2e81bb03743b28dcf049e0d7206ec51721b21d9427e8dcf025a1a1412782e5258a20340f785b5108a384406e824f069222b206ec9ad1386270406e896e86930d245078a39146a28ec3418a40869307cc5818ba517422e9c3418bae84a7373c1808337001e1a1434886ab0d861de423e400f801e19c48a783751102106a007c025001d006e106888110da006c60183750aca24ec4b290071f32058c849401b91020dd400d423b841a2204436837521223a5c7cb816f0eaa2e6a05ccb03135a2d345d18a2706922e9a036d0951c4205cc0b38e32803708342b2904e801f08ec19b800f00da02e400d813f85f6018c11b813f0d1e1a3428f8d50827f43dc6c1813f0a3e1a2c478401b8602018c8bc93f1066e0b9467f90ff139209140ae801b044e0df205cc00f047601b487b93f1066e02e418491911e7640046c1868f107a451a05cd0f727e20cdc17e81411ace0f4467c868b1186094c05c4373a78a166c1b982b3194d0dce9e2859b194e117ca42406d801e0e741808cd700da2594a06815f156a220406f81dd131a413a036c00f04760e74180837309ae45e419b806d0d1e145c28f842689af153c4504427a2f201b466b93c50a963b2415982af183a18e40e188c90b3622041ba8bf522ae111c8b3406d99ae0a542138bf71392006c8d8806c884f335c9e282af003627221b9c23b001e0e741808cd722f20cdc1728373084e1e341478c031ce1109e8bc8cff0d86152c4408375084e1e9c60e86391d36098487844278a963c9a00dc0a50036059c0b98e2f04be38b200dc01b125d0e761ea839d01a20cdc1eb83d51d9218e460e825511690f5e5fb85170b8d0f566e7866301060c2406981011ea10e761728f5e86fb1a3c34684d7100107be3619188801f003c9f8823b066e07bc1e883d706fa018c94b82fb21fe00d41ce815d0d161a348c4820d110a27221bec3d727e233e4129837506ba0b9443988b50612307433a879d236240d477a88c483df003c9f8823b066e07bc180806305f621041068373046e242c21383d51f4a0df2213c68f0d1a13741ce85be86fb08342b28c03084e27221b9d17905ca33fc4e4815d1b2907be11d800f27e20cdc0f78841041a0c248c888ad13922ea451741ef8476003c9f8833705fa018409d84e109b60dcc0f7868b1eaa20f43fe86391cc10dce00784db27e20b94a39835c801f08ec007837d06e60bec66b83010a2e0cdc346868f10462594a06815d02be2ad4440801f19fe034c0ee91890166355c5a78a3b0ab628e2411ccd722f2145c411918913960dd442d8d9525860abc462859324c6308406f8a779bca10ba42dc5172312335c2cd85951a8220f43ff927f1841208e66b917905ca27240528a3f025e2ffa1b9c00f06fa08ec42d88230cc6020c91680d30202007c1b9818f118b220446248238476003c1be83370d1e095441148c59aae28fa42dc3370d1e373c6c882531047145c71d880d1e76462442289cb06ba0b4c456886d1102208c0f9919d0c2e28d2411cba1176e407a406d1b106b90df619b800f0a220df48bc8cd70aca300c1ba88810cfb43bc1308e9886fb0cdc007851106fa19f43318083245a034c00f818f06ea15941068c031102424c6ab8a2e8cfb0cdc0078511047611f21bec337001e1a3417e8dcf0286136409d81efa88e0df48a340b9a8920d72007c23b066e02e40078cd7052a07bc361820d139222144b2940d156a220482741ef866e003c66b82950d22199c33e823703de2fdc2b28c031d4d07be8c48cd722f2272c0f78885281a057ca2d85a283df22041ba89cb1a8207bc31e91b122e23514710816702e6231471a467d99ae)))) (q (q (ReplayFast.packedGroup 6 0x44d412e8ea480c7018c39248538ab249647e8484580a21f2c2c646758ce619d409548398a2a3afc25391fa9047023450f45638a46158a40acac110e120362ad84aa8ffb1a1434947fb9e8e3802255c4ab18111e8619a800e8f3b0da46a34765902e1c743ac44ab980e12ac5d29493155e0b6460684b985e21a242d6833505ca36ac3498cc30d56171473a931c8957524c6068ba5155e0b6c3428b17095618ac00783530c321a4c3618c050d020d9467e8f5d0aee12e2255cba50f3a2c5c3b28aaf09564e7460544ab895630323cecc0d0f3a12ae60384ab24751e766058c0d174a0cd4170862d22360b943b2d493180d1d7e00786928e0348cc17546d585c20b6c55346b58cd21fb4106854f107109065d8836116cd08e612082390071000e00189e08d07156473945d19d12098486d433383de44ba18fc31f04d2098486b431f9cfe097c73542f981e203b4847429180d6023c23c92ae84a30944199829104ca097c2e8831f03a21b545c082f8863f42c418f86828ba3094412f82650f0a041417cc64d21820744875425184a20ccc14882f92682067c2e8831f0daa096c35a42f984a20be48928171244e3e121cec25b217109463318b811bda1c042008251033e448c78c911d223e03d4239839d042e07d471b878684a31c042008ded1702198c12890c11e0242e485f90bd2682111c7bb88a30de64aac10b470190a6373c041922d1f0a034c00f816302b63fa2128c29117020ccc128912326823e540b19003063e1bde12d90ea84a310046f6866304a24d0478c911d034a447a128c25122f517263558b6486670a44128833685f344940b58fe88523198c0f88f2305f22e046f6913f2276111c14890391f1e228c37992ab0666020c91680d3003e056a199c401042e44f2148cb81227e014c8de81030b910946148825105f30ccc8a08171244e3e3a128c2910e02041489f86630dee040c9de8f23217637b489d8b8b088e1bcc3bf82511b9e100489e838b1f7d09461488701020a040c0f880d31b8240e4129815b00660be49df812504a23c1484447018522198c79186f72176020c8de805700a644ec7c7817122822e04200913f227a0e2ca2946f78522067c02a91bd020a44fc2e4c64d221d0cce7fb914085230ccc148805503a2335c8de80d50b921a141fd8f668b9301548de81d10d0a17242d68a311e65172666b93950d0a198c0f885c90d2225dc180807e8b9301548de8cd703a21a1420085e30bc216d49834291866a0a421b9c26522450a46199825305221a0c1b99395245a008412785c886e70dcc1488ded066630bc4bb83d506121004304429186e60ccc6f68c2f17021a143318d651b9e4d0420086f70bc616d42dc828505211bde6b28c2f0cc62b04148c2b512da3614148910522060694786437386661a1433181f10d221aac361877912ee01fc9a088ef0dee1c04861837302d60c7c7e9470184ca44940b58fe9066a0f7a37bc3330d0a1a4433186ab03e21b0c3bc897700fe4d0419a870106e51b5687681711ef90cce19a825306661b549a086f68e03096c13290d68def095437b90b904b6435a37bc25f04ca42c236ac3090d0646442e4c25b0da90cce2e4833303e21a3437b833504a6015418091bd23c222f47cc8163200d0f5666b83d48def198c65393931b9d1b567be81631fb9172619a8663066617249a08255157a45c40b58fdd04be3fa22e4c1f10ba225940dd433383e219b4361833300aa335c8de8515020a168c90b8301281a1742199c66d0cc607c436a868d1bda14546e78083245a034c010801f04a2056c00783330cea21dc2e48d5714791b5633686c303e21a4434382530ba21e1447780d5020a457235ad0c302e23dda341cf7702c63f4a1b9c373218519b651789ef03ea2f8a2e8c5d102c605ac7cb45d19e9a05c480245c79e3637122dfd07704be41a22dbc6ab05ca4e8419d82ba8b4f153c9c682ff098a457a145d355051511a6048809708d116567458e8f0a4638fa26ec4ff0ab214ec25e8fd12736204440a93430e024cec6bf44d78cf61ad223ec3c31edd10a6311922080f70dd403d44278a1e13521e5c35f0f42404a159d485056616321cec447235e085a1bec05b0ffe09121b9c16b02e205d47e98f77157a39721afc47108761daa1a4c71f20250ca6942926d09ee11fc46f890084a705740af801f01a646f211dc1ef2271089e16d82e112fd07be2e88ff309da3faa0a4ce25127e05246ff81711c51052649f8e151c2d04fe17082db153d03761af8d9281a314043884063a36e10a200dc98313b9003e19b800f0d0a006c336837500f6148491c85e3092252646e5401b866e003c34280dd0036018c91a85ad04760e72031c0dd066e006c36a800f0292034436a868505f607bc031813f048a0d04113837c83df5204339823a81a333440688dc305e618241cb803900ba4a220a4c337001e1a141298cd7003603740a485170d221ab47e6832882930cdc007868504a60bec69680dd00361b542a5823b0ce605240ae93e502bd052634286c30d220dcc9e286730a9605241a481ef0a420f2c3fd434991024f1415786730a960dd466b81990d0a05240f787fb1e4202ac2c5834904d2109c78c912315ee44721a4ce7f1c663a441a48e98884f09a47c281651fd105262da85b719ae18a411e82b30646070c0be81f1086a) (q (ReplayFast.packedGroup 6 0x419c0e281b51ef605940b98fdb1dd6439200cc0fd20ce07140da8f7b00320694734401982ae03f483381c5035a40c404581b51ef6044400e90e301f23754028922b08120ffc86e90e521be132c035838b0032435425a848b0c8a43a20abc0fd20ce07140da8f7b003a438c2cd90e502e6055a0e2c01d21c603f483380f90cc639a40e2820b0b3643947bf817306623dea0e2c6631cd2019400e90e31d6a437407e90671b0207140ed81e103be077481890e721b63f6c04581651ef62d2c69590d50872114407782c321c20e3423d8cb51a11055e3318e68803b03e40ab80fd20ce0f2c104801d0cc603f483381dd1fb600746c08e691efe05942ce8f7b1a56462494743cb81fa419c1068157803a03f483380f9036a3dec3a08e6902ca3f6c0ee8211003a03f483381b51ef61d04734817321ca06e407c8d810b3a1ac40ab90dd00ba1e3c23082b11d95055e00e80fd20ce06b481881b51ef61d04734817321ca162c873859d0ae2055c87085230795055e6c080fd20ce00740dc86b10e8239a407881b51ef606b481881110332055c86f847300d617fc866879524c2436a3a0c6630039055e00e8663003a126c07e90671b0239a43a081571ef634ac0da928f0c4e0cc47bf875108aa1ac42ce820c8ea34a3c69587510679055e73480fd20ce05947ed91e9006a055c73b873e82af03f48338e6902ca3f6c0ee815f0e8243748f487f7003a024407c83eb02ae282c9d747f7a48240c429089970956438424990e70a4615641e54741803a03f483380f9072e1d047bd817321ca0fe43c9d2bf0e7d1d060da820901be077465d8f7e803b03f483391b100391cfe32190e8884b4a64833401d81f2007486e830f275d007600e80fd2362419a00ec01d0e7d011e22386f30f261d040238647050e0a3485790e9219a088c755828321c217a421241a5825a05947ed805583ba486c0af401d9e0e146400e805500a63dec1bf90b7088e012407e9067054206943fb90df0efe10041d984cb21c91fde22380eb01fa419c37987a3101612840cc81a10ae21fdc81847e5a3d23f6a150c47708ea43a464290e681fb03e407e8e6905423f6c0b187851ef5146607c91bc8033067c69f90af219a013c10c80188543490407e8e6901f20a847bd81710a3243922ddc0f90a332a1c6f690dd20623dec0cd938921ce0dfc204840121c623dc07a857711fe0e963318f0686ff03e404142a181fa39a407c873a81fb07c403a816f02ea387c7bd90e5023203f4873892f054205740ad9241074a037c81887e114f20fcc86e90e107fa148c75890e2854324bc03a81f102ea439407e90e702de3dec70f88f7127616ec1bf908d09be437402181e921b640c404581cd01da0194181944b25864e3c1508f07050e0b340ce93b486ff07a447b90e7039a04640768065060605041bf815d0a321a1c195437f8332436c818808b03e215c42a581bf26b243541bf87e48b7701d40f885ba927701d40f892411c3d24be03a81f102de3dec70f82f10725241e0e6857708ea3d943668db491ff111c9ba880a91df052c50648e982263f6a462c4071b9d1a8650c9030821711c487040f9872a03e2083d46921c103f683386a11cd103e608590e321ce03e42bb810681f3439c07c8f0701fa041e833810721aa04049d6466da5323f6a07ec0fd1cd2040c46240fd8216438c23a80e301aa03f43d184a10872110422390e10e4e437207ec07503e2034c368866c81f303f407c486790ce3b1a46fc439235903e607c93ae918b231486a401780ca1e8c3cf86d1002e00044f048c58216230e32690e2916b10e42208885a35a438239fc73f1cd121de0d18a6d194121ce32390d490db47bc818485b91c6011c143828d215e3aac86647af8dca49b4a30473f84d24352350ce1f02de2d747bd466d9d8e16ee70f816f0b751966818861ba4823f6a085c10b21aa04149d645bb96d23dea1b5c47301e212843d192ab0da223fa13cc66d06d609e42dd8955273a21ca2ddc2790cda0a1c1b585bb05ba314c7e245bb84f20bbc336836b11d21cfc32c436b84f219b43508b150c363eb41ad868105b23f142d48f5884f33ebc336828705ca09e434d886d0f5e19b4143929b0a6216ec96c836b066a2fec7d642798cda2c5416c828718a609e419a924b21f1196613783478c5a1a7435083471a8e1c5c32c885a90e72dec29d8b9290db1ebc3118fac90b7205c3a9473f86d20d944aa47259d72177a336d29b0f5e303c11c8fac8c372e1c7dc437b8d0a146a10fc6850d2104ae6a081fd043e04aa14cc66d22a508e614c89451b1e046c0498a5b053225146c7811b01263cfc11c4299847e35ea149d24515cd0a262a78141114108b65ce8bed12d60d8414c8235045a29bc1498ae9192e2bbc9288c630cf60a242a0923718790a4e64b822d07a629ba116c22d10b62ba2116c2930eda460c3b78731033208b47a08c3d17da0d841a682d90c36027464b8ce105361944135826f0d7a0dec64d4293a02a2fb2116cc97045a1cfc574422d853208d45f6834d1b7a1dbc64b9317045a318ca3d82931a060604646429985321c94537885b992e1cfe5f68361069a1d643b7823f1a2e318ca3d861122e6326a392c29907a6325a14ccae917da0b646de876f0e620a6464d8361069a1cfc1358c9710e218ac63d8f588a53140c294425da1ea) (ReplayFast.packedGroup 6 0x28e0858f07000e03e43c28e6900320a1c0ab90e301460fe4471844721b9028e05190e10a42001a051c15721c60a1c07c804b0f0a39a40858f07007a15c4051415781f2012c0038d81090e0ff43ae8592821703e402580491b024adc68686270216164c871410b809603e40248d0d0a924adc003849b0216143c26f8e5a8217012c07c80491a1a152495b87851cd2360408590dd009e11d487385892369042e0858059000e0e5c1fc81d507e1042e02580f9009234342a492b70c4e1e1473480191b024b0c15382ad0ffe4354866859321ce1674a4590e3120e419a003c0f900961e1473485710032437c003810b21c611cc02790dd09be055c21c836a855b16042c487fe82af013c86e80f10092012c2b8801901f232e4a0d8f0707323b1c87086ed088240ca085c007021643740248eb51e0e137c030804b0b0e439c2cd906700323e745f8844f206243840ce852312e5042e025859b20ce161c87381cd01f21e1473480ed11ee001c86f806b0ae2006402189e10dca1bac36883290d9a3f6c1018b7f1062436c1b392ae800f437c07c804b0f0a39a400c800721c6166c201858720ce437447b892e800f012c287804921b203e43c28e690ae211cc078804f21ba018400387a30942193421c90d507b23a1c173404f8092012c2b88019101e4f041b8876a8093012c2b88019033201247838059036a06c48339031038e042c86e804f21c603d40ff87390da24f0428c8e68809f042c86e80491e0e06d483381b12062071c02581990ae200640278e69008603b405ac95103fd013e0248f0700b203e451180491e0e016402580f921be2d5408590dd0716223c872806b00923c1c0da9067036240c40e3808b00b2066402580f91b0202d40ab87cb055a34fc2c690af219a439c02782191d861e1c306873b11d1055e2b880191b02435407981ff0e724aac76190e7056642da085c0491e0e06d483381b12062071c0cc804b01f2042c22d86f502ae0b569158e6882af15c400c80ed03fe1ce436686d102ae3fec85741578f2e116c6c08a45054e0acc86a90cd11ee3d92085c0491e0e06d483381b12062071c0458199009615c400c90e301ea07fc39c873d0da21b5c08590df00d611cc3f981571cd23fec08382d7215e256486a4157a1c6042c86f847300923c1c0da9067009615c400c819901ea03e4462886721c9042e07c810b16b239a2085c0491e0e06d483381b12062071c02585710032066487180f503fe1cf436b87390da201d47fd90af05aa041e21c845302161282024c04b033215c402490dd02ae39a41f1906707a2438c07280191d8e041c37590e70d9a20ba1e8c66d20620f8c83381571cd2012486e804b1b02221487284df0806164c22c83d10b86235a442c09301ca06642b8801901f23b1c37386eb0fea1b340ff94370396439c86d848903ca25848668ead21a91bd61fb8d328cdb0f8c04c804b0a9649221f1c157009243740cc804b035640c43368019039e0f8c2c7859b21ce439490e871324fa51ac291856921c10f8e73490e3051f00f400c893b0872110487091850e7d055e0ab83e321c6012c02490dd051e03e446290e5033215c400c86f521be11cc433c0150e763f6a00ac1c91bba13c400a87348deb018457d43e3809248ac86e428f81d6061e91590e28093012407280e702ae39a2024c199009615c407c804921ca0f8c7ed828f111e061c87190df08e623fa147c1990ae200647348af721c6166c833828f1bb90f8e02490e5009606642b8801901f204649c490e70e7639a457b90e30b36419c0e68866851f1ce43688ec6809303e40248fdb07c60a3c212d031009615c400c8ec70dd61b346d0842487c701247ed81191be10a3e39d8e6880930f8c27884ef21be439c24980490332012c2b880190dea10e414746f58926012c02481990ae20064442828f81421bd43668ddd051e419a1f1c049033224fc3c586f507c6028486f8439110b1114442493f8332012c2b8801923b21b347598ddd206206ac833493b9d8e039457a492f81da32923d2ce6900323b1c9d788d725863c1a00ad26d250a0f9c00a814e820f03d400c803d1d8e1b9c3fa80a11a3210e408342d592b24eba00bc1cd01ea00643d187a5002e1b443668ec71ff6080c78382d5215e4b0c86a4743866239a2003ce6900324aac36889e1000e1d0a407c0f90872111c6868f068fef4ebc9ac88d68f1f0bac86a47518aea34841674741a3723f6a2ffc4ef101e439a171cf090092111c171450989da13c48738b5d1fb511862bc857320ce439c0f084930acd0f2e3c28e68866303e43c2420ba78210ec1c6820a838b0714871420b9fc61b9a0e2c019137d012e00c8565009506be9c490e6834b52bc28440fd92863b1a025c9db21cd007681885231389006607e9067003239a413491b121a9006600e90e31702007487180fd20ce00642c790e721ca48ac86e837f07fe437c76187870d964d742108f7b009642ba0abd35d20cd006607e906700324d747bd4019a1ca0074871922b21ba03f483380f9025a059c2658fdb03ba470417f81570aa206bc818801919a6438200cc0191e0e111461185230aca439a0abc12d01fa419c87281671fb6470400c92410381006600e90e301fa419c0e281b5035a06e47bd8157003202ac0d28e69239e43940b38ab91fb5069600e90e301fa))) (q (ReplayFast.packedGroup 6 0xacc3be9066810b03e4042435f800e3dec00c80f903ae3f2c38981fd0fea228c8334331800e3dec81881a11cd2039400c80f921ba2bdc38490e321ca1214173c59b09690b5e0038f7b021e068c02280190ff23282159c48501f20acc734840909650ace0038f7b01da0acc37586cd05ae06640d1942f1e0d0b5e24280f9096a00642b8858703fe073487342b381da001c7bd803f055b00644f042a7800e3dec21c845111463c1a150c0f919a50a3e0038f7b051e39a4076870904d90a3e0038fdb1ef6044400c922b21ba1fac383928528fa357c86f427381e6252a0eac4850ae203e40ea81fd20cd09b62b490dc83ab001c7bd801901f2073407381a303fe1ce466992a303c63f6c27b8fca835f001c7bd8045011211fc03585710032074c0d0818721ca166c83380e71b42243c3f98737050e49f41c8826d0f06346c8664187800e3dec08880190ad243740abcec3263e1faa07ec4f70c35010e07c804316b2010c87183970f26438c73480f1000e3dec01f801907f2278437286eb250a1b3407e814f804a03e432187bf21d103f68728571000e3dec02390e70b463b140ee8fda808f001c7bd801903d607840f38fdb20ce40c40cd8ddc8087010c871864d27424352021c04321ba15c487180f901fa162c8738475008e39a4085c4010105011e00c80f92782012c37690e10dae025c53c876b0872011c93a40fd808643742b890e3003203e483380fd1cd2012c8708097091a038207ec0070802148407e8fdb248216ea07ed0dd21c6438421d8471011e03d42b880071ef6006407c80670392226c783809104e606646ee87f30e6e49a40708f43092a18bc87440618802265a025d3c106e20d7a024ce6927821b9c9278df6808f190c31b90e88087437487280071ef6132c00c91e313b1001e025800700c2437c0218fdb008e4a642d181eb1525011e03090df008e001c024804b1b0203f4085854709c619a433b86050f49042e0218fdb008e437400390e50092409c73480a30216419a07ec06121be121c07e91df00c2437c02380070092012c1d0884321b103f607c80490096129c6868f070dd61b340218fdb0ae2006494c90671b42013e63590308087018486f800721ca01240258571003203e40218035023640c4198804f21c61e9437286eb250a1b34759921d0bfe439c253858f1a1a419c6d08f06809f0cc4734804300c2437c02390dd1b02013c23b85d521d1010e021903101fa1d0c833804721ba001c8728049009615c400c80f901461bac3668da11e0e024402c92b71a1a05141dc8c311fc103f602390dd0092012c07c8d8102ae439c2c8858f21c6203c9ae8e69029e03f47834157808640c400390e5003203e490e91d90dd60f2c085c04721ba0124025801901f236049e08ec721c63c1c2cf80fda56e46246864043976a03f4873800721ca13bc03090df008e4374025801901f2419c2d1810b1cd2010c3a8410b80a6288a07ec0490a5d028e02182ce80c3011c00390e50092012c2b8801900c213242a384e3023e028c7ed84f128c61eec94283291d6621b487340a3809601842a38047000e138c08f84c921ba0e2c87280192532419c6ac81ae80c301240308f0700b21d0405180f90096001c872804707ba13c425584a70f0a1032030c0a3000e4394025806121c6129c07e8fdb09e212aa051c0f900923434783806121c60f7400390e5009615c400c80fd1fb613c405188f70b1e419c085852f2061042e8698da081fb001c872804721ba012400c90271cd23b1c372926d1d86439ca1a84248147001c872804721ba012c2b8801909e227ec3c586cf0a15018600390e5008e4374024804b0ae203e4239880f01d6013c2508e690f461cec955943d1fb5011e00390e50092006402390df0146438c75a8f0700c243840858e690a1203f2085c0a3030d018600380a321c648ac7348399089e2c4404b80491d6a3c1c02390df00c2439400c8ec70dca1bac94286cd0d9e042c26483d922e6256c08c811b1fb640c42788eb28217001c8728049009615c400c94630a0e3f6c27681192532439c8f781d48147011c86f8049003203e405187a30da2042c87081571e0e3b1c1e5415788a63432051c04721be028c0ab800708e6126c0258571066239a407884a10872104ca0d41d5a0623684833415780924362085c00721ca4aac284943a8147132486f800721ca11cc02585710032142428387bb24da0f92023c047014639a2023c047203a438a023c10b1e0e011c45a814f80323b1c37686d70dd61b3437387f501ca01240258571094211d423b847121ce43a487091ef012e216c81890d51b420a84833410b8092006475a90e3014639a4078810b0f461b447fd90af25864eba051c06101f22bea023c397000e439400c80f9021a046408d8fdb2062073c0238f07014617fc0a787190dae042c0428e688217012475a90e301f23434025857101e2041a051c3fb0fed011e08c8fdb023640c40168397000e439400c80f9008e0fec1fb8e6921c63b1c14786e5033a4a14833921d21ce078424980e0808f04647ed811b2062073c086800721ca012c2b880190bfe053c95191d90e721bac6d0906723263b1c7344007800e028c07c8019130226b416c8156800f028c07c87851cd2042c783803d01ca001c00c83fd07f2278487190dd0da2011c0abc2e721a9) (q (ReplayFast.packedGroup 6 0x3a600190dd0092001c7bd801901d23f6c087827b21ce03ac07790df11ee02ca077c2a7009103ae02480e91fb609ec87380071ef6043c00190dd003203e487180eb21be12340fe40eb88e602ce48084f70e324e0c4fd40038092001c7bd801906e23c1c1c590df0166438c1cc80eb03460684833903109e639a400186e501d23f6c194827b21cd03a609091e881670124242840306d501260938f0702a6012486e845323590126059819902a60e7c24680ef01d240c402490e703a6001c7bd8111024e3c1c87280190fd61c1c9428ec51fb610bc22890e31a9e03da059c1271e0e03bc028804921ce03a481890e5000e3dec00c80f90166114422990e321ba15cc265850d000e3dec08880190f7a1eec92792850fd63b140cd812a82a7049c78380ef00a2012487390e5000e3dec07c90df09da054c059843908a2114c87190dd1e1252aca1941538092439c87290df000e3dec07490310222049c78380190332055c1b890dc81df012487380e92062049c78390e5082e06bc0c790e301de437c0a98199030d054e27680071ef6006475a90dd09960692095cfdb01ef0cfc833404981ee049c7838049015e001c7bd90e508a64374265804d087203a48188111003204ac0038f7b01f2066c8d090668093001c7bd90e5024e3c1c07b845321ba132c026845121c610e407490310222006407c804901620664095c7eb0e1e1b4c1d94049800e3dec872801900a2012207bc48f285603dc86e80e9024e3c1c07c80b3033204ac83381b902a504ae0038f7b21ca03a48188111038e353c09590e282a7001c07c8999037903de09383711e0d03a607490e703ce03dc0cc926281ef054c87190e5024e3c1c07490e7091e1d2c86e80071ef6132c02692411fb623040d690670af23fb2074c15321c6049c78390e5082e001c7bd80190ae603dc0c881ad20ce073407a81ff0e721cd49518ec51fb6078c074809701f203820c8c0f7024e3c1c20b815321c6063c87285730aa6001c7bd8c9d08a6115486e8d2f0996292c2d086c3149d03de0938f07082e054c871818f21ca15cc23a80071ef6066464e843908a6437402684cb01ee12843d1877f076503de0a990e3024e3c1c0cc800701ee482c86a418f9cd203c40d74153824e3c1c0a990e708a2121487280071ef60064a17874b235a10bc0d690dd21be0e24192906682a711440f39279006a2b9a093d0e5000e3dec04c8045024e419c07381a307a20e648738153206215a486e84cb031e3f6c6ce85711ed9063ea1a8ca71ed9054e093906707a2439c0038f7b03460e64872812b851e07ac1504127a1ca001c7bd81531cd20394093903103421c241368398824f054c20b83d921ce469c20b815307b2439c872812721be123c8718399033250d48e283dd1fb5049e20b815307b2439c0f080f91cd2025c003835f20620e441cc81990322063c093812a8723163c7b6435f800e3dec0d0839082a7054c1af837f87fe0dfa1afc15307c64374246809921ca001c7bd90e30732111c0cc81a12062076c8e68fdb0a420d7c87391ad23ca45bc2b5435f89de0d7a1f1c0f916b1054e86f90e5000e3dec00c81530ad2437426591a721ce13b40d2c1a51d85054e86f90e5000e3dec00c90e3073206640d09031239a3f6c1ee870502a6439a1eec0071ef600640a990e70b2247bc2c2803524f21e9c3a2415389e2043c23981d702a50f4620b83d9000e3dec02290e5003203e407381cd034615d44a3839903fe10e42b4873921ba4aac76190df07fe0f421ecce6901ca06ba1e8c48d096503be22894ad07fe39a407790d512b2235a153c3fd0a41083e249839f19be17a48d68439000e3dec2b7804703ce07840f687370e6a1cf4818906721b61fd436b819b054e285c87190cd0cbe128423b90e8835f439487080071ef639a401f8019035e438c2b9847513c21b94376926d0dae128421c80e9041e437476183cba35a437a074d26d21c2123424890df21d213b4074420fa1ca06bc87185731cd211d400c80071ef600fc4f086ed0dae128421c872683bb39a487290e3000e3dec00c803f13c21b949428ec51fb607540a7841283ab001c7bd81dd03c61a8483341af9cd203e424281af096a001c7bd803f003203e421c84511e0e24ec0cc81a30342419c1079030835f43940038f7b003206bc253844f1a5e437426589c0835f39a407c83cb12364ebc46b83f712b2437c78381d5035e40c21e5c57121ca001c7bd803f0032437426589e10dd61b3c2864399800e3dec1e580071ef6011400c83991cd24dcc763439987a203e45ac90e307a20f6487283dd000e3dec022801921be0f8c21c839902661c3c36d946921ce13b42b985068733438c1ee83d107320f8c21c84c9241a190c32690e921aa1244218819f22e50f8e87190df08e60f6487280eb000e3dec022801901421bcc37c92ab0e161b5c09984a109fe0f921eec3d921c603ac0038f7b008a0064870844101421bcc385813307a200640038f7b008a438c87290e1088224ec73480eb01421be436b847101f2128427f8efb16b2437a1ecc3d91cd2438c07580071ef6011404c801926e6000a1eccded07a3438c86e880b0de61c2c00c80071ef6011409880071ef60f2e08781110cb10e460038f7b008a006446f893a87170fe4290437181f2114c65c809707323de46a6436b889e) (ReplayFast.packedGroup 6 0x439c00990e9092e010c86d81cb002e439400190e1011e001c7bd80f926ee1c843fa8735010a3c1c04880a30336041e81881e701c1028e0e5800321c2023c3908735255e1dfc00c87f304e6200c2b890d521c6391420280a321b902160e580071ef600640d180e9195a09cc04240138086436c0e5801721ca000c870808f000e3dec168801321ba041c783804501ce03a416a813180ca04c2083c04321b60b440e5801721ca000c870808f000e3dec0838e6900ca00fc0768131a51a0b3a083c01321ba010c86d82d1002e439487380f91b0204ac86f806b020e438c244879708b610143ae858d0961041e0e5800321c2023c00c80f901ea15e490987f30dae06640838cb882570fec6ea40138086436c16881cb002e439400190e1011e001c7bd80190756132c0408e690026019c004806b1fb6437c08b8f07009e10e421d8c9d21c60bfc1ff88fa809f000c870838d000e3dec0268019075a1e0403c81330332066c0274117888a1342009c00321c2023c00b90e50086436c0e582d1010239a40038f7b09960eac873801301ea039c07990e31e0e435402887cb01461dec936891d21be0ffc28e845d0b9a13ac5fe40a3800643841c68007062e3dea009c00321c2023c0e582d1010239a41c680071ef6132c0268019255e4ddc65e870b0efe4b0439a83ad087211147838051193a504c0cc828704e61fac86a80131a7e09dc866408180ca03b494680a28087005c87290e7000643840038f7b01f207b402184891422433404090dd009a132c1c681171cd2019407680a30dce1b4436583ad088a3c1c048897121d2208c0e381c90cb1045e0038f7b002e439404090dd0996439c00190e1003203e408b90e9111225c47838093088a1344093c1112061045e0038f7b0102437402690e703da03e40218489142243340f8800321c20b2c08b89610126024481881bb13163c1c40c84450bc9045e32290d48103010c04082d481d7407486f408181da001c7bd803f21ce07b407c804309122844866801721ca0b3c37387f501023c1c0d1809f1d5a02161438b6d21a90206373924f0dca1d1c0038f7b007e07b407c84891422433400190e1003202443cb8eb512e20a1c0cc90e904ee004c0984043a1c603e487380e91e0e02444b8873e802f439c00b90df0006438423c838f0032001c7bd80431cd200fc0768ca280870204021808481d3001c7bd81a30731025e07380ed1d9e3c1a040c00321c2005c86f8479071e43741f0800321c2005c86f847925561e8c2b285710b0e438c07a843b0941010e021800321c2005c86f838f08f2001c7bd80190806101c8718e6901ea00fc65140438006438400b90df08f2006486e8043081224bc7344043802e437487190df008640c40f38049804a03e43218ddf21d1010e012800321c2438c21d80f5000e3dec026838f08f201ac04780f90222066c1cc8f070c9a190c02190d521d242bc4b88e4121b61dec6f487950c1617a4866821505460a0a021c0f90c9a0bb486a40178006438400c80f923ba43741c6801721c603d421d804308023dac734404381f2001c00b91dd0926477c1d080491dee010a024c04901f2005c0e240498926477c07c8007002e3b740218516802f124c2c383fd096d000e00b8f0701d2419c0038f7b03460e6400190dd009a012400c82b308722e0449d8e68802f03a4833811721ce0734075845121c6045c04b819901d6114487180e920ce045c873857708ea020486f80f50872012429084a10802005c73441178102437c074906701d6114487180f51bc6083a04bc0e920ce03d400c90e7022e15dc0ff408181d2419c075845121c6001c7bd800321ba00640a99031011604440e3819b0102063c0958127012e03e407081ed21b60b4416682c321d2435430082a3240a0a0a0c7c00701d2054c07584550379061e300924a810311cc03580f5009a02020a9c12b01d6115c22a80491b021ac42c48f6c825703ac22890e30006437423980e920ce03d421c80071ef600648738117039a15dc0ff84a103361e8c81892ab01fa3c22093c0eb08a2438c23980e920ce03d421c80071ef6006424790e7022e07342bb81ff094206640cd879f20620ca46358fda81d703a4833800321ba006407590e301ea049c237848d091e437c8738117039a15dc0ff8199193a329473441278796049c024812b1cd2504c0a985890b0220f49954153825639a464e819900a203ac871847300d6049c074906701ea001c7bd8f6d206204442b38d7303da436c3ca90cd0c0234fc43990e88257049c0749067000e3dec09585711eda1d54818412b803203ac871800321ba4f0437586cd024e03a483380f5008e15ba093c0e920ce03ac87180f5003203e487381cd0aee045c0ff81992859045e00190dd0092006439c86d1278239a408b8cf521bd045e39a80190006437439c86d1278239a495590e701d2419c02480071e1203f419480f78b763f6a075c0e920ce0acc02440e9809203e40748f0701d6121422882e681d7000c86e8097003203e487180eb1cd2019407893c10dca03dc86f848d073e03844cc81fd03be439c81890db08ea1e2416882cd022e43a207bc019000643740758e6927821b94936821681df001c7bd810d021e1f92075c3a501d3001c02480031ef603a481881a107322e0473490dd009a006449d84390661))))) (q (q (q (ReplayFast.packedGroup 6 0x641fe83f921c64374078843b071a3daa00bc00920ce012c87180170096438c02680271cd2002483380191b02007476383631e0d0076255800321c211ec023801d21ba0e34372871f0085011e02590e3002603e4023404b8006438400e90dd004e39a400c93c100961b942b8871f0aca404c2ab90e6809b007486e80271cd2004c00190e10032121c24990e321ce4f0402584ab0dca15541a4401d80260e5c8ef849321ce4afc00490670006438400c80ef009a490400e404d8026124c87380271cd2407487180f121d211bc00190e1011e00647ed81d7009a435416286b91b0e436c18692d0809b03e4175402780260f8c02890e5004e438c009800321c2001c7bd801921ba01341c6843b09960eb43c086cf0a1a15c42304051802603e4085404f8f0201e409a402786fe004e00490670026001c02a4013a1be002483380f91fb6004c01384f709e2439c87283110332198c7838b810731009e86f800321c20e3c23c8fdb07ce001c7bd80190f1647640a88eb3294e0c34818933121b5004e7ed90df000643840038f7b003239a401f8027002650ea013ce691fb6437c27b84f121ce43940038f7b007e000c87090df0032009c87180f10f5e2782013c009094a419a00bd1a721cd004e3c5938323b21bb444b8fca801303e43c788c30012073400190e1000e3dec00c801721ba01340138013009e10241fe8e6921be03b44f086d10521013e0098027002e437400481cd000643840038f7b0032019c049804f1e0e039c22288a300a21bcc37787f50aaa4a8c03b80811942019486f8fdb1cd2121c0f18060809f021402790de810b0214009404f804e001c7bd801721ba013400481cd0006438400c804e8127004c013800321c2005c86e80071ef60134004847b039a00640498f07010a437c027c09705224aac36889e12876013c734408581f236040424093871a11144519371084502164028023090e40bc22f875d1a250206013800321c2002423d81cd011e01ac04b937680cf000c870801721ba0e3400480071ef640c42918ec10e52062468484451e0e28647674051888a226a021c55b0845004e013800321c2005c86e800908f6073404780071ef6439426580811cd2010c8188051002631ac17f80191381014600190e1011e005c86e800908f6073401380811cd2001c7bd84cb071a00641ff8d5921bd011e243817e808704440cd85231b6e1c8c7604027801203e401380431cd2011c0278f7521bd013e004800709da03f427b80f721c9011e1ff840921be13b48724043817e005c86e800321c2002423d80190086013c0238ca521bd011e0038f7b01f20ff424390e51d8a00947ed804701c1013e00b804f000e437400480f900a2437c243880507e60e840428ef706f6019a042c4b11dba145a033c5991dee1a4c28d4051803202fc00190e108f63292023c00321c2078c40981d4804f02fc0138e69008e12aa027d0dd0012001c7bd801921ca15d426589c70fb62702023c0071ef6005c86e804d00064384004847b0032278437286eb24da1b3c4fd90df07fa43942ba8cf6804f000c870801721ba0e3400480071ef6006401383ff0812437c19290e4804f011c7ed80071ef6009c08681111be240c2013c0471fb6013c86a851d215e032405f801721ba00240e6800321c2001c7bd801901f2009c86682cd0596086486d90e90c6227a472286cd012602442b88b5b03fd009e0238fdb009e435400b90dd0012000c87080071ef6006404a802721d20b4486d81e90e9e437c028815721ca41ac7838445114632cc48e4051800e3dec0cc81a329623c1a013c00321c2002423d80071ef6009c72281e30ae240c40cd8562809f03e416182bf058a436c86690e9012a27a2023c01721ba001c7bd80091942010c73482d71e0e37540038f7b021e000c870847b00320ffc05990de8087476437580bf000e3dec00b90dd009a0ab200bc0172062024c02181e305aa000c87080071ef6006407c803f01da2784372926d01c2121ca3090de808700240038f7b00323f6c9158e69007e03b44f086e5065203aa00bc009000643840038f7b0a46286416a4015807e0b3c97483f48013000c87090e7001211e423890df21c600545cb90dc802b439c00b800321c2002487280071ef60054734803f059e1b9c365846f01f2132c1c683ad088a10647838a190122041a00ad0e7002e000c870800908f2437c23890e321ca001c7bd83ff2456437426588bf100a470c6f58c008027001c7bd90e50996000c87080191fb6043c6ea81171e0d002600990e90086436c0e5801721ca439c00190e1011e001c7bd80f9001239a401f80ed059e04c437386eb05860b343fa86cd21aa348c042804703ce3c1c2bc90310546438c0cd87090f2e4372004c01321d2010c86d80510012028c16190d51626001c7bd90e7002643a407c804321b6014400480a3059a348c0f39031033604440f58fdb0396005c872801921c603a42bc8d4f1e0e005486e812b21bd002600b90e521ce000c87080071ef6019c004806b1fb6437c07990e301d23c1c09590dd099610ec02740f380d6437c87280071ef62e5c1ff880521ba37ac26588fa80a3439c24b801721ca07c40038f7b0032360407a80e701e6438c78390d50122014401387cb03ce1edc91588450b9a375486e8d4309aa04ce26589d48147) (q (ReplayFast.packedGroup 6 0x4b5c07f88e11a0622ea07fd1f90116023c2954015833202ec00680c50116023c04685710d86152c10b8ec90432147c9e2821b0ffe0aac0ad903d036206b47c1906f043a03fc88685ab02e200540ff8e7b0e7210143858db72211087628a87a10615056e7648219278a0aac361851f0a962344045808d265635cc9938435043a037c2d08035035a056c28a8fb7011602346ea8e3d106205b44829040843b152c36185a51b8e1454a56421b8d863b2410c851f0a96234410d89250d864cac99389050b41086e044808f04363b2410c93c505523c0c15282651e39086e7648219278a0aa4152808b0112086c76f8ed92346095c76d421b9d9207aa10cc08f011202342f3821919c607ac67742198bce4fb499782850bce4904047808d1a3e367c3b4919f1b49085e361808f0112023410b85e72666338c6cf932f23a6467c6e342178d864f1410d8217278a183c10e8511043108769e2860f1a6e086207fc54b0d8606b496990a501fd086e9ca844a8433022404688d310de23f447c835305b220a426b4217923e187c0478089011a220c473895d01e61d34678421590ca1a049ea420f915e4bf4446420b81e607b69bc936483d7493414941e7887a179a0f1c931178d07862fa8f5b0bdd0776534915a83af32647c9823915d5075670d825b1c31074e6a2940d0b4907364068c1083973fc40b28e8283931b6c38741c5866a4e4c00741b9930607d447741b385b64cf20d7c23f0605069628987a08343128c093419d833a096c1329064833b417412f905a832348fc116418f8a061f520c4c6af036505fe6c48288810302044d5803d053a2692040c9ab133e05fc4d489a51342062401e89a7247e4e544ce8097093a13fc0404189933e14d44d1417f934a28c41d5899f135600f44d39145272a26844ce809704f2127422484ff24ae214a0a8c54704e23ea209ac62b026900f64e7803d130205444c78153012905464cd89ad05c205444e6834d20223f143b689cb04d6460c94094a4807b26b4170828705ca00f44cd89ad131e0d6c0abc37501071e84887403d935a0b8414382e5066a36a44cd83530c3236f41b080670ede443c3989277010639f47048235053e271429c8537007905460a889810c5a055c4c780171359055e4e7815113020b6c4e584b90129054e11f8e0882a3272c0a7d493012904d61b492ee803b0cd400e413182822102088cd9913fe1084088412b853a03ba093c3350279048e0fd87fa822f1b0c43d41158c460eea00bc681002d00f601e893a82234e5441c410d8b8e1de2085c3c30b6500b60168cae820f153c3f140f386a603ca02ec12300b903f62dc882081f7073ca3540f9805e33ea07bce43043503d633f86e281e7186466740f197f219849bd40ef8f42206a060d3171a2902565d58c1b01de2d8c06080951479030607780c10d862d8c07986111a7a170460c40c181de2d8c1b0881d066a0b8404a820d210e030483a40ef96c603bc60984ab05c21a0a077cc1b01de1a1460b40ef8d861d7a04ac0ef28ba184469e8c1918360cd49b580950e9103be60d80f126d609e407740f3869a305c3448c1b0fda27242558a6117f903c619a86c881df38ec03340eb8ca23d62074c1811152340a070c6850c3a1ddc02440c9876e371205fc34d0d461c5c68e8cd91a061574330821d109638c2059c3bf094e143c21585c9256e4a3c08a40a7a59e0d4c8d2876e8147524c60d409d87460ea204bcb57171e2e540538a910c320b641e6809d012e2be40518b60814f2d84312823f07a64aa4899917313fe42ca051c29d003219ec953409d96c209e414e8b94812f2e545c78b61066a0b8474384b91721025619a868705e24fc412490a711e1024e9d0815e810b0dd466d40818c5a214a03cc51300f211f44fa40798a2627d4287851313e2278c4f585550786471c4bd84fd079215944c4861906ae0b6c04087c50d8e01e44dd8dbb1a22066c9c793a51ac502064f189f113d615543eb895713a648fc4fc40798aaa1f1436389bb1b764ac49c793a519e606746b1407785ee3732033c2e1109d019616c8e7280c319ec363405d86320572023c047095501562d885ca80a32a641b08aaa809b0e4c9a68e12809709bc1a38230809316b42e28cbb1d39011e5d88e7316cd010e04e8ce4804f1a1c996401d8d0e007428b8696803b18fc09e921b003a18fc0538307041a15944bb8c6f211500766ba8d7c803300645648c570c4a08fc3bc8c5880332f0462b82d900322ca45bb835b06a61a047ac8fc50c5609ac137887118b500665bb8c5d05ba0a1c13c833505ca36a46d3401786a60b641b28f588027184430c8ae48013185413782ef0f39001e8bf85050315000e001801921cd000e02190dd0026005c1fb90e30006438400384411e0e017421c800920ce03ec81880271cd203c400e852303b90066004906700864374009801707ee438c0f0814e800f00640138e69002e001c7bd803f0026010c86e83f721c603c44f086ed0dae000c8708471003a43940049067094215cc87381e10091010e00e90e5000e3dec0138e69007e000c87080190996082c87180430dce3b1c7838467275d010e0038f7b003a43942658019004e39a400190e1071a00fc13390af0012419c07c86cb249e0eb421c84451e0e49ec0cc81ad024e1faa00ec017004e39a4009800321c2) (ReplayFast.packedGroup 6 0x23e1e1901908fa215c046cc6d0aca0774106922905ca420a045c3c31b1a11f480c808b0602077410692291ac1022e933822c8113256c65b4079810226f44f182e100f1021e33d88c680f3426c739404f80f2135200ad1b309ae17e43708c2480231844363400d8d1204742eb80388003004400088d90176239c14e88d280030044416800d000221ac1ab808b0112150c09781a90e5e1eb46d888dc80230044000800d06aa022c044881f03e6005443287cf0ede1cb40d3853910f9005600680010022207c0f983550176022c0448335002a21fc1cd869510ea13f443c8543025e12f42679203034d00560008011103e0034660870d0fbe1f1c43c4011801a0d540458089011a0b6400881ed05361a740d386f10eea4d92008c011001a07cc41282d9011202341b28619014d00460068355000202ec00a808b0112023434382dd01e60b941b6877307020d6419a82f1208631ac19640018022022c0478001127a013c39591f91a0e24b2027c0110002003449e853911ca0d540458089034e07cc41d4001809e250400080bb0d860034045808f0112021c46e8355107a151c49084bf0f8607cc41f408791ce022c04784c10a720224046835501d21f0c0f9808080030034045808f011a02fc3f386ff018600044a085391a0e23741aa86110bf5000600680bb0d8602fc3f386ff01861bec3f4870d0dd200540f3808711c20004680890c810f003405f87e70dfe030c36f80870116023c29c8cbf1a0e14b432a80c5021612aa062c8d906aa184435b40c38116023c4a48d07126d02fe047808d009e33c44ae400d817e1bfc00640bf802a02fc42c400d8ec6003205fc08b011e341c42a4011802a004442888590186212405d801502a62172008c01106aa239c027d4930895004629f808b011e022400888e10a561f3438681a703ea20b2008c0bb0116023c66081f90e561bc48fc87750a5600440a98940802302fc1c1400d802a022c046884d1a062142000c61100220034000808b011e02241aa8545089a135c0d481a703e6013c1d840bb802a218447a808b0112253429c83550176005443085390116023c39591f90a5a130449c40bb834e07cc4234015802a233400a80bb0ec61bfc4a680150116023c6838938817723d4045808d1a05005600a80ba81870d94045808f0a562cdca0c40bf86ca227a05dc0bb066a02ec05f808b011e0224792818d209502ee05f80bb011e02241ba80c3018a21a444683651e560b749239120818b02ec061808b011a340c38b8817018a2294700889c818b022c0468d030e2e205c3b0836d018a21fc95a8878818b022404680f28187022c43588af11ca224c1a793290e2e205c81088dc817f02ec04580c30aa6031405f886b115e224c1a79329268a402a05fc0c50186154c05d808b0112023406380bf041d031e045808d042a21a2062c0c501863db434385e7010e022c044931d026e0cd41788e091dc237944ad8ef0818b030c7b680c4818702ec061808d01fe056c06380891e2606b48398183115e07ec4134183811a056c07f80c701123c4c0d88183263a0dd44498369220d060e05d815b018e022404680ff1e2606b4839818706c2060a0c3c87f10d607ec40f415b8176022c046815b10fe21ac4348d03262e1dbc856881e82b7056c04b85571175056e05d80c302b6155c4708183811602341a7834b262e1dbc6de415b81fe031c0c3815b030606360d8931c82b7061c0ad8182830f0d949cf418391260d84446415b8112023419a8f0a81ff031c0f580bb0c06061c2f880fe818f02ec0628187018d03fe917844a818f02ec0458089018e3bb482c83db20aa491c3239048818f031405d85f1018e2db41ed808b01123b6c12f8ede818f02ec0458089018e3ba482b92470c8a411a063c0bb018615dc07f80c70aae238207fc55710f9031e044808d04150316045808d1d7a02ec1ed903f1d7a022c04692470c9a40ea061c08b01120234472809710fe02fe681876106da03ca05dc0c70176030c0c18089011e023478880bf1e5649dc0f240bf811e030c04480bb017e031479c40bf8176022404780c303064c5479580c724823b542b28f37017e13dc2778f311e6a32ec31e8fcf18dd03162b280c4818f02ec06185650112023c0c192411daa3cdc98a8f2b018e125410b8f30818f023c04480c68187030c06f849106ee056c07f81eb19d63ff434d860303fe19e2061c5650176030c75e8089011a4c5478682191b7e4e840c64219811a022475e92411d9a3c4c8d68f0f042f13dc05f418d95ce00d408d91b1128a10ba0adc0bb1d7a4c5405d856502b5030e0ff865f01860ddc07f8ceb1ffa07ac34d903681ff159405d808b01123bb410b8eee8187197c05d8087248a1a6c2de80c30aa23bfc07f8527038103fe77f85bd0176021c0ed818d1c7200e402f846c8187159405d91ad085e29dc01a82192482496c10d80ff0186239210dc0891e5e3ca476884f7125a155c49342198aca02ec04580891dda3bbc35c8ee3062a3b8210bc6b91dc507fe342844a82b702240468f151e261ae478640c79e72031635c8f3681870d8404b40bf91ba0d8445b40bb815e0a1c05d80c3018a031c045808f011a03fc4728911127a025c30b85371a0602fc3b18655199103fe045808f0112023407f87990a7a2354459890d22fa340a07fc08b011a))) (q (ReplayFast.packedGroup 6 0x45ec27a930700b6084494a80b082af030c1df8157082a103c26c91e5122a06bc75d809100b2175466a863882af014c98391bc8187187c8e586630186031e1df85130829030e1df854d0c3e118c21691cb0cc611ac06192251c26016446d80bf817e103a061c3bf0c3e472c33180c309b21052061c54d084e1b143d340bf877e15341fe904481773d5c059401d8cee02ea007c6870d25002601e8009003a0a740078bcb031a02fc5eb80c309ba26ca061c009001e18ac3168bdb17ba48fc676923a817f003c004939517b500765ec800f80120074063800f167600f49ca80c3017e313c633926f18de13fc9bd89e6817f0024063803d272a00740078b3b017e031463792fd15b5003e00480c7020e02fc095815706ca1a0413c9493032e003c56c419786ca09e497e8fc11885055e00e8009018e041c59c949314fa186459382790cf64cdc4c94107a72a0762063c01d167a321c05f80c707a62b72063c009190e02fc97e939d19161a6c30e93c51179007605f8009263a04dc19a804705e2382434387f1000a0b8405f89e700124c74096804726d6007419a868727261a5c6378c7f04f213f4633857d03f624ca062c1410a26041c262938c801f15c44c28ad1032e031c2818908801332240ab8c33017e002411f8aef18aa4e4430b867b171a019c5ef400980122b845c6800f191e09bc316834f02ae349c61982db018a4e442fb85f923661fbc61240c595c22e340078c8f04de055c69380bf15de026c11a8b0104fe2f7a004c00f191e18b45708b8d069e19ec3298c550012026c5a0400f817e031433d8c550ba6026c044800e818b2e345ef8ae105ba0d3c0ab8d27007a08b42d7861d0192078413580c482af32240ab83c10079055e64481570b5a08b20abd4b7191103fe31580fe82a348fc01e413d866a04f4077c2f1066a4db42898a00817f054401e80bf01de29740ab8bd905c2321c9ca936d0186320c27e89e718de15f20abcb3b01862f6474f8c6682a3322405fc0bf047e05444ff803c82a302fc312823f255244cc8b990b2817f03bc01e80bf129e2b8453180890c320b6c84b8c550cf618d43d6822d247e2de46198dd7046a30bc1d583b709a62bfc99c40bf807a03bc14e80bf228a48fc1098adf04f2054433d8c5082a30154363881119023e9c64540bf807a0a7407780bf153a28ac0c68bcb14c226ca05fc0bf007a0a740a880ef02ae2aec5218c230c3224a40d94157817e00f414e80ef0c2e055c524867b254e284c25c8a5e82af185c14e8157010e1c740d9c29d02ae19ec48192a7070e07e44c983350d9227920abc01d18822c9c74f8019272a31420a8cd5518461514524414f808e129c31384690d120bc428781511d5e48941df824d0cde029c145833c816702cc21340ef81de2974077835517b103be077949314be0d545ed40ef81de0d5c1aa8aa281df281c1a98a2a813702240234083869a026a01ec14f01060734361815703ca428412486b10a8e12ac01e81b3008e2eb451f8b1901de2ffa0d9c0470106055c0e693c511020dd41ea841a829f020c0ec81cc81df07cc6d887710f9d020e0238082812b1e348e24083812a22041ba814f039a06cc1728082812b025460a84ab0ab2073458c8bad256a395c4088a3f268603bc3d092fd04f22ffc55984ff15fa13320f3c2dd282d07963d081cc82af055c312809482af0b940d98047039a22040ab41cd976207341a68b66839b2ec40238b1b05c207347ae41af877e11920a9c06300a90456404827480ab079463a8625126a08fc11681150792406402a83cf0f423f8208acc470cf6277c5e88c7503ca08b40a98b3506ca08fc08a8c2b07a645cc52b861318f1045663a81e5126a08fc08a822d035e27fc3d041e598ea08b456a8bd113be18640f28c7109560a7462382792695079630c8bd106a6079438e84ab053a04446238087185507965e88dbd170906365e18bc9031a0cd45e2818d000a2e8a0c6c18d1745076636187a10ff906c62d688150bbd069e2d78871158248ba0c6cbc9031a4e545e2418d977a2c1c00c89af1d1a2d4202ac3bd00a9061e91f8046814f0bc405380ba824b188c9fe40018002076208ec0010e41001659885ad023a51445188cc70b8a1aac3fe86af0d4e009491f8125049a001493a85d9030e0fa402d928300720b241634005946216b40029142830f48a4157911121f2444c88d8f17088a17cc61f41258b5a04742e286a7166200943448e511bf60fa44ad411d823a0edc01283c715361a242d680fd16623c6c12485c3030e3c7a08ec68916623c6c12483b7004a0f1c54d8cc30b5a0fe48e1895b024a04743b38078830f0474182418385e21f4a051c1370fe1011e02383350305011e0518095047e06cc0e680468307028c04a823f036612e425140a38146382460f40a383063824051418385e20c246e78e0916620b941ae831b04820f5a0adc6890c761772085d231045503fea51822c81e719ec59540e98ffa1aac3bc40c795464d3c56c40c58b5e45cc5188481046a0f0c9c8918c8187321c9ca8c7e817f0b6c1708aa281770b0448540a7846e093413e8232811f2c3c104408b84c23f6200ec08b16ea0074620408b8d86145490b401d977e006400e8ac705b21a0a044d01908fa02242f5888b10c622ac4a7891910661072044c3c3011e04ec04584c30111) (q (ReplayFast.packedGroup 6 0x3fe11685b50d120d4c1438c4b0cfe079c31580ff0a4a17c47da40f781ee02ca0fac67f0d76157c00087b081672c041ba81d924520b9405941ed8252131a0f5c0c3045a48a430c8aab2056184405f808d0d3a183c34f923f008e2a0c1b292bd0eb218ac3b78cab0f8a105c004925f15ad07861038a1a8187030c04641d78cfe010a0e6cf87044a00e2066d243119d031e13580fe80df01bc30b85511776246403781e103ba30ec8158f93047e4edc2e793b9019a09f45918a15008d01be00485510a96153c0ee81e1039a031c0c68bbb00de2f9a0e6c1e103ba152c004854f0aa22dc404b8b7d00df19ec0e6806e818f0d840f081dd0012153c2a88531018e075c32887650d7d075e29892c703ae31ea063c0c71851075e29886b723064b1c32d81d683c307742a580090a9e1544298855717ce30dc04b801906c219ec30b941c83bb45ac0ecc3d30119075e29886af232e4654360862b293e02fa08ac00502290736282807881fb1874046409181223fd2013c1d7039a009c3428025007a100c1fb821f0d560764339890b0bba178c2b480fd1582122c50141d9807a009c0e6840307ee087c356802503b2122c0ee41d9807a100c0e68027043e1ab40eb83f70d0a1fb400587c9076a00940ec837919b616d4012932103bb3abc91c41d9804e073401e840326d9075e0e680270d0a1fb41e2912a83ab29545108a650d0628b20e6c08d078600f20cbc3c523764c8a013c027045903c6281855906ca03c2013c1b3032e00f41e18027168d06ce289803c832f00f40cb840507860c3400587c906f22fa41868b1304aa0d9418f4197832e0f0c0d98c9717d24e4c332800b0a8e04c4685860f00aa30e453589f306ca0b841aa88a70cae01da0d9c197078606be64b93930d0e2d1a0cbc22d0f423812039cf6100e503be0778046831f090c7c8402d81ce063a00fc01f0059022614e8088831f058c43b41818a6a08ba0bfc6711f4100562a080148097079c1b086510cba012a0abc12f00f1054e530807882a348440929096829f22b40a7816f02c638ac12d8e2c829f07541338f44828f102c01e413d9cce39941468e068273509c02a412b8fa200f2038c55700e10496005803c817f00f405f80890119045672392f881f3240c03c40f7845a011c06dd23f0119031e33d8066817f02fc00440c3a92608b205fcb9f18ca14d433d8bef017e29c40eb8066817f319429a8bef06c2051c63e40bb85c229d2059c337221d02c634d8cc511b502b69a08663057902ae35486a70d363ffc9f681be811b2fac5cc82e118ee428c7394037806e03e203bca8f062501ce0a088f300e64e342d38d831f0234ea037c4bf0a76110a030c06f008d0136206803c80872f3c026804315420d3c5a94043979e00c65ea807717aa010c5e9862d0c2206340188bb309ae1b8402a9493020e0bd49858bcc808700c403087ef176602345149173047e4a0c0558aa105ca0bd402140ab846a08fc9498aa0811b2f5430b861d0d364f140958bcd031a127404391730e2a08d411f8aa105ea392c2d4864e80c32f545d986170c3a1a6c0468a29278a04ac0c6827900c102365ea861728f6063403bc29d0079016e9ca8054809b524c02a403182a20152005c00b0a26016c75f8031077e01344438141053a00246f380770aae0dd4106808d0316126438881f50a0642a2046c20d011901de1ba820d012e21ec03b808d92ee424a03bc00913b6045406e818104a2409202dc00b110e0504289854d0aca0e5436184a71961013e1ba896302a5002e027800b00b5013e02786ab0c4e187c5b5404f8a9a0efc2358d8d0cee143c1dc800b00624974059400b806234a423e854d077e050427484c5097613ac27e804f006201340cc80090aca31b45f285970156002c7dd822300ee2d2463b853302963a34399939b0f72063c7a98fe5119611dc24f93ca80ef025c5a287ab18e5016e2b2803118da0cdc0ee820d211500c6056807700b604f401884a7015a016c0464077877e15342f580f71f7a01da056c47d00b600c425383bf0a9a05049b58fbb09d21b1467f866f143a117c2cb40a7a0c6406c291906080ef0efca41405b8062129c25483bf0a9a189c235817f1142050c80c91bd00b601be80c851326da049a02dc20d0d8a3d544bb8432806300c431391cb0cc60efc2a6805b017e408a02dc0310c4e472c05686630a9a0efc235833d029e2284037851300b501be271840d014e479202dc56502760bc426c905318da120a018c0310186153403b812500de337c06a80bb00b611f405840bb8c4617ac1df854d0852224409c824a80ef036c06183bf02ae00c405d83bf0a9a118c0d786a70d56031c03b854d036609340cb41b381220df488541978ce61a242ef4077877e024403b8e12818f031c64b4031818e026c06d80c3077e1534018815708c500c66e881970986008c01a803701b60efc35384570062103c0d9866b06060c8479d41b38d4e0bc48804031804600d4018909d20a5065e06d80c3077e11940abd1e5081d036e06380c3077e153406d83bf0cc611942a683a723ca04940ad8c9681b703548de87dd00a6036a063c0c3077e221c6e484c3018e014c33191bd24d6119205dc0c3077e153405d8dc90a261a1c337867726aa118c355821f0c7102ee06180bb077e15340ab84e90cd219bc33b9355035e) (ReplayFast.packedGroup 6 0x443318099001a02c4059887b1c16168c8d593c511820a0424c40b384a2423a058c0110cc6062c801908f1f2a25946ad81bb12ea4e544bc409b8132003404d8e951c46393c0b8818a8137026427e80b1001a026c4b280a2816305d40b98f728147062c8478f9505f2413401f81c7033602d204dc00d200605240c54099801a0dd2047d1bf02021084047409180c2400c006815907da3a540b98f9480c3059c0b6816b1f2a3a549ae908e809706cc0084025831a0094006806100323a7c00c855904f206341aa899100960b842be406180220034030800303ca4e5459640618022000c0f2939513ae00940c6835503e6434402fc55b0011011e00886250d86000c0f2823f0a2a343a012c18d06aa3114006800f80222c940c682e125224af4624862b034e0152006c011066a000a002c2511c65000e0078377004a000c023806100be0014006809905c22f82012c01100064e8400781df008e018402f809b263a0c9c0e88005001a026483a8fe71cfa05a44f6400f8022000c98e805f013607441788687004a003a030c0110342000a02fcb310005003600880030342004404d81d100060bc43438025263a0034007c32d1d122da413493a1221d00360088003008e003c355809b0442001498e91ff205a017c35681d10492018417886870132028c0a28ce90eb600e4665800d07d20ea4207848b0f920244a0040a38022000c023800f0d56026c1108005263a47fc816805f03a20bc404c8035023604dc08f820d0162486497f92770012337c175859504d241d44d891188137004400182f10d0e0cbc19581e9030501860088003008e513c030829d01de049a001c375004a042c001824704b6097c2e890bb033e443a011c55b0045009600883590132009434382f1008e0cac196809b01464db41268513001e490435586a50d5a4c74704908d00be4a645b48137068a2bb467481bf01be175c1f4815b1de235aa051c011004a0bc41ac8687065a0044093809b8022011c1788687000a0a7400786ab1b5e4c74051908c804b259c04c887b004a023474382e512be026c90790b705b610843ee91e1020a445204dc0110d0a1ff4355810c804b00444b38249007a3a1c14e82e5004a4ebc90786850ffa03a47d185ad16f21aac11083051e7a03245764099807a34e4008408d83ca428203cc1ab041901be0ce87dd1171016600a8393269a1392025c5030a02006200ac0110d5a15342a3854f00121a4433486850aca083400a8059009629445b6897700aa156c84186452155016600886ad0d2219a42a780150a8e1a1402c803d08263a4c06a849505d20a64106908480b3004435686910cd21a642a780150a8e083434282e503ca3b5c8de8d5d05324212011c55713b9005e28185552151005601184e10db200442a38017004615343568059002a087c0378079011a057c06f87c91d250236030801080f30044030825280df0044356821f0a8e08342708149245646f48f58d5d12ee421200ac547041a13849f880150291016635689f3043e0042026c1730315008e27186af2446139c6f7802312460134589805386020af2028c20d053222b2026c0110d5a1a62025c011053a12ba011c01109c61ab434c80230602139a011c4e30d5e139c01e80ad0829005e00880231c1e1ab401e821f078a139c029805f00b235bc58993eb05be013200ac0110a9a50a4030815c802300440468d1700220234044809b24520b9419b82411c190046008804b02a207ac00a818d05c22df4028806726ae18ac32b86dd0ede03044384015809605440f5867b002a28cc0338a24802b012c0f58015018628240a98042802b07ac6d1806e8023004400a8bbb045a036c01e4011817e18b406180170cf602fc0258151141200444088015007a023403c8a59148e3f4491f8213192901e60258151002e19ec05f80c3141200443f7881103d60234914864f007a1dbc00a8191122e30b47e887591d420d9c0fb81f4802f005405f818d185218b40618acf002e023459781870459005605f80150c5a01460c6804b149e0d540a881eb16fa4f7417080eb00cd005605f804b02a219ec00a805106a22894008806f8ede0b8407c405196be005605f81eb009619ec0a883510022021c408870d00de28cc03c801504d609bc1a1805102ae06a404c8d6d01190056316867b011a08b4a498aab2452005203cc1d70ea501be025815103d6019a025c1dd03b201bc02580f703d62b3c5628051245219ec9d8406f80960764555404b8096063407b8bbb03d646045af84d70dd201bc05f862d04de463c004406f81ee0a1c059806f045a023434d85b505e21a2433c80470c3a00143bc8dc501920c040f6930c8097031c07e835301ee02fc316804b00f22df42a08b7080f302cc05f835301ee18b40258287018e18a435586a705ba01bc0f58b7d16e2011c178867b010e0b9408a80791ad21c7499b849b26ca08b404b81f10d12330c2c18dc70602479c6a540c786a60b7414380f7016601bc0f580c7017e18b402382f1019a012c172807916fa2dc4043808d0e3a045498d822d26ca31843448dc5031e0c04086930d02423872063c35301ee02cc03781eb0d3617b40638b7d16e2021c02382f10e3a4d940f8822d0d1216d433c84ad173245cc064895a818f0d4c0f58dbd0ede4c5c07f86c70ca2195c0f380c71899)))) (q (q (ReplayFast.packedGroup 6 0x16c217839f0c123792024c671009201ea042c82b28fe147a029c4650172062a024cb0927d100e6009803900221e3401e800d0b5a016c02480db0d5e18ec96c85df016248c41fc91308073000c02d80df0419004e001801300b6024403e86ab041a46c401c81b500a500e602d809100fa46c4006820d002600dc12780bb0b6a178c0428039015f0fa401e4085847a032a01cc00d0026016c048807d041a02ec2da8037292602bc1a2878d0d5a35e48df8085007200f4094879b1f3d02ee006805b012201f40098037049e46c4106834500621e34355863b02fe177c58f8309064606b415c40af80b6024403e820d0f1a004c3569347021202bc0fe81c100060c046bd40138026016c048807d041a050402d809100fa004c10686ad024a030a018c07d041a1ab407c40138062063402d8091007a01f410683450056004c8fb800d154e016c048807d01ee0b6c4db850512ce4492018c05b012200f403e820d068a00ac8fb800d01ee09e40f8803105c22b2c1a98b2b06ca18646d687908063016c048803d00fa08341a2802b0026003413c81f1006247dc1a980f7017614144c340bb86a60b844af91248063016c048807d068a00ac01880c70cf6487c3c883650175031e58285050c9100c633d80c68057000c35686a50d56016c3bc85ad090203244ad830101de352a009c05b012201f4006827903e2006433d802b079a03f4018805b012201f467e87c10c56476c0d8801280634c0c95e8641254d00ae02d809100fa09e400c89b5154a0f3402d809100fa186433d86ab0c6a1eb45f08dc5005600c207eca7f018f186494340c38186139498681ad018d02a6054914c8037010c00d89830bb500fe9f582e50676062401f40fb802a398a07cc3ed1a6903de9198b8881df04a490040eb80b637ea074c02514990256200809481cf124c072c01505be1f8426184e28023041c00840c5818a0042070c1a50021037e0e2801081b7038400840d182220042066c131002101260248010818f1ad400840c3852a0042060cea3002102fe4008010817b4e4c00840b5a78a0042059d395002102c691d8010814748e4008409f8c0e004204ad1d10021024e28a801081231a44008407d8d86004203ac68d002101c6345801080c31a1c008405b8d0a004202bc513002101363478010808b144400840418602000a01fc51f03861ac405482b0805b016c0084007805a000c0068099007e0c0402680070082062c0224041801a062c74a40078ae209e40068007008207ec030805726861f5c2bd80658ab21c42030c8eb00850106008804d087e001c0018301025a02642b882790afe1f5c3ec93430e3605dc0bd805722c6374c47590c1211e1a3c020820d176a06640db81b5209a1ac479681cf0226183c0728d05052e027c37986ef254601f40aa818500e203ea02bc12d001a45fc6bf8710809b001c09680990ae209e403a804d00ae41c42bf40578132001c026812d03f606340c08008809b000c180800d0316015a003c00700c100fe008802d013200fc02684fd000e3e5403290c10122024c1d7813322a9024e187810306e5024604880b280cb15c421087dd23c24b72026c03f01320034032805703a20132032c03f011a00348bf818b0126100438884dd0c5601946fc85e112c50196006808d01261c441298401031615c4032912d1fde3e2c27b8163226e025483f409380220034331857103163eac097849916de087c4b14065801a0b6c4af913312cd00fe04c800d007e02c40c580651d02099412f8e5f246239b2032c00d04d23e2c0b2816f1fde351483f4007801a001a01fc03f001a024a01fc099007e015c0068065031500fe0069231013200fc032d1b103c500fe006818b00c900b6006802d007e028c1ba805780ae1bdc8604057801a0dd486080571bf20dca051c00d2462028a058ce9504d2448a051c03f001a01341ba8065a1d6098474a404d8fba067c91990eb04be448a01fc011007a00fc026800306020bec006887b022e45fc0c585151bea3eac0978499278a152c7058fb3011e0abc12e404d802200348bc939510f500fe008800d007e21ec9ca8254807f0044006803f0a2a21ea01fd0c904b643d2016c00d009a00b401f818b00c3000c180806101323a54860934106e501860018301001a0dd402240579d2a011613390c0807f003401f837500c100fe0068044805b013401e800d06ea00b401f8091008b03448bf403f86ea062c7ca810f007e455402b850b0f761b3c94286eb1f963acc05e904d265e3cb402289e1184e3a5202bc01109e213bc8ac916509261f849ca91c4807f132c6fb81c90a1900b61ba80570326062c040908f1f2a043c01f8e950cc63cb4073802d008a068c277890f00ca494a01fc37500ae062c7ca810f211e02040c980a305f200fc0be89e10dca1bac94286cd029a3b141018dfd268a4f8204dce6d04be3a0202bc16702d63dca026c03d013602c404c800d009a05648df90031e9e015c8bf84cb2019013601e809b016202640068d45001a400c7a7804d1c6902c60088099001a000c180935d07da400c7ea8e3510f60964058409b813213f4006800301360c0405a80bf02320f7c55493a10b4621ec74a90c104c6448a05fc00d1f92400c71a8175031502d60088abd2682400c7ea8fef10f6095c058d39504aa3f7a04dc4fd0136) (q (ReplayFast.packedGroup 6 0x2e01e8007002a010c0c6800d001629d400b8d7f0f521d5c73c8a848017001c00a8043031a003430c8021004e29cc0054021800e1864021867f031a140425e814b002e002c6bf83570f521ecc8c187b50e0613e427d817702f215642af856100d603b41008735023a0dbc31986bc802f001c0c682790a8203440088bb8802b001c0068015002e186416e802100524e6495e802d00aa18ac13c805b03624a9c33d8c488053001c592802904f215040688b1c8053001c592867b0c324cdc0168b328043001c00b82dd0c32005400680210052009c005917e804f001c13c80d1000e09e40088571004e150459040298cfe0e043b6918300be1afa013c00700320044596402185ba017c7ae401785c20054172800d004229ec34080168043003417280150cfe005a00dc00722e627fc95d8acd010e2b0a00bc00706ea257c1c08f851b5a3d643b780410c5a1904363917313fe2b342a08ac2802b003400a801700220d341a98a94802f0d3404b4015869a0d4c53980f11519002e25e850119b9001e006801b0ae2001c025803d005223cc1064007803615c42b2803d00ae006c1ba8015000e019400d4007801200f402b801b06ea008402c800b23aa001c06e400b807a015c01080590036002c3888503002e405c0fd81b9003a01ca010c03d00360dd40c58057002b00bc8ea400780ae005400384050041007644a88b0803700f400e887b0066006c0228007012219a40138d8c8067007443d80450a8e001c01e802900430084271401d807a001c04f8055003a00f402b802f802a001c0488669004e138a010c6690121007600e8021008a00042a380070b42039c01e80cd005232c4080840e804300741ba804b01f600043c6856501ca018a00ec01b0aca001c01e809f00960164092809706ea018c00480e501b201cc4958a668037001c2a380450b55001e01e86ad0072007400384eb0822051c0a18806800f00e403e803d0016007401786a5009a0f141da801b000e012409d84db004219e2017cd4923c249c2010c5b919d2475c06784b524e1001e0068021003600f401c81410052016400e808900fa001a00dc03d078a008401c8029001a016400e800b01121ab403e84e50aca19dc18482451b7200bc039800785ca1b54003801b0271008601e86ad0d5600e48168021078a00cc01b8d78806700f41da83c5018a002c352804d0d56010409d84db0399008600e803d0d5a1aac01c84eb08220104056401d806600f401c801d01ca00349f580d504aa022403e878d018a0082019c03d0d5a00e400e80e5090e3b9c00693eb01aa036412a807d00ea1e348de82f3082a01dc272804106b9007601e8089001a01f400083eb003a033c06b8d891ae2327c010c97700dd007601e83eb07d200040058089001a1ab4352807d009a00e400e82e51d5e01d4010803305e619e40048565085e01dc47984eb016e010403c8ac1032a25dc053826520f241f477986fd20d901e6172800112ee067203bc07d00121594006803900b20b9401e808907f6136c18481490682008c7384075807a022435680391f523e040cb401d807a0fa4005800d0d5a01343558039018a3abc03a801d1ca901d60108237056e2b0413e872480e307ec5a140698c4216f402d94a5049e3ed46554061831645fc282887a805300a4030820d2776002c0394061805200542728669017900a61da800100520b7c1f78b0b01821e32014d35d0051000e06f800280bb01740014053a322000a027c07500050136038800280930bf40014039809a000a014c03d00160ed40448dd9001600a403091a7253200040274029817a4d1a012c6111925004e0128a04800f0ccc11d81ef1131000600680030002004c2cd8339152e0ff43c6804d268e014c2a887a7049e18ec2dc80a2800300e400984fd03e200441068049000214c42a785510012003401483cd151212740034029957e01dc36380690ede21ec0148be080ef19ec32b91f501e645b436a896900ee3112034cabf0aae366a000c00d0001014e02d8f668077198c9ae8a528003012400880390002093c9188021237e03dc8fb896707ad00060018013002203dc10692d9009247dc0cc878d0072013402991c51a8a01ec03c81db265e07f455690fd01c61ac4000863b00b605fc9928f4a8003492c01d863b0c5210e4464831f0142257c0c586ef010a026c654813d00d200047384085814a0594134808a80f73514008878d00a6083496c863b00b605fc2ef8ce70cea33a492a81c080a700f4001801300b616d42f1804d0022083434d86b10bbe17f43d3804901c247dc1fc83e90802014c16384c7017e0d72029cd4501ee47dc03c932f00a50126001801301c2000c0098011041a1e3401c804d00b6003407b8085009201ec05488ed0176030c31d809d0171030e001801300220134106805b0f1a003407b8085009202a405d91b1163e46fc01c88ed00f616d441e86210bde19e40db8ac1269a014a05dc953279102e600180130022083402d878d001a03dc0268085009202a458f91b10c7602e40db8301026e4b647b882b504523d2a05cc003002600443c691b1041a016c00680f7009a021402480a9163e46fc01c88ed00f600dc12782851b1634d4029c053063d02c6011867c8153000c106805b0cee0bec17e93bb015e2bfc8d880a8815f0034057860880f7) (ReplayFast.packedGroup 5 0x341ba849920ee05bc1288e7e8033002c009812f025a0b9489991b10032007c184866b0006075200fc00d00161c049d08013025e067c24c815f000900661728025001a002c09682e5006e093c9d08375128a006400f895923fa00168b4816302de001200fc00d029e007c0b0401985ca4e849f586630206067c2db80ab007e06ea00ac019002a0c7a00cc00d001604b400c830907ae014c3048663011a02bc1f5807f01290066006800b03a24ecc0af9169083e09a40b18004802b09442df4013800e06341708007001604b40099133001a2cac0038015031a00640fd8365070a1db48c19419001100560038013001604b40088003009e19943358021061203a409680b50a96078415787dd0029004e003800b025a0b9409f803d0026004400180930cd6008400a8663004e34946534027800e03a2010c00700fa00340e9854b01d1005609680288027001c09f82e5031a0034005812d003207ec009802100b6013c3358309004e00546a28029839605cc41b4015800e0064006917f0029009e12984212102059c7e14021800e004c0c6801903f60b9409f803d001a002c09680270cc62dbc048825309fa10242038401005200ec354802080533bcc83f907920f61594a1382e28027001c0c6801903f609e409f82e5002608346a98619266d009e003818d003207ec09f82e5001a002c096802709fa05cc41b809100623922013c007027e0b9421b818d003207ec010c00704f204fc172818d001a45fc1ba8a8b224a36b48ce90770072183c55b91990419005e003818d0a02010a00ac00b025a052418e9241281a057c0ae81bb23aa00d43e4845b0255003ea4381631225002e01e800b001e00440238015000e00b42808c5e802b003c005804701260044006837512c63e5c1c981af1c4e00b2007c00f002a00340058021002d0096006802192ce524c4b14017800e063442f8042802b002c5f1949317c1003e006800f012e21ec003800b003219ec13c800d05c2005435994931dfa0f0461a4015800e006433d834d04f21d64033876d004a460c5a18c91026a01a2007c015000e00340078af301e22dca007c007001a0d34091800f188900560fd8835000e09e400585050cf607ec00a805529262e0a00ac34d0c92020a005c00b007a00341728015012602cc00b81af005a052c01085011f1a0e4c7f84021800e0b9400680211e920c748bf8f848043001c0c680b3035e0b94006839301320d947f4401780161b5200ac00b002a001c0c68be101ea010a00ac00d0016005433d86d5002e2a0457180f115a5005e00382790c320d4c9538071243d0056003800d0016006459580f11889))) (q (ReplayFast.packedGroup 4 0xc00089f3000a0044006870127424fac000856d01620022001c2e5226608fca4a949107a64d04333800300a10016000800d03160dd40028011000200242b28023224e097c8774005801a00040408005069a26541709291257a3f144fb862b24e627ca002c9b900030264002800b025a0034009812f0932003c0008d4502be01748fe8d3501a60c242a880252751000601e800b025a00540068013025e126400e8017004a0b944af896712c60b6c7d1800106123da40e8840101d5005e00b8091001a00944b3802b12c5005e006805b12c5003e006801112c5001600a800b002604bc006812d000a000c00b804f0cd6003c0368e971a8a05bc848400f802e010c006825304a24014848814b011e08145064005802a005c006800502be094c9d08e59063d001600a804300160034009800f029600f40968005200a09442048fc7200600848d8864d003d003e0038279001e2c32002c00b025a001401091b1063d0056005800d025a0b8400c80150002008404c8963003d0086000800d00a645e4184401f863e435c210839c802b0b8400c80130cf60034005812d003e0dd400a800705c200340108f6912ca06f42a5855110f6018457881fb0c960d4c012895e804300343318ca7037621ec004817d03f614a4388401f85c200640058013025e) (q (ReplayFast.packedGroup 2 0x2040c58375000a001c331808d03a20ad485a822712fe25f41a68381257a18b44c3871d0035001e001800d0002062c1ba800524620f5a002c007001a00040c5808115820b4c9f593a105ca0954918824f1da60044a4a8037057609e48b6812d0c1e52840c6804310be26d2001c001001a062c00290f3000a) (ReplayFast.packedGroup 0 0x400680031582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40701 : (runProg 6 (evenMask 217) (s40701,get4 s40701 0) p40701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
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
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h56 h63 h64 h76 h84 h87 h90 h93 h94 h96 h107 h109 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40701 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,Z7259,(R u1 Z4 1)⟩,⟨Z782,(R Z4925 u36 36),Z782,Z782⟩,⟨Z1853,(R (R Z5670 u36 36) u60 60),Z1853,Z1853⟩,⟨Z2761,Z6713,Z2761,Z2761⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4228,Z7440,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1073 u87 87) u93 93),(R Z5216 u50 50),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u7 Z1996 7),(R (R Z5818 u51 51) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6834,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4486 u36 36),Z7652,(R u71 Z365 71)⟩,⟨(R u90 Z1328 90),(R (R Z5429 u60 60) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2246,Z6120,Z2246,Z2246⟩,⟨Z3386,Z6950,Z3386,Z3386⟩⟩,⟨⟨Z609,(R (R Z4772 u36 36) u76 76),Z609,Z609⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5552 u93 93) u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2481,(R Z6412 u28 28),Z2481,Z2481⟩,⟨Z3637,Z7107,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3984 u76 76),Z7296,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z4973 u50 50) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R (R Z5703 u36 36) u60 60),Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z6739,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z269,(R Z4340 u109 109),Z7474,Z269⟩,⟨Z1103,(R (R Z5238 u96 96) u107 107),Z1103,Z1103⟩,⟨(R Z2052 u36 36),Z5886,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 Z3193 62),Z6866,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4567 u50 50),Z7699,(R u65 Z424 65)⟩,⟨Z1376,(R Z5459 u51 51),Z1376,Z1376⟩,⟨Z2306,Z6192,Z2306,Z2306⟩,⟨Z3443,Z6991,Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R (R Z4817 u76 76) u93 93) u107 107),Z657,Z657⟩,⟨(R u65 Z1700 65),(R (R Z5587 u36 36) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2501,Z6476,Z2501,Z2501⟩,⟨Z3690,Z7152,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4030 u51 51) u76 76),Z7339,(R u1 Z38 1)⟩,⟨Z909,(R Z4998 u36 36),Z909,Z909⟩,⟨Z1928,(R (R Z5753 u107 107) u109 109),Z1928,Z1928⟩,⟨(R u56 (R u52 Z2879 52) 56),Z6770,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4400 u50 50) u93 93),Z7534,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5263 u51 51),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6895,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4627 u50 50) u109 109),(R Z7737 u28 28),(R u90 Z485 90)⟩,⟨Z1459,(R (R Z5486 u60 60) u109 109),Z1459,Z1459⟩,⟨(R u62 Z2365 62),Z6264,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3501,Z7037,Z3501,Z3501⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4839 u36 36) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1750,(R Z5610 u96 96),Z1750,Z1750⟩,⟨Z2596,(R Z6536 u28 28),Z2596,Z2596⟩,⟨Z3732,Z7189,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4115 u60 60),Z7405,(R u65 Z70 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5032 u109 109),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1969,(R (R Z5777 u50 50) u60 60),Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z6802,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4439 u96 96) u109 109),(R Z7591 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5290 u60 60) u109 109),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2180,Z6052,Z2180,Z2180⟩,⟨Z3335,(R Z6922 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4686 u50 50) u60 60),Z7786,(R Z545 u107 107)⟩,⟨(R u63 Z1557 63),(R (R Z5525 u36 36) u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2420 63),Z6332,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3594,Z7061,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4872 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1788 u36 36) u51 51),(R (R Z5632 u50 50) u96 96),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R Z2662 u116 116),Z6608,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3801,Z7223,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,Z7264,(R u1 Z9 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4935 u60 60),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1862,(R (R (R Z5675 u36 36) u51 51) u107 107),Z1862,Z1862⟩,⟨Z2769,Z6719,Z2769,Z2769⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4240,(R Z7449 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5224 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R (R (R Z5826 u50 50) u60 60) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R Z6839 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4495 u36 36) u51 51),Z7661,(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5434 u96 96) u107 107),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6136,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3413,Z6971,Z3413,Z3413⟩⟩,⟨⟨Z623,(R (R Z4782 u60 60) u76 76),Z623,Z623⟩,⟨Z1659,(R (R (R Z5561 u51 51) u93 93) u109 109),Z1659,Z1659⟩,⟨Z2486,Z6428,Z2486,Z2486⟩,⟨Z3645,Z7122,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3996 u76 76) u93 93),Z7302,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4982 u96 96) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5715 u60 60),Z1897,Z1897⟩,⟨(R Z2821 u120 120),Z6749,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z290,(R Z4352 u51 51),Z7483,Z290⟩,⟨Z1109,(R Z5243 u96 96),Z1109,Z1109⟩,⟨Z2069,Z5910,Z2069,Z2069⟩,⟨(R u126 Z3198 126),Z6882,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4592 u107 107) u109 109),Z7704,(R u65 Z431 65)⟩,⟨Z1388,Z5466,Z1388,Z1388⟩,⟨(R Z2318 u61 61),Z6208,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3449,Z7002,Z3449,Z3449⟩⟩,⟨⟨Z677,(R (R Z4822 u76 76) u93 93),Z677,Z677⟩,⟨Z1706,(R (R Z5591 u36 36) u96 96),Z1706,Z1706⟩,⟨Z2505,(R Z6493 u28 28),Z2505,Z2505⟩,⟨Z3707,Z7158,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4063,Z7350,(R u1 Z42 1)⟩,⟨(R u20 Z922 20),(R Z5013 u109 109),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1945,(R Z5757 u107 107),Z1945,Z1945⟩,⟨(R u56 (R u52 Z2890 52) 56),Z6782,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4408 u93 93),Z7557,(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z5270,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z5992 u28 28),Z2136,Z2136⟩,⟨Z3318,Z6900,Z3318,Z3318⟩⟩,⟨⟨Z500,(R Z4635 u109 109),(R Z7751 u28 28),Z500⟩,⟨(R Z1470 u61 61),(R (R Z5497 u50 50) u60 60),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2388 126),Z6284,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z7042,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4843 u36 36) u50 50) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R (R Z5615 u60 60) u96 96),Z1755,Z1755⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6560 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3738,Z7197,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4199 u93 93),Z7414,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5040 u60 60),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1974,(R (R (R Z5791 u51 51) u107 107) u109 109),Z1974,Z1974⟩,⟨(R u121 Z2956 121),(R Z6808 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4450 u51 51) u96 96),(R Z7596 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R Z5305 u51 51) u60 60),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R Z2187 u122 122),(R Z6064 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3353,Z6927,Z3353,Z3353⟩⟩,⟨⟨Z551,(R (R Z4703 u51 51) u60 60),Z7791,Z551⟩,⟨(R u63 Z1566 63),(R (R Z5534 u93 93) u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6352,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3610,Z7071,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4879 u76 76) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1794,(R (R (R Z5638 u50 50) u51 51) u96 96),Z1794,Z1794⟩,⟨Z2719,Z6636,Z2719,Z2719⟩,⟨Z3809,Z7239,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,Z7283,(R u1 Z14 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z4955,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1868 u116 116),(R (R (R Z5685 u36 36) u60 60) u109 109),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6725,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4318 u96 96),Z7457,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5228 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R (R Z5838 u50 50) u51 51),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6849,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4527,(R Z7689 u28 28),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z5438 u51 51) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,Z6157,Z2280,Z2280⟩,⟨Z3422,Z6976,Z3422,Z3422⟩⟩,⟨⟨(R Z647 u109 109),(R Z4803 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1674 1),(R (R Z5567 u51 51) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2490,Z6448,Z2490,Z2490⟩,⟨Z3663,(R Z7132 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4003 u36 36) u76 76),(R Z7322 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z4987 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,(R (R Z5726 u50 50) u109 109),Z1920,Z1920⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6754 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z294,(R (R Z4372 u93 93) u96 96),Z7492,Z294⟩,⟨Z1118,(R (R Z5252 u36 36) u50 50),Z1118,Z1118⟩,⟨Z2078,Z5934,Z2078,Z2078⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6887,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4602 u51 51) u107 107),Z7715,(R Z461 u26 26)⟩,⟨Z1392,(R (R Z5473 u107 107) u109 109),Z1392,Z1392⟩,⟨Z2348,Z6232,Z2348,Z2348⟩,⟨Z3456,Z7016,Z3456,Z3456⟩⟩,⟨⟨Z683,(R (R (R Z4829 u76 76) u96 96) u107 107),Z683,Z683⟩,⟨(R (R Z1736 u36 36) u50 50),(R (R (R Z5596 u36 36) u60 60) u96 96),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u121 Z2541 121),Z6504,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,Z7171,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4071 u96 96),Z7369,(R u65 Z62 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5021 u107 107) u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1954,(R (R Z5763 u51 51) u109 109),Z1954,Z1954⟩,⟨(R u57 Z2933 57),Z6789,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4422 u36 36) u96 96),Z7572,(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5277 u107 107) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2160,Z6012,Z2160,Z2160⟩,⟨Z3322,Z6908,Z3322,Z3322⟩⟩,⟨⟨Z517,(R Z4654 u51 51),(R Z7763 u28 28),Z517⟩,⟨(R u62 Z1510 62),(R (R Z5511 u93 93) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z6304,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,Z7049,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4853 u50 50) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,(R (R (R Z5620 u51 51) u96 96) u107 107),Z1759,Z1759⟩,⟨Z2652,Z6580,Z2652,Z2652⟩,⟨Z3754,Z7204,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4210,Z7429,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z5052 u60 60),Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R (R Z5797 u51 51) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6815,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4456 u96 96),Z7604,(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5420 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨Z3373,Z6934,Z3373,Z3373⟩⟩,⟨⟨Z559,(R (R Z4742 u76 76) u107 107),Z7824,Z559⟩,⟨Z1574,(R (R Z5540 u60 60) u93 93),Z1574,Z1574⟩,⟨Z2454,Z6368,Z2454,Z2454⟩,⟨Z3616,Z7076,Z3616,Z3616⟩⟩,⟨⟨Z758,(R (R Z4887 u60 60) u76 76),Z758,Z758⟩,⟨(R Z1815 u107 107),(R Z5653 u36 36),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2731,Z6664,Z2731,Z2731⟩,⟨Z3829,Z7244,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3898,Z7289,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z4966 u93 93) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,(R (R Z5694 u36 36) u50 50),Z1873,Z1873⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6734,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z247,Z4328,Z7468,Z247⟩,⟨Z1098,(R (R Z5233 u60 60) u93 93),Z1098,Z1098⟩,⟨Z2024,(R (R Z5858 u50 50) u60 60),Z2024,Z2024⟩,⟨(R (R Z3123 u116 116) u122 122),Z6853,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4548 u60 60),(R Z7694 u28 28),(R u65 Z415 65)⟩,⟨Z1370,(R (R Z5449 u36 36) u51 51),Z1370,Z1370⟩,⟨(R (R Z2291 u76 76) u107 107),Z6176,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3430,Z6983,Z3430,Z3430⟩⟩,⟨⟨Z652,(R (R (R Z4813 u76 76) u93 93) u96 96),Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R (R Z5575 u50 50) u60 60) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2497,Z6460,Z2497,Z2497⟩,⟨Z3671,Z7142,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4022 u76 76),Z7329,(R u65 Z34 65)⟩,⟨Z897,(R (R Z4993 u36 36) u107 107),Z897,Z897⟩,⟨Z1924,(R (R Z5738 u50 50) u51 51),Z1924,Z1924⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6761,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z298,(R (R Z4388 u93 93) u107 107),Z7513,Z298⟩,⟨(R Z1126 u94 94),(R Z5259 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2082 u120 120),Z5960,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 Z3231 63),(R Z6891 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z473,(R (R Z4615 u60 60) u107 107),Z7727,Z473⟩,⟨Z1449,(R Z5481 u109 109),Z1449,Z1449⟩,⟨(R u62 Z2358 62),Z6248,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,Z7026,Z3471,Z3471⟩⟩,⟨⟨Z693,(R (R (R Z4833 u51 51) u76 76) u96 96),Z693,Z693⟩,⟨Z1743,(R (R Z5603 u51 51) u96 96),Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6520,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7177,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4091 u109 109),Z7396,(R u65 Z66 65)⟩,⟨(R u20 Z973 20),(R (R Z5027 u60 60) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1962,(R Z5769 u51 51),Z1962,Z1962⟩,⟨(R u57 Z2939 57),Z6795,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4431 u96 96),Z7585,(R u71 Z326 71)⟩,⟨(R u20 Z1193 20),(R Z5285 u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2166,Z6036,Z2166,Z2166⟩,⟨Z3326,Z6918,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4675 u50 50) u51 51),Z7777,(R Z540 u76 76)⟩,⟨Z1553,(R (R (R Z5515 u50 50) u93 93) u96 96),Z1553,Z1553⟩,⟨(R u63 Z2407 63),Z6316,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3575,Z7056,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4866 u60 60) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R (R (R Z5626 u50 50) u96 96) u109 109),Z1763,Z1763⟩,⟨Z2658,Z6592,Z2658,Z2658⟩,⟨Z3760,Z7216,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4219 u107 107),Z7436,(R Z163 u36 36)⟩,⟨Z1047,Z5211,Z1047,Z1047⟩,⟨(R u7 Z1990 7),(R (R Z5807 u51 51) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6822,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4471 u36 36),(R Z7633 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5424 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6104,Z2212,Z2212⟩,⟨Z3380,Z6939,Z3380,Z3380⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4746 u51 51) u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R Z5545 u50 50) u93 93),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2472,Z6392,Z2472,Z2472⟩,⟨Z3620,Z7096,Z3620,Z3620⟩⟩,⟨⟨Z774,(R (R (R Z4896 u51 51) u60 60) u76 76),Z774,Z774⟩,⟨Z1846,(R (R Z5664 u36 36) u109 109),Z1846,Z1846⟩,⟨(R Z2743 u61 61),Z6688,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3861,(R Z7252 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,Z7260,(R u1 Z5 1)⟩,⟨Z783,Z4926,Z783,Z783⟩,⟨Z1855,(R (R (R Z5672 u36 36) u107 107) u109 109),Z1855,Z1855⟩,⟨Z2764,Z6714,Z2764,Z2764⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4231 u50 50),Z7441,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1074 u93 93),(R Z5220 u60 60),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1997 7),(R Z5819 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6835,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4490 u36 36) u50 50),Z7653,(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5431 u36 36) u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2249,Z6124,Z2249,Z2249⟩,⟨Z3388,Z6953,Z3388,Z3388⟩⟩,⟨⟨Z615,(R Z4773 u76 76),Z615,Z615⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5553 u50 50) u93 93) u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2482,Z6416,Z2482,Z2482⟩,⟨Z3641,Z7112,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3990 u76 76),(R Z7297 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4975 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z5709 u109 109),Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6743,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,Z4342,Z7475,Z270⟩,⟨Z1105,(R (R Z5239 u96 96) u109 109),Z1105,Z1105⟩,⟨Z2058,Z5890,Z2058,Z2058⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6869,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4571 u51 51),Z7700,(R u65 Z427 65)⟩,⟨Z1378,(R Z5462 u60 60),Z1378,Z1378⟩,⟨Z2310,(R Z6196 u28 28),Z2310,Z2310⟩,⟨Z3445,(R Z6992 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z663,(R (R (R Z4818 u76 76) u93 93) u109 109),Z663,Z663⟩,⟨(R u65 Z1701 65),(R (R Z5588 u36 36) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2502,Z6480,Z2502,Z2502⟩,⟨Z3691,Z7153,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4031 u51 51) u76 76),(R Z7343 u28 28),(R u1 Z39 1)⟩,⟨(R u90 Z910 90),(R Z5004 u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1930,(R Z5754 u107 107),Z1930,Z1930⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6772,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4403 u51 51) u93 93),Z7535,(R u7 Z307 7)⟩,⟨(R u7 Z1137 7),Z5264,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5980,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),Z6896,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4630 u51 51) u109 109),(R Z7738 u28 28),(R u90 Z486 90)⟩,⟨Z1461,(R Z5488 u50 50),Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z6268,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3503,Z7038,Z3503,Z3503⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4840 u36 36) u76 76) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1752,(R (R Z5611 u50 50) u96 96),Z1752,Z1752⟩,⟨Z2605,(R Z6544 u28 28),Z2605,Z2605⟩,⟨Z3733,Z7191,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4116 u60 60),Z7408,(R u65 Z71 65)⟩,⟨(R u20 Z982 20),(R (R Z5034 u60 60) u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1971,(R (R Z5781 u51 51) u60 60),Z1971,Z1971⟩,⟨(R (R u57 Z2948 57) u61 61),Z6805,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z334,(R (R Z4440 u96 96) u109 109),(R Z7592 u28 28),Z334⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5292 u50 50),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R Z2183 u122 122),Z6056,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3341,Z6923,Z3341,Z3341⟩⟩,⟨⟨Z547,(R (R Z4688 u50 50) u60 60),Z7787,Z547⟩,⟨Z1558,(R (R (R Z5526 u36 36) u50 50) u93 93),Z1558,Z1558⟩,⟨Z2423,Z6337,Z2423,Z2423⟩,⟨Z3595,Z7063,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4874 u60 60) u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1789 u36 36) u51 51),(R (R Z5633 u51 51) u96 96),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R Z2663 u116 116),Z6612,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3803,Z7224,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,Z7266,(R u1 Z11 1)⟩,⟨(R Z806 u76 76),(R Z4952 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1865 u116 116),(R (R Z5676 u36 36) u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2770,Z6720,Z2770,Z2770⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4248 u60 60),(R Z7450 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1078,(R Z5225 u93 93),Z1078,Z1078⟩,⟨(R u71 Z2013 71),(R (R Z5828 u51 51) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3104,(R Z6842 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4506 u36 36) u60 60),Z7667,(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5435 u96 96) u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6144,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3415,(R Z6972 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z625,(R (R Z4799 u76 76) u93 93),Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5562 u93 93) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z6432,Z2487,Z2487⟩,⟨Z3647,Z7123,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3998 u76 76) u96 96),Z7303,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z4983 u96 96) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,(R (R Z5720 u51 51) u107 107),Z1900,Z1900⟩,⟨Z2825,Z6750,Z2825,Z2825⟩⟩,⟨⟨Z291,Z4356,Z7487,Z291⟩,⟨Z1112,(R (R Z5245 u60 60) u96 96),Z1112,Z1112⟩,⟨Z2071,Z5918,Z2071,Z2071⟩,⟨(R u126 Z3201 126),Z6884,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z436,(R Z4594 u107 107),Z7712,Z436⟩,⟨Z1389,(R Z5467 u50 50),Z1389,Z1389⟩,⟨(R Z2319 u61 61),Z6212,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3451,Z7003,Z3451,Z3451⟩⟩,⟨⟨Z679,(R (R (R Z4824 u60 60) u76 76) u93 93),Z679,Z679⟩,⟨Z1712,(R (R (R Z5592 u36 36) u50 50) u96 96),Z1712,Z1712⟩,⟨Z2506,(R Z6496 u28 28),Z2506,Z2506⟩,⟨Z3708,Z7163,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4064,(R Z7356 u28 28),(R u1 Z43 1)⟩,⟨(R Z943 u51 51),Z5014,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1948,(R (R Z5759 u60 60) u107 107),Z1948,Z1948⟩,⟨(R u56 (R u52 Z2891 52) 56),(R Z6783 u28 28),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4413 u60 60) u93 93),Z7561,(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5271 u50 50),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z5996,Z2151,Z2151⟩,⟨Z3319,Z6901,Z3319,Z3319⟩⟩,⟨⟨Z503,(R Z4636 u109 109),(R Z7753 u28 28),Z503⟩,⟨(R Z1471 u61 61),(R Z5499 u51 51),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2390 126),Z6292,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,(R Z7043 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4844 u36 36) u51 51) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R (R (R Z5617 u96 96) u107 107) u109 109),Z1756,Z1756⟩,⟨(R Z2611 u122 122),(R Z6568 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3739,Z7198,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4203 u96 96),Z7420,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5042 u50 50) u51 51),Z1023,Z1023⟩,⟨Z1975,(R (R Z5792 u107 107) u109 109),Z1975,Z1975⟩,⟨(R u121 Z2957 121),Z6809,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4451 u51 51) u96 96),Z7600,(R u7 Z338 7)⟩,⟨(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R Z5308 u60 60),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R Z2188 u122 122),Z6068,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3355,Z6928,Z3355,Z3355⟩⟩,⟨⟨Z553,(R (R Z4704 u51 51) u60 60),Z7793,Z553⟩,⟨(R u63 Z1568 63),(R (R Z5536 u50 50) u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6356,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3613,(R Z7072 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4881 u60 60) u76 76) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R (R (R Z5641 u50 50) u60 60) u96 96),Z1797,Z1797⟩,⟨Z2722,Z6644,Z2722,Z2722⟩,⟨Z3823,Z7241,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,Z7284,(R u1 Z15 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4958 u109 109),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1869 u116 116),(R (R Z5687 u36 36) u50 50),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u62 Z2780 62),Z6726,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4319 u96 96),Z7458,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,(R (R Z5229 u50 50) u93 93),Z1083,Z1083⟩,⟨(R u71 Z2021 71),(R Z5839 u50 50),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6850,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4535 u51 51),(R Z7691 u28 28),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5439 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,Z6160,Z2282,Z2282⟩,⟨Z3424,Z6979,Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4805 u76 76) u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1677 1),(R Z5568 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2491,Z6449,Z2491,Z2491⟩,⟨Z3665,(R Z7133 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4006 u76 76),Z7323,(R u65 Z31 65)⟩,⟨Z859,(R (R Z4989 u60 60) u96 96),Z859,Z859⟩,⟨(R Z1921 u109 109),(R (R Z5730 u60 60) u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6755,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z295,(R Z4379 u93 93),Z7500,Z295⟩,⟨Z1121,(R (R Z5253 u36 36) u51 51),Z1121,Z1121⟩,⟨(R Z2079 u120 120),Z5942,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 Z3228 63),Z6888,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z462,(R (R Z4603 u51 51) u107 107),Z7719,Z462⟩,⟨Z1393,(R Z5474 u107 107),Z1393,Z1393⟩,⟨(R u62 Z2351 62),Z6236,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,Z7021,Z3458,Z3458⟩⟩,⟨⟨Z687,(R (R (R Z4830 u76 76) u96 96) u109 109),Z687,Z687⟩,⟨(R (R Z1738 u36 36) u50 50),(R (R Z5599 u96 96) u107 107),(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R u121 Z2542 121),Z6508,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,Z7173,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4072 u96 96),Z7377,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z5022 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,(R Z5764 u109 109),Z1957,Z1957⟩,⟨(R u57 Z2935 57),Z6790,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4423 u36 36) u96 96),Z7575,(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5279 u50 50) u107 107),Z1182,Z1182⟩,⟨Z2161,Z6020,Z2161,Z2161⟩,⟨Z3323,Z6909,Z3323,Z3323⟩⟩,⟨⟨Z518,(R Z4655 u51 51),(R Z7765 u28 28),Z518⟩,⟨(R u62 Z1515 62),(R (R (R Z5512 u93 93) u96 96) u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z6305,Z2401,Z2401⟩,⟨Z3533,Z7050,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4857 u60 60) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R (R Z5621 u96 96) u107 107),Z1760,Z1760⟩,⟨Z2655,Z6581,Z2655,Z2655⟩,⟨Z3756,Z7206,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4212,Z7431,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z5208 u93 93),Z1041,Z1041⟩,⟨(R u7 Z1984 7),(R (R Z5800 u60 60) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6817,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4462 u60 60) u96 96),Z7615,(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5421 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2200,Z6089,Z2200,Z2200⟩,⟨Z3375,Z6935,Z3375,Z3375⟩⟩,⟨⟨Z561,(R (R Z4743 u76 76) u109 109),Z7843,Z561⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R Z5542 u93 93) u107 107),(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨Z2459,Z6376,Z2459,Z2459⟩,⟨Z3617,Z7077,Z3617,Z3617⟩⟩,⟨⟨Z770,(R (R (R Z4889 u50 50) u51 51) u76 76),Z770,Z770⟩,⟨(R Z1816 u107 107),(R (R Z5657 u36 36) u50 50),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,Z6672,Z2735,Z2735⟩,⟨Z3830,Z7245,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3966 u60 60),Z7293,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z4967 u36 36) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R (R (R Z5696 u36 36) u50 50) u60 60),Z1876,Z1876⟩,⟨(R u62 Z2792 62),Z6735,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z265,Z4330,Z7469,Z265⟩,⟨Z1100,(R (R Z5235 u36 36) u96 96),Z1100,Z1100⟩,⟨Z2030,(R (R Z5864 u51 51) u60 60),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6855,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4554 u107 107),(R Z7696 u28 28),(R u65 Z418 65)⟩,⟨Z1372,(R (R Z5452 u36 36) u60 60),Z1372,Z1372⟩,⟨(R (R Z2292 u76 76) u107 107),Z6180,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3434,Z6984,Z3434,Z3434⟩⟩,⟨⟨Z653,(R (R (R Z4814 u36 36) u76 76) u93 93),Z653,Z653⟩,⟨(R u65 Z1694 65),(R (R Z5577 u51 51) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z6464,Z2498,Z2498⟩,⟨Z3675,Z7144,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,(R Z4023 u76 76),Z7332,Z35⟩,⟨(R u90 Z899 90),(R (R Z4994 u36 36) u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1925,(R (R Z5741 u50 50) u60 60),Z1925,Z1925⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z6763,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4391 u93 93) u109 109),(R Z7522 u28 28),(R u7 Z302 7)⟩,⟨(R Z1127 u94 94),(R Z5260 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z5964,Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6892,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4616 u60 60) u107 107),(R Z7733 u28 28),(R u90 Z476 90)⟩,⟨Z1450,(R (R Z5482 u50 50) u109 109),Z1450,Z1450⟩,⟨(R u62 Z2360 62),Z6252,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3472,Z7028,Z3472,Z3472⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4834 u76 76) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1744,(R (R Z5606 u60 60) u96 96),Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z6521,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3725,Z7179,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4096,Z7398,(R u65 Z67 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5029 u109 109),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1963,Z5770,Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R Z6796 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4434 u96 96) u107 107),(R Z7588 u28 28),(R u71 Z327 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5286 u50 50) u109 109),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2171,Z6040,Z2171,Z2171⟩,⟨Z3327,Z6919,Z3327,Z3327⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4676 u50 50) u51 51),Z7778,(R (R Z541 u76 76) u107 107)⟩,⟨Z1554,(R (R (R Z5516 u51 51) u93 93) u96 96),Z1554,Z1554⟩,⟨(R u63 Z2413 63),Z6320,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3589,Z7057,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1764,(R (R (R Z5627 u51 51) u96 96) u109 109),Z1764,Z1764⟩,⟨Z2659,Z6597,Z2659,Z2659⟩,⟨Z3762,(R Z7217 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4220 u107 107),Z7437,(R (R Z188 u76 76) u84 84)⟩,⟨Z1049,(R Z5213 u107 107),Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R (R (R Z5809 u51 51) u60 60) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6823,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4473 u36 36),Z7634,(R u71 Z362 71)⟩,⟨(R u90 Z1316 90),(R (R Z5425 u50 50) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2213,Z6108,Z2213,Z2213⟩,⟨Z3382,Z6940,Z3382,Z3382⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4749 u60 60) u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5547 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2475 u64 64),Z6400,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3632,(R Z7097 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z777,(R (R Z4899 u60 60) u76 76),Z777,Z777⟩,⟨Z1848,(R Z5665 u36 36),Z1848,Z1848⟩,⟨(R Z2744 u61 61),Z6692,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3866,(R Z7253 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,Z7261,(R u1 Z6 1)⟩,⟨Z788,Z4927,Z788,Z788⟩,⟨Z1857,(R (R Z5673 u36 36) u107 107),Z1857,Z1857⟩,⟨Z2766,Z6717,Z2766,Z2766⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4232 u50 50),Z7443,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1075 u87 87) u93 93),(R (R Z5222 u93 93) u96 96),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u71 Z2007 71),(R (R Z5821 u60 60) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z6836,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4491 u36 36) u50 50),Z7655,(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5432 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2255,Z6128,Z2255,Z2255⟩,⟨Z3390,Z6960,Z3390,Z3390⟩⟩,⟨⟨Z620,(R (R Z4776 u76 76) u109 109),Z620,Z620⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5554 u51 51) u93 93) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2484,Z6420,Z2484,Z2484⟩,⟨Z3642,Z7119,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3991 u76 76),Z7298,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z4977 u60 60) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z5710,Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6744,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z271,Z4343,Z7479,Z271⟩,⟨Z1106,(R Z5240 u96 96),Z1106,Z1106⟩,⟨Z2061,Z5898,Z2061,Z2061⟩,⟨(R u126 Z3195 126),Z6874,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4590 u107 107) u109 109),Z7701,(R u65 Z428 65)⟩,⟨Z1381,(R Z5464 u107 107),Z1381,Z1381⟩,⟨Z2313,Z6200,Z2313,Z2313⟩,⟨Z3446,(R Z6995 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z675,(R (R (R Z4820 u50 50) u76 76) u93 93),Z675,Z675⟩,⟨(R u65 Z1703 65),(R (R (R Z5589 u36 36) u96 96) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2503,Z6484,Z2503,Z2503⟩,⟨Z3692,Z7155,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4042 u60 60) u76 76),Z7346,(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R Z5006 u50 50),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R (R Z5755 u50 50) u107 107),Z1931,Z1931⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6779,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4405 u93 93),Z7536,(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z5266 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5984,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z6897,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4631 u51 51) u109 109),(R Z7740 u28 28),(R Z488 u76 76)⟩,⟨Z1464,(R Z5492 u60 60),Z1464,Z1464⟩,⟨(R u62 Z2368 62),Z6272,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3505,Z7039,Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R (R Z4841 u36 36) u76 76) u109 109),Z705,Z705⟩,⟨Z1753,(R (R Z5612 u51 51) u96 96),Z1753,Z1753⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6548 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3735,(R Z7192 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4195,Z7412,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5036 u50 50),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1972,(R Z5784 u60 60),Z1972,Z1972⟩,⟨(R u121 Z2954 121),Z6806,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4443 u96 96),(R Z7593 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),Z5294,(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R Z2185 u122 122),Z6057,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3351,Z6925,Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4695 u51 51),Z7788,Z548⟩,⟨(R u63 Z1560 63),(R (R (R Z5527 u36 36) u51 51) u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6340,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3596,Z7064,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4876 u76 76) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1790 u36 36) u51 51),(R Z5634 u96 96),(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨(R Z2664 u116 116),Z6628,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3806,Z7235,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7267,(R u1 Z12 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z4953 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1866,(R (R (R Z5678 u36 36) u60 60) u107 107),Z1866,Z1866⟩,⟨Z2771,Z6722,Z2771,Z2771⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4315 u93 93),Z7455,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z5226 u93 93) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R (R (R Z5830 u51 51) u60 60) u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3107,(R Z6844 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z387,(R Z4523 u109 109),Z7674,Z387⟩,⟨Z1341,(R Z5436 u96 96),Z1341,Z1341⟩,⟨(R (R Z2268 u36 36) u60 60),Z6148,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3417,Z6973,Z3417,Z3417⟩⟩,⟨⟨Z626,(R (R Z4800 u76 76) u96 96),Z626,Z626⟩,⟨(R u1 Z1666 1),(R (R (R Z5564 u60 60) u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z6436,Z2488,Z2488⟩,⟨Z3651,Z7124,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3999 u76 76) u96 96),Z7304,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z4985 u50 50) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R (R Z5723 u60 60) u107 107),Z1903,Z1903⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6751,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z292,(R Z4364 u60 60),Z7490,Z292⟩,⟨Z1114,(R Z5247 u36 36),Z1114,Z1114⟩,⟨Z2074,Z5926,Z2074,Z2074⟩,⟨(R u126 Z3202 126),Z6885,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z440,(R Z4595 u107 107),Z7713,Z440⟩,⟨Z1390,(R Z5468 u51 51),Z1390,Z1390⟩,⟨(R Z2320 u61 61),Z6216,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3452,Z7004,Z3452,Z3452⟩⟩,⟨⟨Z680,(R (R (R Z4826 u36 36) u76 76) u96 96),Z680,Z680⟩,⟨(R Z1734 u36 36),(R (R (R Z5593 u36 36) u51 51) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2535 121),Z6497,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,Z7164,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4067 u93 93),Z7365,(R u1 Z44 1)⟩,⟨Z958,(R Z5016 u51 51),Z958,Z958⟩,⟨Z1949,(R Z5761 u109 109),Z1949,Z1949⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6784,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4415 u60 60) u93 93),(R Z7568 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5273,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2157,Z6004,Z2157,Z2157⟩,⟨Z3320,Z6905,Z3320,Z3320⟩⟩,⟨⟨Z514,(R (R Z4643 u60 60) u109 109),(R Z7759 u28 28),Z514⟩,⟨(R u62 Z1504 62),(R (R (R Z5509 u36 36) u93 93) u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),Z6296,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3527,Z7044,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4845 u36 36) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R Z5618 u96 96) u107 107),Z1757,Z1757⟩,⟨(R (R Z2612 u116 116) u122 122),Z6572,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3741,Z7199,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4204 u96 96),Z7423,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R Z5047 u51 51),Z1025,Z1025⟩,⟨Z1976,(R (R (R Z5794 u60 60) u107 107) u109 109),Z1976,Z1976⟩,⟨(R u121 Z2958 121),Z6813,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4452 u51 51) u96 96),Z7601,(R u7 Z339 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5418 u93 93) u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2194,Z6076,Z2194,Z2194⟩,⟨Z3359,Z6929,Z3359,Z3359⟩⟩,⟨⟨Z555,(R Z4716 u60 60),Z7819,Z555⟩,⟨(R u63 Z1569 63),(R (R Z5537 u51 51) u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6360,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3614,Z7073,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4883 u50 50) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1813 u107 107),(R (R (R Z5645 u51 51) u60 60) u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2723,Z6652,Z2723,Z2723⟩,⟨Z3826,Z7242,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,Z7286,(R u1 Z16 1)⟩,⟨Z811,(R Z4961 u51 51),Z811,Z811⟩,⟨(R Z1870 u116 116),(R (R Z5688 u36 36) u51 51),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u62 Z2781 62),Z6731,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4320 u96 96),Z7462,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5230 u51 51) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R (R Z5845 u51 51) u60 60),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u122 122),Z6851,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4536 u51 51),(R Z7692 u28 28),(R u1 Z404 1)⟩,⟨Z1368,(R (R Z5441 u60 60) u96 96),Z1368,Z1368⟩,⟨Z2285,Z6168,Z2285,Z2285⟩,⟨Z3425,Z6981,Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4808 u51 51) u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1678 1),(R (R Z5570 u60 60) u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2493,Z6452,Z2493,Z2493⟩,⟨Z3666,Z7140,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4010 u76 76),Z7325,(R u65 Z32 65)⟩,⟨Z864,(R Z4991 u36 36),Z864,Z864⟩,⟨(R Z1922 u109 109),(R Z5733 u51 51),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u63 Z2839 63),Z6759,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z296,(R Z4380 u93 93),Z7503,Z296⟩,⟨(R Z1123 u94 94),(R (R Z5256 u36 36) u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2080 u120 120),Z5950,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 Z3229 63),Z6889,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4604 u51 51) u107 107),Z7723,(R Z464 u26 26)⟩,⟨(R u90 Z1424 90),(R (R Z5476 u51 51) u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2354 62),Z6240,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,Z7023,Z3469,Z3469⟩⟩,⟨⟨Z689,(R (R Z4831 u76 76) u96 96),Z689,Z689⟩,⟨Z1740,(R Z5601 u96 96),Z1740,Z1740⟩,⟨(R u121 Z2544 121),Z6512,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3716,Z7175,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4087 u107 107),Z7389,(R u65 Z64 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5023 u50 50) u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1959,(R (R Z5766 u60 60) u109 109),Z1959,Z1959⟩,⟨(R u57 Z2936 57),Z6793,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4427 u96 96),(R Z7578 u28 28),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),(R (R Z5280 u51 51) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2162,Z6028,Z2162,Z2162⟩,⟨Z3324,Z6911,Z3324,Z3324⟩⟩,⟨⟨Z519,(R Z4656 u51 51),Z7771,Z519⟩,⟨(R u62 Z1516 62),(R (R (R Z5513 u93 93) u96 96) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,Z6308,Z2402,Z2402⟩,⟨Z3534,Z7053,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4862 u50 50) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R (R (R Z5623 u60 60) u96 96) u107 107),Z1761,Z1761⟩,⟨Z2656,Z6584,Z2656,Z2656⟩,⟨Z3758,Z7210,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4215,(R Z7434 u28 28),Z141⟩,⟨Z1044,(R Z5209 u96 96),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R (R Z5802 u50 50) u51 51) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6818,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4463 u60 60) u96 96),Z7623,(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5422 u93 93) u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2206,Z6092,Z2206,Z2206⟩,⟨Z3376,(R Z6936 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z564,(R Z4744 u76 76),Z7845,Z564⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R Z5543 u93 93) u109 109),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2461,Z6380,Z2461,Z2461⟩,⟨Z3618,Z7078,Z3618,Z3618⟩⟩,⟨⟨Z771,(R (R (R Z4892 u50 50) u60 60) u76 76),Z771,Z771⟩,⟨(R Z1817 u107 107),(R (R Z5658 u36 36) u51 51),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,Z6676,Z2738,Z2738⟩,⟨Z3833,Z7247,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),Z7294,(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R Z4968 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,(R (R Z5698 u36 36) u51 51),Z1879,Z1879⟩,⟨(R u126 Z2803 126),Z6737,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z267,(R Z4335 u107 107),Z7470,Z267⟩,⟨Z1101,(R Z5236 u96 96),Z1101,Z1101⟩,⟨(R u56 Z2044 56),Z5874,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z3191 62),Z6857,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4556 u107 107),Z7697,(R u65 Z421 65)⟩,⟨Z1373,(R Z5455 u107 107),Z1373,Z1373⟩,⟨Z2297,Z6184,Z2297,Z2297⟩,⟨Z3439,Z6986,Z3439,Z3439⟩⟩,⟨⟨Z654,(R (R Z4815 u76 76) u93 93),Z654,Z654⟩,⟨(R u65 Z1695 65),(R (R (R Z5579 u51 51) u60 60) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2499,Z6468,Z2499,Z2499⟩,⟨Z3677,Z7146,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4026 u50 50) u76 76),Z7337,(R u1 Z36 1)⟩,⟨(R u90 Z907 90),(R (R Z4996 u36 36) u50 50),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1926,(R (R Z5745 u51 51) u60 60),Z1926,Z1926⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6767,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4392 u93 93) u109 109),Z7531,(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),Z5261,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z5968,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6893,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4623 u109 109),(R Z7734 u28 28),(R u90 Z483 90)⟩,⟨Z1455,(R (R Z5483 u51 51) u109 109),Z1455,Z1455⟩,⟨(R u62 Z2362 62),(R Z6256 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3475,Z7030,Z3475,Z3475⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4836 u60 60) u76 76) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1746,(R (R Z5608 u96 96) u107 107),Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z6524,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3726,Z7183,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4099 u50 50),Z7400,(R u65 Z68 65)⟩,⟨(R u20 Z976 20),(R (R Z5030 u50 50) u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1965,(R Z5772 u60 60),Z1965,Z1965⟩,⟨(R u57 Z2941 57),Z6797,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4435 u96 96) u107 107),(R Z7589 u28 28),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),(R (R Z5287 u51 51) u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2173,Z6044,Z2173,Z2173⟩,⟨Z3328,Z6920,Z3328,Z3328⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4679 u50 50),Z7779,(R (R Z543 u76 76) u107 107)⟩,⟨Z1555,(R (R Z5517 u93 93) u96 96),Z1555,Z1555⟩,⟨(R u63 Z2415 63),Z6324,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3591,(R Z7058 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4869 u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R (R Z5628 u96 96) u109 109),Z1765,Z1765⟩,⟨(R Z2660 u116 116),Z6600,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3763,Z7218,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4223 u109 109),Z7438,(R Z189 u76 76)⟩,⟨Z1056,(R Z5214 u109 109),Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R (R Z5812 u60 60) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6829 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4475 u36 36),Z7636,(R u71 Z363 71)⟩,⟨(R u90 Z1317 90),(R (R Z5426 u51 51) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2242,Z6112,Z2242,Z2242⟩,⟨Z3384,Z6941,Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4769 u76 76),Z599,Z599⟩,⟨Z1608,(R (R Z5549 u60 60) u93 93),Z1608,Z1608⟩,⟨(R Z2477 u64 64),Z6404,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3633,Z7098,Z3633,Z3633⟩⟩,⟨⟨Z779,(R Z4923 u93 93),Z779,Z779⟩,⟨Z1849,(R (R Z5666 u36 36) u50 50),Z1849,Z1849⟩,⟨Z2748,Z6700,Z2748,Z2748⟩,⟨Z3868,(R Z7254 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,Z7262,(R u1 Z7 1)⟩,⟨Z799,(R Z4929 u109 109),Z799,Z799⟩,⟨Z1859,(R (R (R Z5674 u36 36) u50 50) u107 107),Z1859,Z1859⟩,⟨Z2767,Z6718,Z2767,Z2767⟩⟩,⟨⟨Z194,(R Z4235 u51 51),(R Z7444 u28 28),Z194⟩,⟨Z1076,(R (R Z5223 u36 36) u93 93),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R (R (R Z5823 u50 50) u51 51) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3048 121),Z6838,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4494 u36 36) u51 51),Z7657,(R u71 Z368 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5433 u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2264 u36 36),(R Z6132 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3412,(R Z6961 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z621,(R (R Z4778 u50 50) u76 76),Z621,Z621⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5559 u93 93) u109 109),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2485,Z6424,Z2485,Z2485⟩,⟨Z3644,Z7120,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3995 u76 76) u93 93),Z7300,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4979 u36 36) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R Z5711 u50 50),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6745,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z4350 u51 51),Z7482,Z287⟩,⟨Z1108,(R (R Z5241 u50 50) u96 96),Z1108,Z1108⟩,⟨Z2067,Z5906,Z2067,Z2067⟩,⟨(R u126 Z3197 126),Z6878,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4591 u107 107) u109 109),Z7702,(R u65 Z430 65)⟩,⟨Z1384,(R Z5465 u109 109),Z1384,Z1384⟩,⟨(R Z2316 u61 61),Z6204,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3447,Z7001,Z3447,Z3447⟩⟩,⟨⟨Z676,(R (R (R Z4821 u51 51) u76 76) u93 93),Z676,Z676⟩,⟨(R u65 Z1704 65),(R (R (R Z5590 u36 36) u96 96) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,Z6492,Z2504,Z2504⟩,⟨Z3696,Z7157,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4043 u60 60) u76 76),Z7348,(R u1 Z41 1)⟩,⟨Z917,(R Z5010 u60 60),Z917,Z917⟩,⟨Z1937,(R (R Z5756 u51 51) u107 107),Z1937,Z1937⟩,⟨(R u56 Z2888 56),Z6780,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4406 u93 93),Z7538,(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5269 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5988,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3317,Z6898,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4633 u109 109),(R Z7749 u28 28),Z493⟩,⟨(R Z1469 u61 61),(R (R Z5494 u50 50) u51 51),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2386 126),Z6276,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z7040,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4842 u36 36) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,(R Z5613 u96 96),Z1754,Z1754⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6552 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3737,Z7193,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4197 u93 93),(R Z7413 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z5037 u51 51),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1973,(R (R (R Z5790 u50 50) u107 107) u109 109),Z1973,Z1973⟩,⟨(R u121 Z2955 121),Z6807,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4447 u50 50) u96 96),(R Z7594 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5301 u50 50) u60 60),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2186 u122 122),Z6060,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨Z550,(R Z4696 u51 51),Z7790,Z550⟩,⟨(R u63 Z1562 63),(R (R (R Z5530 u36 36) u60 60) u93 93),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6348,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3609,Z7070,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4877 u50 50) u76 76) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u51 51),(R (R Z5636 u60 60) u96 96),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2665,Z6632,Z2665,Z2665⟩,⟨Z3808,(R Z7238 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z7278,(R u1 Z13 1)⟩,⟨(R Z808 u96 96),(R Z4954 u36 36),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1867 u116 116),(R (R Z5680 u36 36) u109 109),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2772,Z6723,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4316 u93 93),Z7456,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,(R (R Z5227 u93 93) u109 109),Z1080,Z1080⟩,⟨(R u71 Z2018 71),(R (R Z5833 u60 60) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3116,(R Z6845 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z389 1),(R Z4524 u109 109),(R Z7688 u28 28),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5437 u50 50) u96 96),Z1358,Z1358⟩,⟨Z2279,Z6152,Z2279,Z2279⟩,⟨Z3420,Z6975,Z3420,Z3420⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4801 u36 36) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5566 u50 50) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6440,Z2489,Z2489⟩,⟨Z3661,(R Z7128 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4002 u36 36) u76 76),Z7320,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z4986 u51 51) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),(R Z5725 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u56 Z2829 56),Z6753,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z293,(R (R Z4371 u93 93) u96 96),(R Z7491 u28 28),Z293⟩,⟨Z1115,(R (R Z5249 u36 36) u107 107),Z1115,Z1115⟩,⟨(R Z2077 u120 120),Z5930,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3207 126),Z6886,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z453,(R Z4596 u107 107),Z7714,Z453⟩,⟨Z1391,(R Z5471 u60 60),Z1391,Z1391⟩,⟨(R Z2321 u61 61),Z6224,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,Z7006,Z3454,Z3454⟩⟩,⟨⟨Z682,(R (R Z4828 u76 76) u96 96),Z682,Z682⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5594 u36 36) u96 96),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u121 Z2538 121),Z6500,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3712,Z7166,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4068 u93 93),Z7367,(R u1 Z45 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5019 u60 60),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1951,(R (R Z5762 u50 50) u109 109),Z1951,Z1951⟩,⟨(R (R u56 Z2902 56) u64 64),Z6788,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4416 u60 60) u93 93),Z7569,(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5275 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2159,Z6008,Z2159,Z2159⟩,⟨Z3321,Z6906,Z3321,Z3321⟩⟩,⟨⟨Z515,(R (R Z4644 u60 60) u109 109),(R Z7762 u28 28),Z515⟩,⟨(R u62 Z1509 62),(R (R Z5510 u93 93) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z6300,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,Z7048,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4847 u36 36) u60 60) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R (R Z5619 u50 50) u96 96) u107 107),Z1758,Z1758⟩,⟨Z2651,Z6576,Z2651,Z2651⟩,⟨Z3752,Z7202,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4207 u36 36),Z7428,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z5049 u51 51) u60 60),Z1032,Z1032⟩,⟨Z1977,(R (R Z5796 u50 50) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6814,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4454 u96 96),Z7602,(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5419 u36 36) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6080,Z2196,Z2196⟩,⟨Z3372,Z6931,Z3372,Z3372⟩⟩,⟨⟨Z557,(R (R Z4739 u36 36) u76 76),Z7822,Z557⟩,⟨(R u63 Z1571 63),(R Z5538 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6364 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3615,Z7075,Z3615,Z3615⟩⟩,⟨⟨Z754,(R (R Z4884 u51 51) u76 76),Z754,Z754⟩,⟨Z1814,(R (R Z5648 u60 60) u96 96),Z1814,Z1814⟩,⟨Z2729,Z6656,Z2729,Z2729⟩,⟨Z3827,Z7243,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,Z7287,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R (R (R Z5693 u36 36) u50 50) u51 51),Z1871,Z1871⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6733,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4322 u36 36),Z7463,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1093,(R Z5231 u93 93),Z1093,Z1093⟩,⟨(R u71 Z2023 71),(R (R (R Z5855 u50 50) u51 51) u60 60),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6852,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4545 u60 60),(R Z7693 u28 28),(R u1 Z405 1)⟩,⟨Z1369,(R (R Z5445 u36 36) u107 107),Z1369,Z1369⟩,⟨(R (R Z2290 u76 76) u107 107),Z6172,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3427,(R Z6982 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4809 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5573 u50 50) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,(R Z6456 u28 28),Z2495,Z2495⟩,⟨Z3670,Z7141,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4014 u76 76) u107 107),Z7326,(R u65 Z33 65)⟩,⟨(R u90 Z895 90),(R Z4992 u36 36),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1923 u109 109),(R Z5736 u60 60),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2863,Z6760,Z2863,Z2863⟩⟩,⟨⟨Z297,(R (R Z4387 u93 93) u107 107),(R Z7512 u28 28),Z297⟩,⟨(R Z1124 u94 94),Z5258,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2081 u120 120),Z5956,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 Z3230 63),Z6890,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4607 u107 107),Z7724,(R u90 Z472 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5477 u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 Z2356 62),Z6244,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,Z7024,Z3470,Z3470⟩⟩,⟨⟨Z691,(R (R (R Z4832 u50 50) u76 76) u96 96),Z691,Z691⟩,⟨Z1741,(R (R Z5602 u50 50) u96 96),Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6516,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,Z7176,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4088 u107 107),Z7391,(R u65 Z65 65)⟩,⟨(R u20 Z971 20),(R (R Z5024 u51 51) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1960,(R Z5768 u50 50),Z1960,Z1960⟩,⟨(R u57 Z2937 57),Z6794,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4430 u96 96),Z7579,(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5283 u60 60) u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2164,Z6032,Z2164,Z2164⟩,⟨Z3325,Z6912,Z3325,Z3325⟩⟩,⟨⟨Z531,(R Z4666 u60 60),Z7775,Z531⟩,⟨(R u62 Z1520 62),(R (R Z5514 u93 93) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2404 63),(R Z6312 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3572,Z7055,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4863 u51 51) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R (R Z5625 u96 96) u109 109),Z1762,Z1762⟩,⟨Z2657,Z6588,Z2657,Z2657⟩,⟨Z3759,Z7211,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4216,Z7435,(R u20 Z158 20)⟩,⟨Z1046,(R Z5210 u36 36),Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6820,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4464 u60 60) u96 96),Z7627,(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R (R Z5423 u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6100,Z2207,Z2207⟩,⟨Z3378,Z6937,Z3378,Z3378⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4745 u50 50) u76 76),Z7850,(R Z569 u28 28)⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R Z5544 u93 93),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2463,Z6384,Z2463,Z2463⟩,⟨Z3619,Z7086,Z3619,Z3619⟩⟩,⟨⟨Z772,(R (R Z4894 u51 51) u76 76),Z772,Z772⟩,⟨Z1845,(R (R Z5663 u36 36) u107 107),Z1845,Z1845⟩,⟨(R Z2741 u61 61),Z6680,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3854,(R Z7248 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3983 u76 76),Z7295,(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R (R Z4971 u93 93) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1885,(R (R (R Z5700 u36 36) u51 51) u60 60),Z1885,Z1885⟩,⟨(R u126 Z2806 126),(R Z6738 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z268,(R Z4339 u109 109),Z7473,Z268⟩,⟨Z1102,(R Z5237 u96 96),Z1102,Z1102⟩,⟨(R u56 Z2050 56),Z5878,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 Z3192 62),Z6858,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4562,Z7698,(R u65 Z422 65)⟩,⟨Z1375,(R Z5456 u109 109),Z1375,Z1375⟩,⟨Z2304,Z6188,Z2304,Z2304⟩,⟨Z3441,Z6987,Z3441,Z3441⟩⟩,⟨⟨Z656,(R (R Z4816 u76 76) u93 93),Z656,Z656⟩,⟨(R u65 Z1698 65),(R (R Z5582 u60 60) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2500,Z6472,Z2500,Z2500⟩,⟨Z3689,Z7147,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4027 u50 50) u76 76),Z7338,(R u1 Z37 1)⟩,⟨(R u90 Z908 90),(R (R Z4997 u36 36) u51 51),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1927,(R Z5748 u60 60),Z1927,Z1927⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z6769 u28 28),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4393 u93 93),Z7532,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5262 u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5972,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6894,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z484,(R Z4624 u109 109),(R Z7736 u28 28),Z484⟩,⟨Z1458,(R Z5484 u109 109),Z1458,Z1458⟩,⟨(R u62 Z2364 62),Z6260,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3500,Z7031,Z3500,Z3500⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4838 u36 36) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1749,(R (R Z5609 u96 96) u109 109),Z1749,Z1749⟩,⟨Z2556,Z6532,Z2556,Z2556⟩,⟨Z3729,Z7185,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4103 u51 51),Z7402,(R u65 Z69 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5031 u51 51) u109 109),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1966,(R (R Z5774 u50 50) u51 51),Z1966,Z1966⟩,⟨(R u57 Z2945 57),Z6801,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4436 u96 96) u107 107),(R Z7590 u28 28),(R u71 Z331 71)⟩,⟨(R u20 Z1199 20),(R Z5288 u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2177,Z6048,Z2177,Z2177⟩,⟨Z3333,Z6921,Z3333,Z3333⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4680 u50 50),Z7782,(R (R Z544 u76 76) u107 107)⟩,⟨Z1556,(R (R (R Z5519 u60 60) u93 93) u96 96),Z1556,Z1556⟩,⟨(R u63 Z2418 63),Z6328,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3593,Z7059,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4871 u51 51) u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u36 36),(R (R (R Z5630 u60 60) u96 96) u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2661 u116 116),Z6604,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3764,Z7222,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4227,Z7439,(R Z190 u84 84)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5215,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1995 7),(R (R Z5817 u50 50) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6830,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4478 u36 36) u107 107),Z7637,(R u71 Z364 71)⟩,⟨(R u90 Z1322 90),(R Z5427 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2243,Z6116,Z2243,Z2243⟩,⟨Z3385,Z6942,Z3385,Z3385⟩⟩,⟨⟨Z606,(R (R Z4771 u76 76) u96 96),Z606,Z606⟩,⟨Z1614,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1614,Z1614⟩,⟨(R Z2480 u64 64),Z6408,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3635,Z7103,Z3635,Z3635⟩⟩,⟨⟨Z780,(R Z4924 u96 96),Z780,Z780⟩,⟨Z1851,(R (R Z5667 u36 36) u51 51),Z1851,Z1851⟩,⟨Z2755,Z6708,Z2755,Z2755⟩,⟨Z3873,Z7258,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40701 ok40701)
