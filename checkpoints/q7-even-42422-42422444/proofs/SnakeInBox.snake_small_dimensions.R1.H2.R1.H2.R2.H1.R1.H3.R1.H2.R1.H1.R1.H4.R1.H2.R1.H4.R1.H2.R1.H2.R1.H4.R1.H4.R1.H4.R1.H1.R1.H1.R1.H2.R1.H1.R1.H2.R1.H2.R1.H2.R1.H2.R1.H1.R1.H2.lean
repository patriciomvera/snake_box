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
private def s20839 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136354878160924) (lf 90117) (lf 90117)) (node (lf 1062944631225090188) (lf 1053967672163516512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6241869909) (lf 7010555462912068419604) (lf 6241869909) (lf 6241869909)) (lf 3490125)) (node (node (lf 112161729912964) (lf 126456051482678) (lf 112161729912964) (lf 112161729912964)) (node (lf 35738356244535) (lf 137999044821018) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941383) (lf 6494001599448057430048) (lf 135805726941383) (lf 135805726941383)) (lf 13421969419)) (node (node (lf 48929945346057) (lf 1053965465221333050) (lf 48929945346057) (lf 48929945346057)) (node (lf 119310502125765) (lf 5534653800828964536328) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056371) (lf 7969849220534656024624) (lf 2056371) (lf 2056371)) (lf 128649974726667)) (node (node (lf 6644129827) (lf 16644636762) (lf 6644129827) (lf 6644129827)) (node (lf 6510223437) (lf 7674728314962298044424) (lf 6510223437) (lf 6510223437)) (lf 3293455) (lf 16643702808))) (node (node (node (lf 872488965) (lf 126455380394028) (lf 872488965) (lf 872488965)) (node (lf 4362477585) (lf 1130500272620437512) (lf 4362477585) (lf 4362477585)) (node (lf 6510338139) (lf 6272631657866327261206) (lf 6510338139) (lf 6510338139)) (lf 3227993)) (node (node (lf 5435957257) (lf 1035940076695683126) (lf 5435957257) (lf 5435957257)) (node (lf 5570650179) (lf 1130500274633703462) (lf 5570650179) (lf 5570650179)) (node (lf 9224444023324234498250) (lf 972878685319921696) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 94561892663307)) (node (node (lf 1269906) (lf 112155958018112) (lf 1269906) (lf 1269906)) (node (lf 58829979639883) (lf 7010429355525432049672) (lf 58829979639883) (lf 58829979639883)) (node (lf 140754200477912) (lf 8781587032269226901566) (lf 140754200477912) (lf 140754200477912)) (lf 94562295316504)) (node (node (lf 125905692565637) (lf 1008918473160212556) (lf 125905692565637) (lf 125905692565637)) (node (lf 116562394103954) (lf 7674521151578461880332) (lf 116562394103954) (lf 116562394103954)) (lf 3391773) (lf 7527046286976412385308))) (node (node (node (lf 11074183301) (lf 7822338316140471222316) (lf 11074183301) (lf 11074183301)) (node (lf 11946721428) (lf 1130514566540247052) (lf 11946721428) (lf 11946721428)) (node (lf 123709890961617) (lf 7969849206241004863510) (lf 123709890961617) (lf 123709890961617)) (lf 3359083)) (node (node (lf 10403111059) (lf 1026943872557383734) (lf 10403111059) (lf 10403111059)) (node (lf 1459212463857246212) (lf 1130534359763107882) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1067481769849749676) (lf 855774095462613028) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 6040272907)) (node (node (lf 990879889489084556) (lf 16643702848) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 42336231399437) (lf 828750301493461000) (lf 42336231399437) (lf 42336231399437)) (lf 140754267504860) (lf 5771837464)) (node (node (lf 401417) (lf 126458065010772) (lf 401417) (lf 401417)) (node (lf 990910679573102740) (lf 828755799320117260) (lf 990910679573102740) (lf 990910679573102740)) (lf 3522861) (lf 125354795073564))) (node (node (node (lf 106507) (lf 1008900880974168108) (lf 106507) (lf 106507)) (node (lf 16644513974) (lf 1130494776001740822) (lf 16644513974) (lf 16644513974)) (node (lf 15369789603) (lf 828759098794573850) (lf 15369789603) (lf 15369789603)) (lf 3391869)) (node (node (lf 14295408773) (lf 16644636730) (lf 14295408773) (lf 14295408773)) (node (lf 7822338331541218279556) (lf 1130512370872401982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974965) (lf 8781505954281794551846) (lf 974965) (lf 974965)) (lf 15436677131)) (node (node (lf 35736342732817) (lf 954875284611039308) (lf 35736342732817) (lf 35736342732817)) (node (lf 8117504253868195217548) (lf 747672311242735624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3482023) (lf 13422477336)) (node (node (lf 90673421238059478307651620) (lf 136354475016278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1549291054346977304) (lf 6051207677487115059220) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3547567) (lf 1117009266290098204)))) (node (node (node (node (lf 548875) (lf 900819992575393836) (lf 548875) (lf 548875)) (node (lf 1564849) (lf 136355147202666) (lf 1564849) (lf 1564849)) (node (lf 6510321741) (lf 7969849205141493235732) (lf 6510321741) (lf 6510321741)) (lf 3342673)) (node (node (lf 253969) (lf 918834384642506806) (lf 253969) (lf 253969)) (node (lf 4228341791) (lf 1130500274231050272) (lf 4228341791) (lf 4228341791)) (node (lf 1108012517094375590) (lf 7453250305681208459296) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 15435235339)) (node (node (lf 48930482233353) (lf 16644882490) (lf 48930482233353) (lf 48930482233353)) (node (lf 119310502125705) (lf 6493884492663606050824) (lf 119310502125705) (lf 119310502125705)) (node (lf 1126035161941164210) (lf 891809489551409200) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 128658162139147)) (node (node (lf 15235063971) (lf 15436906696) (lf 15235063971) (lf 15235063971)) (node (lf 123159329734856) (lf 6051198665889813790732) (lf 123159329734856) (lf 123159329734856)) (lf 3227925) (lf 16643735576))) (node (node (node (lf 1409392645) (lf 918828887084367916) (lf 1409392645) (lf 1409392645)) (node (lf 3959840803) (lf 1130517864806744072) (lf 3959840803) (lf 3959840803)) (node (lf 6376054863) (lf 828753600967917590) (lf 6376054863) (lf 6376054863)) (lf 3391835)) (node (node (lf 1204243) (lf 8265096208204882935862) (lf 1204243) (lf 1204243)) (node (lf 14161584323) (lf 1130514568285077542) (lf 14161584323) (lf 14161584323)) (node (lf 893035) (lf 855771896439357472) (lf 893035) (lf 893035)) (lf 94563771711499)) (node (node (lf 15944730714125) (lf 116554004594752) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385855918090) (lf 6051207670890045292552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140754200232120) (lf 125355868651544)) (node (node (lf 127005875298467) (lf 126459139686476) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400632852) (lf 6272586616372495335436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178785) (lf 819740897981153308))) (node (node (node (lf 188423) (lf 1026932876769853484) (lf 188423) (lf 188423)) (node (lf 11437512784544503578646) (lf 1130485979774369812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622460577) (lf 891795195900248086) (lf 123709622460577) (lf 123709622460577)) (lf 3539307)) (node (node (lf 7748434236364146507923) (lf 13422297146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840311491) (lf 1130507971886301232) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960527) (lf 828759099599880230) (lf 7449960527) (lf 7449960527)) (lf 13422297099)) (node (node (lf 2214846487) (lf 128649974726720) (lf 2214846487) (lf 2214846487)) (node (lf 100344827939107644646129676) (lf 720650713478463496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449862207) (lf 128649974464536)) (node (node (lf 10994736873683535806474) (lf 1035951073825390676) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 48934106488855) (lf 8781415867995595816972) (lf 48934106488855) (lf 48934106488855)) (lf 3391803) (lf 954873082634993692))) (node (node (node (lf 1155085) (lf 136350985306156) (lf 1155085) (lf 1155085)) (node (lf 32439015923739) (lf 1130514567211335702) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772442819) (lf 909828290133966874) (lf 15772442819) (lf 15772442819)) (lf 3506557)) (node (node (lf 84023517438318590189256710) (lf 116554273030202) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8412670172896167501956) (lf 1071961172771455038) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 7305766430581369323562) (lf 974947) (lf 974947)) (lf 136353132675079)) (node (node (lf 87045020344130017658339344) (lf 116561655021652) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8707854109071898083468) (lf 828759097586614280) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3227913) (lf 15436677144)) (node (node (lf 97318390292645) (lf 16644882518) (lf 97318390292645) (lf 97318390292645)) (node (lf 136903762026697) (lf 7969669061156398088212) (lf 136903762026697) (lf 136903762026697)) (lf 3260741) (lf 126454306881564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920782141767724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958059) (lf 1130480481410842632) (lf 1958059) (lf 1958059)) (node (lf 6241755165) (lf 7674755343157132083220) (lf 6241755165) (lf 6241755165)) (lf 3473749)) (node (node (lf 647199) (lf 125356539904054) (lf 647199) (lf 647199)) (node (lf 1441187619047702560) (lf 1130534359092019232) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 61030076604459) (lf 7231916398394055458848) (lf 61030076604459) (lf 61030076604459)) (lf 85766202163211)) (node (node (lf 50031738724379) (lf 13422477376) (lf 50031738724379) (lf 50031738724379)) (node (lf 119311039013001) (lf 7969624018563054534664) (lf 119311039013001) (lf 119311039013001)) (node (lf 974903) (lf 936853188446388286) (lf 974903) (lf 974903)) (lf 85766202163224)) (node (node (lf 15235113123) (lf 16644882632) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 3211543) (lf 15436906520))) (node (node (node (lf 4630814725) (lf 1008900880973955116) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 1130488178260787212) (lf 1466515) (lf 1466515)) (node (lf 53332690018385) (lf 765694406333644822) (lf 53332690018385) (lf 53332690018385)) (lf 3539291)) (node (node (lf 3422740499) (lf 1008906378532274230) (lf 3422740499) (lf 3422740499)) (node (lf 15235342531) (lf 1130500274902138922) (lf 15235342531) (lf 15235342531)) (node (lf 892973) (lf 828753601907441700) (lf 892973) (lf 892973)) (lf 126455380279307)) (node (node (lf 88521223397525) (lf 126458064961600) (lf 88521223397525) (lf 88521223397525)) (node (lf 128656552321218) (lf 7010438362724686807048) (lf 128656552321218) (lf 128656552321218)) (lf 761917) (lf 109963377033240)) (node (node (lf 2617548809) (lf 116554273046612) (lf 2617548809) (lf 2617548809)) (node (lf 117112149942421) (lf 8781343810401557757964) (lf 117112149942421) (lf 117112149942421)) (lf 3326241) (lf 85766202408988))) (node (node (node (lf 1677860873) (lf 954857685043019820) (lf 1677860873) (lf 1677860873)) (node (lf 105015777091735) (lf 1130496974890811412) (lf 105015777091735) (lf 105015777091735)) (node (lf 1013430876934635680) (lf 1071939182069006358) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457393)) (node (node (lf 83418980732527781374738436) (lf 6040322106) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125908377215173) (lf 1130517867491098672) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976913) (lf 882806693175001126) (lf 7449976913) (lf 7449976913)) (lf 6040322055)) (node (node (lf 4228112411) (lf 1053965465221333056) (lf 4228112411) (lf 4228112411)) (node (lf 112713566560397) (lf 828752500516749320) (lf 112713566560397) (lf 112713566560397)) (lf 210014103650366) (lf 5771886616)) (node (node (lf 129204227498147) (lf 136354744402004) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038389123694614) (lf 909828289194442764) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3522875) (lf 126457260245020))) (node (node (node (lf 81000833945388945089052676) (lf 100059853570102) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11584825526706189451290) (lf 1130493676758532122) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 130307497435301) (lf 8781587012478017601562) (lf 130307497435301) (lf 130307497435301)) (lf 3408255)) (node (node (lf 12215050386) (lf 15301525562) (lf 12215050386) (lf 12215050386)) (node (lf 1468220762288046086) (lf 1130534361642156102) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 679987) (lf 8781505956480817807402) (lf 679987) (lf 679987)) (lf 126458064961547)) (node (node (lf 1319068) (lf 126458065911892) (lf 1319068) (lf 1319068)) (node (lf 7449747535) (lf 8781442887394336833544) (lf 7449747535) (lf 7449747535)) (lf 3195149) (lf 125358016397336)) (node (node (lf 130303739125901) (lf 1053965465221333082) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033349713947) (lf 7010483405318030360596) (lf 50033349713947) (lf 50033349713947)) (lf 3227975) (lf 126454306914332)))) (node (node (node (node (lf 1335443) (lf 954857684640153644) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 1130491476527284232) (lf 1450033) (lf 1450033)) (node (lf 14832804045) (lf 6493974572352735019030) (lf 14832804045) (lf 14832804045)) (lf 3408215)) (node (node (lf 3288473613) (lf 109963377295414) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 1130507971080994852) (lf 4765294659) (lf 4765294659)) (node (lf 13355929156955920744490) (lf 7969786161343779700768) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 126454306406411)) (node (node (lf 85232590957989897410068490) (lf 15436677184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 972891882211819656) (lf 6051198663690790535176) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577781943) (lf 7969885257028256448574) (lf 16577781943) (lf 16577781943)) (lf 125354794778648)) (node (node (lf 125905692565667) (lf 1035944476218654796) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839151171) (lf 6272568601973985820684) (lf 5839151171) (lf 5839151171)) (lf 3522841) (lf 16644882456))) (node (node (node (lf 13221568645) (lf 109962706206764) (lf 13221568645) (lf 13221568645)) (node (lf 12416606357) (lf 1130496974353940492) (lf 12416606357) (lf 12416606357)) (node (lf 12986944728738600517712) (lf 792716004097916950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408225)) (node (node (lf 10134659219) (lf 125356540117046) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 1130514568553513002) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 7010555471708161441828) (lf 15906726061) (lf 15906726061)) (lf 100061598367755)) (node (node (lf 88521223348365) (lf 123151745466432) (lf 88521223348365) (lf 88521223348365)) (node (lf 1679437) (lf 6051252706886319079432) (lf 1679437) (lf 1679437)) (lf 2056413) (lf 4295442456)) (node (node (lf 319497) (lf 1053958868151484500) (lf 319497) (lf 319497)) (node (lf 990910679573217476) (lf 7010501415318493364236) (lf 990910679573217476) (lf 990910679573217476)) (lf 3375405) (lf 136349911302172))) (node (node (node (lf 13422895236) (lf 94564040491052) (lf 13422895236) (lf 13422895236)) (node (lf 9076653869361651925142) (lf 81371712962580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9445746396616225063072) (lf 6494019610548032061466) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3449251)) (node (node (lf 14295408787) (lf 128649974513722) (lf 14295408787) (lf 14295408787)) (node (lf 117111747289221) (lf 138001461477438) (lf 117111747289221) (lf 117111747289221)) (node (lf 893009) (lf 972878685722574886) (lf 893009) (lf 893009)) (lf 15435563019)) (node (node (lf 6375858207) (lf 16644866112) (lf 6375858207) (lf 6375858207)) (node (lf 114912724033677) (lf 6494001586253917896712) (lf 114912724033677) (lf 114912724033677)) (lf 3195139) (lf 15435563032)) (node (node (lf 26941055131661) (lf 15435776086) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348761) (lf 8781559983183671934988) (lf 53332287348761) (lf 53332287348761)) (lf 3440961) (lf 1117004868243521564))) (node (node (node (lf 112711552835717) (lf 100061329965110) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575917) (lf 138001058578458) (lf 4362575917) (lf 4362575917)) (node (lf 1062975421309026468) (lf 7010501426313609642016) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 94560952975371)) (node (node (lf 13745439023113) (lf 128649974726714) (lf 13745439023113) (lf 13745439023113)) (node (lf 13423403202) (lf 138002668699728) (lf 13423403202) (lf 13423403202)) (node (lf 2023635) (lf 1071957878195994672) (lf 2023635) (lf 2023635)) (lf 16643702795)) (node (node (lf 15033704604) (lf 15436677206) (lf 15033704604) (lf 15033704604)) (node (lf 6375989319) (lf 7969849198544423469064) (lf 6375989319) (lf 6375989319)) (lf 3162383) (lf 6040502296)) (node (node (lf 130303739076749) (lf 128658296356954) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765561280206010400794) (lf 828753600833699860) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195211) (lf 1035951070067294236))))) (node (node (node (node (node (lf 548869) (lf 1117021360918183964) (lf 548869) (lf 548869)) (node (lf 1062946280693858444) (lf 136354878718048) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241869901) (lf 7969786154746709934100) (lf 6241869901) (lf 6241869901)) (lf 3178833)) (node (node (lf 112161730035853) (lf 1053942375476838454) (lf 112161730035853) (lf 112161730035853)) (node (lf 4362592315) (lf 1130534358689366042) (lf 4362592315) (lf 4362592315)) (node (lf 135805189808295) (lf 828753601639006240) (lf 135805189808295) (lf 135805189808295)) (lf 112155286503435)) (node (node (lf 18143619751945) (lf 136354475016250) (lf 18143619751945) (lf 18143619751945)) (node (lf 110514274869385) (lf 6051162634893771505672) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 855780692532379696) (lf 1859795) (lf 1859795)) (lf 16643735563)) (node (node (lf 11208532131) (lf 125359359590496) (lf 11208532131) (lf 11208532131)) (node (lf 6510223377) (lf 7674755336560062316552) (lf 6510223377) (lf 6510223377)) (lf 3326223) (lf 123151745499160))) (node (node (node (lf 1409359877) (lf 1053936877918699564) (lf 1409359877) (lf 1409359877)) (node (lf 532529) (lf 138001058430984) (lf 532529) (lf 532529)) (node (lf 6510338135) (lf 6493992586751244533782) (lf 6510338135) (lf 6510338135)) (lf 3277145)) (node (node (lf 3288604689) (lf 1117004869988352054) (lf 3288604689) (lf 3288604689)) (node (lf 6644392003) (lf 138001058676774) (lf 6644392003) (lf 6644392003)) (node (lf 9224444023324234498218) (lf 101165807943712) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 94562295316491)) (node (node (lf 1286173) (lf 125358016397376) (lf 1286173) (lf 1286173)) (node (lf 58829979607107) (lf 7969660047360073564168) (lf 58829979607107) (lf 58829979607107)) (node (lf 140754200477880) (lf 972881979425620030) (lf 140754200477880) (lf 140754200477880)) (lf 109962705862680)) (node (node (lf 15369281669) (lf 136353132789836) (lf 15369281669) (lf 15369281669)) (node (lf 1744981) (lf 7969669056758351577100) (lf 1744981) (lf 1744981)) (lf 3440925) (lf 7822194192156302082076))) (node (node (node (lf 13221666949) (lf 918828887755554860) (lf 13221666949) (lf 13221666949)) (node (lf 12349374612) (lf 76973666451468) (lf 12349374612) (lf 12349374612)) (node (lf 123709890961569) (lf 855766398881218582) (lf 123709890961569) (lf 123709890961569)) (lf 3391851)) (node (node (lf 14161207443) (lf 1117015865104793654) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853827) (lf 101166881873968) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 8781505953182282924068) (lf 1957999) (lf 1957999)) (lf 15435513867)) (node (node (lf 990878240020267148) (lf 123151745499200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388872717) (lf 7010483398720960593928) (lf 44535388872717) (lf 44535388872717)) (lf 7986864223) (lf 6040272920)) (node (node (lf 1400875) (lf 1053958868151517268) (lf 1400875) (lf 1400875)) (node (lf 48934106587207) (lf 7010528436916257636364) (lf 48934106587207) (lf 48934106587207)) (lf 3359031) (lf 126454306701340))) (node (node (node (lf 221195) (lf 125355869028396) (lf 221195) (lf 221195)) (node (lf 33539064422427) (lf 1130496975025029142) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772475619) (lf 7010555466210603302938) (lf 15772475619) (lf 15772475619)) (lf 3416479)) (node (node (lf 954848892909928580) (lf 112156226453562) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412634141899923931268) (lf 1130514569895690302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 958563) (lf 828759099868315690) (lf 958563) (lf 958563)) (lf 112156226453515)) (node (node (lf 53328528777233) (lf 125358017413196) (lf 53328528777233) (lf 53328528777233)) (node (lf 8707800064226900869260) (lf 8781397851398063046664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3383707) (lf 13422510104)) (node (node (lf 90673421238059478307651596) (lf 15436906582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1549291054346960920) (lf 6493929535256949604372) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3178821) (lf 85767947468828)))) (node (node (node (node (lf 286739) (lf 7527091331768779194412) (lf 286739) (lf 286739)) (node (lf 1958065) (lf 137997837049864) (lf 1958065) (lf 1958065)) (node (lf 6510321693) (lf 855765299369590804) (lf 6510321693) (lf 6510321693)) (lf 3375445)) (node (node (lf 647185) (lf 954863182198341686) (lf 647185) (lf 647185)) (node (lf 1564854) (lf 1130507970812559392) (lf 1564854) (lf 1564854)) (node (lf 9076870067985174806694) (lf 765699903891783712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 16643194891)) (node (node (lf 10330573015638421454868) (lf 136355146186810) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 119311039013061) (lf 7231754255613330292744) (lf 119311039013061) (lf 119311039013061)) (node (lf 958549) (lf 972874282844225584) (lf 958549) (lf 958549)) (lf 128658296356875)) (node (node (lf 12013854883) (lf 128658162909290) (lf 12013854883) (lf 12013854883)) (node (lf 14027423944) (lf 6124985642184786214924) (lf 14027423944) (lf 14027423944)) (lf 3277077) (lf 125359358738456))) (node (node (node (lf 4630618117) (lf 954857684640202796) (lf 4630618117) (lf 4630618117)) (node (lf 3959840787) (lf 137997836861448) (lf 3959840787) (lf 3959840787)) (node (lf 6376054815) (lf 7010510428015306260502) (lf 6376054815) (lf 6376054815)) (lf 3440987)) (node (node (lf 1543675923) (lf 1026937275487518774) (lf 1543675923) (lf 1543675923)) (node (lf 15235326147) (lf 1130517866820010022) (lf 15235326147) (lf 15235326147)) (node (lf 7315742797) (lf 8781587015776552484896) (lf 7315742797) (lf 7315742797)) (lf 94564040146955)) (node (node (lf 18143888187405) (lf 116554273030208) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385788735498) (lf 6124994647185017716744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056427) (lf 136350984929304)) (node (node (lf 15503646887) (lf 136354744336460) (lf 15503646887) (lf 15503646887)) (node (lf 102762974726246480931749908) (lf 6493947545257412608012) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211553) (lf 819740898383806492))) (node (node (node (lf 319495) (lf 1035940076024594476) (lf 319495) (lf 319495)) (node (lf 105015777091763) (lf 1130488178797658132) (lf 105015777091763) (lf 105015777091763)) (node (lf 141302345441441) (lf 7674755344256643710998) (lf 141302345441441) (lf 141302345441441)) (lf 3285391)) (node (node (lf 1220629) (lf 112155286831162) (lf 1220629) (lf 1220629)) (node (lf 125908377182403) (lf 1130511270421233712) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040943847) (lf 7010555472807673069606) (lf 16040943847) (lf 16040943847)) (lf 112155286831115)) (node (node (lf 4228128799) (lf 16643735616) (lf 4228128799) (lf 4228128799)) (node (lf 100344827939109294114897932) (lf 6125057697579801018376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 210014640652382) (lf 16643473432)) (node (node (lf 10994736881380184383498) (lf 8634085149367948017748) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 52232641372183) (lf 7010555458514021908492) (lf 52232641372183) (lf 52232641372183)) (lf 3440955) (lf 109961632464924))) (node (node (node (lf 42333143932933) (lf 1026943871886295084) (lf 42333143932933) (lf 42333143932933)) (node (lf 11584834534455804051498) (lf 137998776385558) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15772442787) (lf 855768597904474138) (lf 15772442787) (lf 15772442787)) (lf 3539325)) (node (node (lf 84023517546408279781031942) (lf 1008922871206674490) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1630279) (lf 1130534361105285182) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 7453340383171314171946) (lf 974931) (lf 974931)) (lf 136353132675083)) (node (node (lf 87046200935750735069642768) (lf 116561655054420) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436465227) (lf 7010555456314998652936) (lf 5436465227) (lf 5436465227)) (lf 3260681) (lf 128656283090968)) (node (node (lf 130304007577771) (lf 136355146186838) (lf 130304007577771) (lf 130304007577771)) (node (lf 136904298930377) (lf 675621314274443284) (lf 136904298930377) (lf 136904298930377)) (lf 3342661) (lf 136349911531548)))) (node (node (node (node (lf 1204357) (lf 1116992774689177644) (lf 1204357) (lf 1204357)) (node (lf 1564839) (lf 1130484879457419272) (lf 1564839) (lf 1564839)) (node (lf 15101305045) (lf 1071938082557378580) (lf 15101305045) (lf 15101305045)) (lf 3490133)) (node (node (lf 9961593097067841011718) (lf 126456051531830) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1441187619047604256) (lf 1130494776941264932) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 58830516477995) (lf 7305703374689027883040) (lf 58830516477995) (lf 58830516477995)) (lf 85767678558219)) (node (node (lf 85231410240267290920763402) (lf 13422510144) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7969930299079227113608) (lf 8781280757807751200776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986667575) (lf 972881985465417790) (lf 7986667575) (lf 7986667575)) (lf 109961631989784)) (node (node (lf 8338730055520019054755) (lf 136355146956906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839167571) (lf 7453151215494289850380) (lf 5839167571) (lf 5839167571)) (lf 3227927) (lf 128658162139160))) (node (node (node (lf 9463472261) (lf 125355868815404) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 1130491476795719692) (lf 12282388643) (lf 12282388643)) (node (lf 53332690018337) (lf 7010555464011580047382) (lf 53332690018337) (lf 53332690018337)) (lf 3277151)) (node (node (lf 3422773267) (lf 126456051712054) (lf 3422773267) (lf 3422773267)) (node (lf 14161633475) (lf 1130507971483648042) (lf 14161633475) (lf 14161633475)) (node (lf 7315497005) (lf 8781397866791225835556) (lf 7315497005) (lf 7315497005)) (lf 100059450884107)) (node (node (lf 88521223397517) (lf 1053958868151468096) (lf 88521223397517) (lf 88521223397517)) (node (lf 15705145547) (lf 7969669054559328321544) (lf 15705145547) (lf 15705145547)) (lf 1711431637323710524) (lf 954863182198259736)) (node (node (lf 319525) (lf 1008922871206690900) (lf 319525) (lf 319525)) (node (lf 121510599237829) (lf 6493974566855176880140) (lf 121510599237829) (lf 121510599237829)) (lf 3162411) (lf 109961632235548))) (node (node (node (lf 9739988966106397196292) (lf 8265096202707324796972) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101717107859607) (lf 1130500273425743892) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214430691488) (lf 6051252716781923729434) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3482023)) (node (node (lf 10182981044251920580612) (lf 123151745286202) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111478853765) (lf 1130522265537675312) (lf 117111478853765) (lf 117111478853765)) (node (lf 909393) (lf 891813892429758502) (lf 909393) (lf 909393)) (lf 6040322059)) (node (node (lf 6375596059) (lf 136354475016256) (lf 6375596059) (lf 6375596059)) (node (lf 121509793849485) (lf 7010501413119470108680) (lf 121509793849485) (lf 121509793849485)) (lf 17249018081) (lf 6040322072)) (node (node (lf 128654404575394) (lf 136354878619732) (lf 128654404575394) (lf 128654404575394)) (node (lf 1777753) (lf 7231979437793722482700) (lf 1777753) (lf 1777753)) (lf 3350935) (lf 1053952274437324828))) (node (node (node (lf 81000834017446539126980612) (lf 109963377066038) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362575931) (lf 1130494776270176282) (lf 4362575931) (lf 4362575931)) (node (lf 129757741859012) (lf 1071941381092261914) (lf 129757741859012) (lf 129757741859012)) (lf 3441023)) (node (node (lf 1491095) (lf 15435743290) (lf 1491095) (lf 1491095)) (node (lf 1468220762757849094) (lf 138002266046538) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 13651122103079349665842) (lf 7453367404769078444074) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 123151745466379)) (node (node (lf 15033704604) (lf 13422510166) (lf 15033704604) (lf 15033704604)) (node (lf 5302214727) (lf 855785093397463048) (lf 5302214727) (lf 5302214727)) (lf 3244301) (lf 136353132675096)) (node (node (lf 97318390243469) (lf 136354475016282) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765570287955625001034) (lf 7969714097152671875092) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260743) (lf 1053928081825939484)))) (node (node (node (node (lf 1597587) (lf 94563771826220) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 1130493675550572552) (lf 4362477613) (lf 4362477613)) (node (lf 14832803997) (lf 828750302432985110) (lf 14832803997) (lf 14832803997)) (lf 3424599)) (node (node (lf 5435957261) (lf 126457260458038) (lf 5435957261) (lf 5435957261)) (node (lf 5033730115) (lf 1130514568150859812) (lf 5033730115) (lf 5033730115)) (node (lf 130307900137643) (lf 792721501656055840) (lf 130307900137643) (lf 130307900137643)) (lf 136349911056395)) (node (node (lf 10470252690) (lf 128656283091008) (lf 10470252690) (lf 10470252690)) (node (lf 972891882211803272) (lf 6124985639985762959368) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 141303956299961) (lf 891817186132803646) (lf 141303956299961) (lf 141303956299961)) (lf 126454306406424)) (node (node (lf 15369281699) (lf 1117009269511323724) (lf 15369281699) (lf 15369281699)) (node (lf 5839151123) (lf 6493929530858903093260) (lf 5839151123) (lf 5839151123)) (lf 3195163) (lf 136355146186776))) (node (node (node (lf 10000375941) (lf 125357748748332) (lf 10000375941) (lf 10000375941)) (node (lf 12416491669) (lf 792710508083281932) (lf 12416491669) (lf 12416491669)) (node (lf 12986944728738600517664) (lf 855785094336987158) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490145)) (node (node (lf 10403094675) (lf 126456051744822) (lf 10403094675) (lf 10403094675)) (node (lf 11953868503918561476612) (lf 1130517867088445482) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676941) (lf 855785095276511268) (lf 15906676941) (lf 15906676941)) (lf 1008906378532012043)) (node (node (lf 121506840682637) (lf 15301525568) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535388921925) (lf 6125039683181291503624) (lf 44535388921925) (lf 44535388921925)) (lf 2105581) (lf 13422247960)) (node (node (lf 3288637449) (lf 136353669627988) (lf 3288637449) (lf 3288637449)) (node (lf 990910679573217428) (lf 7453223273088327909388) (lf 990910679573217428) (lf 990910679573217428)) (lf 3391789) (lf 109961632284700))) (node (node (node (lf 13422895236) (lf 125355868995628) (lf 13422895236) (lf 13422895236)) (node (lf 9076626847213796245654) (lf 1130534358286712852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 7453250302382673575962) (lf 15504023779) (lf 15504023779)) (lf 3187075)) (node (node (lf 10537312389) (lf 16643522618) (lf 10537312389) (lf 10537312389)) (node (lf 125907840311429) (lf 16845832286) (lf 125907840311429) (lf 125907840311429)) (node (lf 892977) (lf 101166210596902) (lf 892977) (lf 892977)) (lf 16643522571)) (node (node (lf 1318945) (lf 128658296356928) (lf 1318945) (lf 1318945)) (node (lf 130306155323533) (lf 828753600028393480) (lf 130306155323533) (lf 130306155323533)) (lf 3252619) (lf 128649974513688)) (node (node (lf 24741897609229) (lf 16643735638) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332377) (lf 936825694615896076) (lf 53332287332377) (lf 53332287332377)) (lf 3473729) (lf 954848888949997596))) (node (node (node (lf 112711552966797) (lf 100061598400566) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362575901) (lf 1130507970409906202) (lf 4362575901) (lf 4362575901)) (node (lf 129757741613220) (lf 7453223284083444187168) (lf 129757741613220) (lf 129757741613220)) (lf 100059182202891)) (node (node (lf 48929945346069) (lf 16643735610) (lf 48929945346069) (lf 48929945346069)) (node (lf 126457260597442) (lf 1130534362313244752) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023603) (lf 7231979457584931782704) (lf 2023603) (lf 2023603)) (lf 123151745499147)) (node (node (lf 1335331) (lf 128656283091030) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 855758702299824136) (lf 7449731143) (lf 7449731143)) (lf 3211535) (lf 123151745466392)) (node (node (lf 792728653582860428) (lf 16644882522) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765570287405265141786) (lf 7010510426915794632724) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3342667) (lf 1117015863359963164))))) (node (node (node (node (node (lf 155655) (lf 819749694074175532) (lf 155655) (lf 155655)) (node (lf 1450155) (lf 16644882660) (lf 1450155) (lf 1450155)) (node (lf 6241869853) (lf 855785094202769428) (lf 6241869853) (lf 6241869853)) (lf 3211601)) (node (node (lf 918828892453707908) (lf 136351656132662) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362592311) (lf 1130496975696117792) (lf 4362592311) (lf 4362592311)) (node (lf 1108016365720846534) (lf 7010510433512864399392) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 123151744958475)) (node (node (lf 48930482233365) (lf 16644866106) (lf 48930482233365) (lf 48930482233365)) (node (lf 119311039013063) (lf 6124949611188743929864) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859763) (lf 8781505959779352690736) (lf 1859763) (lf 1859763)) (lf 126458870366219)) (node (node (lf 11476967587) (lf 126458871218272) (lf 11476967587) (lf 11476967587)) (node (lf 12396644407632502292496) (lf 936823495592640520) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3424531) (lf 15301558296))) (node (node (node (lf 2483101701) (lf 136350985044012) (lf 2483101701) (lf 2483101701)) (node (lf 1450156) (lf 1130507969201946632) (lf 1450156) (lf 1450156)) (node (lf 6376087639) (lf 7010501420816051503126) (lf 6376087639) (lf 6376087639)) (lf 3342681)) (node (node (lf 5436088337) (lf 954863182332723254) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 1130507971215212582) (lf 13356277955) (lf 13356277955)) (node (lf 9224435015574619766954) (lf 7674701306558673305632) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 109962705862667)) (node (node (lf 18143888236565) (lf 126457528025152) (lf 18143888236565) (lf 18143888236565)) (node (lf 99739700883462732043010058) (lf 666607517949919240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153058410315055288) (lf 8781623061066245931070) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 918828887084204056)) (node (node (lf 1026915284114751620) (lf 1035951073288519756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972254741) (lf 6051225687487578062860) (lf 48933972254741) (lf 48933972254741)) (lf 3490077) (lf 774704903854850076))) (node (node (node (lf 13221798021) (lf 918828888023990316) (lf 13221798021) (lf 13221798021)) (node (lf 34638307581975) (lf 137998105296908) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709890896033) (lf 7453367393773962166294) (lf 123709890896033) (lf 123709890896033)) (lf 3457387)) (node (node (lf 12013756563) (lf 126459139506230) (lf 12013756563) (lf 12013756563)) (node (lf 125907571876035) (lf 138001058758704) (lf 125907571876035) (lf 125907571876035)) (node (lf 909419) (lf 972867685774458916) (lf 909419) (lf 909419)) (lf 16643473415)) (node (node (lf 990879889489035404) (lf 15301558336) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 100344827939109294114947140) (lf 7674566185375712411656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986864191) (lf 15301296152)) (node (node (lf 58827831877675) (lf 136353669660756) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775721031) (lf 7453250294686092181516) (lf 52232775721031) (lf 52232775721031)) (lf 3424567) (lf 136349911351324))) (node (node (node (lf 352267) (lf 126455380656172) (lf 352267) (lf 352267)) (node (lf 34638576115739) (lf 1130500273559961622) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007363) (lf 7674638252865355120666) (lf 15504007363) (lf 15504007363)) (lf 3441021)) (node (node (lf 47832447000599) (lf 136353132675130) (lf 47832447000599) (lf 47832447000599)) (node (lf 8412670170696942895236) (lf 1130517868430622782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 958547) (lf 7010555475006696325162) (lf 958547) (lf 958547)) (lf 1008918473160097803)) (node (node (lf 53330676293661) (lf 126457529040972) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854109071898132620) (lf 6494019600652427411464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3178761) (lf 123158724870168)) (node (node (lf 90673421238057828838834188) (lf 16644866134) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709622493385) (lf 828744804740546580) (lf 123709622493385) (lf 123709622493385)) (lf 3195205) (lf 1008892084881113116)))) (node (node (node (node (lf 548883) (lf 819749695953223724) (lf 548883) (lf 548883)) (node (lf 1400999) (lf 138001460928574) (lf 1400999) (lf 1400999)) (node (lf 6241820749) (lf 7453367392674450538516) (lf 6241820749) (lf 6241820749)) (lf 3391829)) (node (node (lf 90119) (lf 100061330014262) (lf 90119) (lf 90119)) (node (lf 35738356162593) (lf 87968782729248) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925227) (lf 828759099197227040) (lf 1925227) (lf 1925227)) (lf 819740897712504843)) (node (node (lf 10330573011789929414664) (lf 112163608428608) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 114912455598217) (lf 7453115184498247565320) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023543) (lf 882809992917844030) (lf 2023543) (lf 2023543)) (lf 16644882443)) (node (node (lf 15235080355) (lf 16644866248) (lf 15235080355) (lf 15235080355)) (node (lf 15034097868) (lf 6493920523659648335884) (lf 15034097868) (lf 15034097868)) (lf 3326229) (lf 126458870366232))) (node (node (node (lf 2483200005) (lf 94563771875372) (lf 2483200005) (lf 2483200005)) (node (lf 1499315) (lf 1130534357481406472) (lf 1499315) (lf 1499315)) (node (lf 105784551419033653416149022) (lf 7969741119849947774998) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473755)) (node (node (lf 1812111379) (lf 1035944474742259766) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 137999850127398) (lf 13624729795) (lf 13624729795)) (node (lf 7315742765) (lf 972865486751203360) (lf 7315742765) (lf 7315742765)) (lf 1008900880973791243)) (node (node (lf 85837127663781805736280076) (lf 1008922871206674496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129206375243971) (lf 6493929528659879837704) (lf 129206375243971) (lf 129206375243971)) (lf 893021) (lf 100059450884120)) (node (node (lf 126456052375714) (lf 136354878554188) (lf 126456052375714) (lf 126456052375714)) (node (lf 119311307530437) (lf 7010456379322219577356) (lf 119311307530437) (lf 119311307530437)) (lf 3244321) (lf 900819991501651996))) (node (node (node (lf 581639) (lf 8633995055385167888428) (lf 581639) (lf 581639)) (node (lf 101717107957927) (lf 1130491477332590612) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345375905) (lf 936831192174034966) (lf 141302345375905) (lf 141302345375905)) (lf 3375473)) (node (node (lf 46731190542357) (lf 116553870213178) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111747322053) (lf 1130512369932877872) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040935654) (lf 792724800190939174) (lf 16040935654) (lf 16040935654)) (lf 116553870213131)) (node (node (lf 6375612447) (lf 125359358738496) (lf 6375612447) (lf 6375612447)) (node (lf 114912724082885) (lf 6272631650169745866760) (lf 114912724082885) (lf 114912724082885)) (lf 210014640652350) (lf 13422297112)) (node (node (lf 10994736881380117200906) (lf 1117015867118059604) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 103367511432038939215151126) (lf 7453277316283856453644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473723) (lf 109961632497692))) (node (node (node (lf 42334217805837) (lf 136354878292012) (lf 42334217805837) (lf 42334217805837)) (node (lf 11584834534455804051482) (lf 1130534358420930582) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8634112179769926238370) (lf 891797394923503642) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359103)) (node (node (lf 12215050386) (lf 1053958868151468090) (lf 12215050386) (lf 12215050386)) (node (lf 12027664488512300269574) (lf 1130514570432561222) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974899) (lf 7969849217236121141290) (lf 974899) (lf 974899)) (lf 116554273030151)) (node (node (lf 87046201075363972919820304) (lf 1008922878186094676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436465223) (lf 7969786148149640167432) (lf 5436465223) (lf 5436465223)) (lf 3326217) (lf 16644636696)) (node (node (lf 95119232770189) (lf 125359358738522) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159866671304) (lf 7010456383720266088468) (lf 123159866671304) (lf 123159866671304)) (lf 3162439) (lf 1008892084881145884)))) (node (node (node (node (lf 1335429) (lf 94562295431212) (lf 1335429) (lf 1335429)) (node (lf 1958055) (lf 1130485978969063432) (lf 1958055) (lf 1958055)) (node (lf 15101305037) (lf 5903651740395191353366) (lf 15101305037) (lf 15101305037)) (lf 3539285)) (node (node (lf 1140957193) (lf 1053942375476887606) (lf 1140957193) (lf 1140957193)) (node (lf 1441187618913386528) (lf 1130496975964553252) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 13355938164705535475754) (lf 7453277327278972731424) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 85767946993675)) (node (node (lf 85232590831888008332066826) (lf 123158724870208) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 936859236700815496) (lf 5534689829625983565832) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712130791) (lf 104465953439806) (lf 16712130791) (lf 16712130791)) (lf 85767678558232)) (node (node (lf 1351717) (lf 954875277229064268) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 7674512144379207122956) (lf 6107603027) (lf 6107603027)) (lf 3277079) (lf 16644866072))) (node (node (node (lf 10000343173) (lf 136350985093164) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 1130493675819008012) (lf 12282388627) (lf 12282388627)) (node (lf 53332689952801) (lf 7305703369191469744150) (lf 53332689952801) (lf 53332689952801)) (lf 3318163)) (node (node (lf 5570256915) (lf 1053942375477067830) (lf 5570256915) (lf 5570256915)) (node (lf 15235375299) (lf 1130511270018580522) (lf 15235375299) (lf 15235375299)) (node (lf 15906726117) (lf 7010528450110397169700) (lf 15906726117) (lf 15906726117)) (lf 100059853537291)) (node (node (lf 86322065875085) (lf 136353669611584) (lf 86322065875085) (lf 86322065875085)) (node (lf 128656552321218) (lf 675614717204676616) (lf 128656552321218) (lf 128656552321218)) (lf 2105595) (lf 100061598367768)) (node (node (lf 3288653833) (lf 125358553350228) (lf 3288653833) (lf 3288653833)) (node (lf 119311307415701) (lf 7010483400919983849484) (lf 119311307415701) (lf 119311307415701)) (lf 3195179) (lf 85767947239452))) (node (node (node (lf 1122436) (lf 8634031084182186917932) (lf 1122436) (lf 1122436)) (node (lf 135802102669479) (lf 1130507970007253012) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214430625952) (lf 7010483408616565243930) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3359091)) (node (node (lf 10537312403) (lf 15301345338) (lf 10537312403) (lf 10537312403)) (node (lf 125907571875973) (lf 138000521216048) (lf 125907571875973) (lf 125907571875973)) (node (lf 909361) (lf 909828290939273254) (lf 909361) (lf 909361)) (lf 123151745286155)) (node (node (lf 4228112407) (lf 15436906560) (lf 4228112407) (lf 4228112407)) (node (lf 130305886871693) (lf 7969732104954111623176) (lf 130305886871693) (lf 130305886871693)) (lf 17249009888) (lf 123151745286168)) (node (node (lf 1417261) (lf 1117021364676280404) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 7453340366678639755276) (lf 53332287348821) (lf 53332287348821)) (lf 3375425) (lf 136352864895004))) (node (node (node (lf 95118293049477) (lf 918834384642457654) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094124077) (lf 1130496975293464602) (lf 4094124077) (lf 4094124077)) (node (lf 129757741858980) (lf 6125057710773940551712) (lf 129757741858980) (lf 129757741858980)) (lf 3506559)) (node (node (lf 12215050386) (lf 123151745499194) (lf 12215050386) (lf 12215050386)) (node (lf 12027664488512300269574) (lf 1130534361910591562) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2056439) (lf 7969903260431649685546) (lf 2056439) (lf 2056439)) (lf 15435743243)) (node (node (lf 15033704604) (lf 123158724870230) (lf 15033704604) (lf 15033704604)) (node (lf 6375989323) (lf 972878683709308936) (lf 6375989323) (lf 6375989323)) (lf 3260685) (lf 125358553333784)) (node (node (lf 130304007577765) (lf 15436906586) (lf 130304007577765) (lf 130304007577765)) (node (lf 12765570287955625000986) (lf 7010501419716539875348) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3342663) (lf 136349911564316)))) (node (node (node (node (lf 1597603) (lf 94564040261676) (lf 1597603) (lf 1597603)) (node (lf 401453) (lf 1130494775062216712) (lf 401453) (lf 401453)) (node (lf 14832738461) (lf 7010483406417541988374) (lf 14832738461) (lf 14832738461)) (lf 3490135)) (node (node (lf 2214731785) (lf 136352865108022) (lf 2214731785) (lf 2214731785)) (node (lf 5033746499) (lf 1130534359360454692) (lf 5033746499) (lf 5033746499)) (node (lf 131407411765419) (lf 8781442900588476366880) (lf 131407411765419) (lf 131407411765419)) (lf 819749693805658123)) (node (node (lf 1278107) (lf 16644636736) (lf 1278107) (lf 1278107)) (node (lf 1663051) (lf 6493920521460625080328) (lf 1663051) (lf 1663051)) (node (lf 136905775325369) (lf 7969930293024530235454) (lf 136905775325369) (lf 136905775325369)) (lf 136349911056408)) (node (node (lf 11611185285) (lf 126457528107084) (lf 11611185285) (lf 11611185285)) (node (lf 14295916739) (lf 7231799293808627335180) (lf 14295916739) (lf 14295916739)) (lf 3244315) (lf 774704901707366428))) (node (node (node (lf 11074117765) (lf 126457260376108) (lf 11074117765) (lf 11074117765)) (node (lf 12349489316) (lf 1130500272888872972) (lf 12349489316) (lf 12349489316)) (node (lf 12986944728738600452128) (lf 972878684648833046) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3514795)) (node (node (lf 12013707411) (lf 1053942375477100598) (lf 12013707411) (lf 12013707411)) (node (lf 1459208065340948484) (lf 1130522265135022122) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15906676909) (lf 7231979450987862016036) (lf 15906676909) (lf 15906676909)) (lf 4295442443)) (node (node (lf 720662262378037388) (lf 15435743296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535388921869) (lf 6272613635771236352008) (lf 44535388921869) (lf 44535388921869)) (lf 2105565) (lf 112155286781976)) (node (node (lf 401445) (lf 1008922871206723668) (lf 401445) (lf 401445)) (node (lf 972894631594852500) (lf 6494001588452941152268) (lf 972894631594852500) (lf 972894631594852500)) (lf 3457325) (lf 85767678853148))) (node (node (node (lf 1638537) (lf 126455380623404) (lf 1638537) (lf 1638537)) (node (lf 9076653868811560468630) (lf 1130488178931875862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772459235) (lf 7674611231267590848538) (lf 15772459235) (lf 15772459235)) (lf 3219847)) (node (node (lf 117108525670533) (lf 123158724870202) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377182341) (lf 138004682702958) (lf 125908377182341) (lf 125908377182341)) (node (lf 663601) (lf 1071957877524906022) (lf 663601) (lf 663601)) (lf 112163608428555)) (node (node (lf 35736342732825) (lf 16644882496) (lf 35736342732825) (lf 35736342732825)) (node (lf 130305886822541) (lf 7010510420318724866056) (lf 130305886822541) (lf 130305886822541)) (lf 3350935) (lf 16643522584)) (node (node (lf 59926403964965) (lf 125359358738518) (lf 59926403964965) (lf 59926403964965)) (node (lf 12691792317210438565912) (lf 972854491634925580) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3506497) (lf 8265096193911231774748))) (node (node (node (lf 94568470126724) (lf 1008906378532044854) (lf 94568470126724) (lf 94568470126724)) (node (lf 4094009373) (lf 1130512368456482842) (lf 4094009373) (lf 4094009373)) (node (lf 131407143526599) (lf 7969732118148251156512) (lf 131407143526599) (lf 131407143526599)) (lf 3892510731)) (node (node (lf 18143619768329) (lf 125359358738490) (lf 18143619768329) (lf 18143619768329)) (node (lf 15436669122) (lf 138004682096734) (lf 15436669122) (lf 15436669122)) (node (lf 2056419) (lf 7453340386469849055280) (lf 2056419) (lf 2056419)) (lf 15301558283)) (node (node (lf 2886000675) (lf 16644636758) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 8781505937789120135176) (lf 7449862223) (lf 7449862223)) (lf 3244303) (lf 15435743256)) (node (node (lf 1062946280693907620) (lf 136355146186842) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1810525) (lf 7969741118750436147220) (lf 1810525) (lf 1810525)) (lf 3375437) (lf 126459139293212))))) (node (node (node (node (node (lf 155659) (lf 819749694476828716) (lf 155659) (lf 155659)) (node (lf 1450151) (lf 136355147186282) (lf 1450151) (lf 1450151)) (node (lf 6510321749) (lf 972878684514615316) (lf 6510321749) (lf 6510321749)) (lf 3244369)) (node (node (lf 139275) (lf 109963377115190) (lf 139275) (lf 139275)) (node (lf 4228341815) (lf 792721503199559712) (lf 4228341815) (lf 4228341815)) (node (lf 1108016365720846502) (lf 6494019613846566944800) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15301017611)) (node (node (lf 48929945329673) (lf 128658296356922) (lf 48929945329673) (lf 48929945329673)) (node (lf 114912455614601) (lf 6272523563778688778248) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 7969885249331675054128) (lf 1728691) (lf 1728691)) (lf 15436906507)) (node (node (lf 12013838499) (lf 136354475868256) (lf 12013838499) (lf 12013838499)) (node (lf 123709085556937) (lf 1071931485487611912) (lf 123709085556937) (lf 123709085556937)) (lf 3195157) (lf 128649974726680))) (node (node (node (lf 4630585349) (lf 109962706026540) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 1130514566271811592) (lf 3959873587) (lf 3959873587)) (node (lf 6376087631) (lf 7969732112650693017622) (lf 6376087631) (lf 6376087631)) (lf 3359067)) (node (node (lf 5436219409) (lf 954863182601158710) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 1130512369261789222) (lf 13624713411) (lf 13624713411)) (node (lf 1941613) (lf 7969849211738563002400) (lf 1941613) (lf 1941613)) (lf 954857684640038923)) (node (node (lf 18143888236557) (lf 136353132675136) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291179273090748661770) (lf 5903633718300100444168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905708208312) (lf 1071975465952723032) (lf 136905708208312) (lf 136905708208312)) (lf 94564040146968)) (node (node (lf 1368103) (lf 1117015866581188684) (lf 1368103) (lf 1368103)) (node (lf 102762974726248130400632900) (lf 6125012663782550487052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3522845) (lf 1116987276057215004))) (node (node (node (lf 73735) (lf 8265060173910305767468) (lf 73735) (lf 73735)) (node (lf 11437512784544503578662) (lf 1130534357749841932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 141302345441489) (lf 7674728322658879438870) (lf 141302345441489) (lf 141302345441489)) (lf 3506539)) (node (node (lf 14161240211) (lf 136354744156214) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289283) (lf 855780694075883568) (lf 117111747289283) (lf 117111747289283)) (node (lf 909391) (lf 828755801064947750) (lf 909391) (lf 909391)) (lf 16643473419)) (node (node (lf 2214846491) (lf 15435776064) (lf 2214846491) (lf 2214846491)) (node (lf 100344827939109294114947084) (lf 7969714090555602108424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986733119) (lf 15435513880)) (node (node (lf 10994520700901422022666) (lf 1026943874570649684) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 52232775720983) (lf 765688908775505932) (lf 52232775720983) (lf 52232775720983)) (lf 3359035) (lf 918844285615964188))) (node (node (node (lf 614411) (lf 1053936877918961708) (lf 614411) (lf 614411)) (node (lf 34638576050203) (lf 1130507970141470742) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 792718203121172506) (lf 15504007331) (lf 15504007331)) (lf 3473789)) (node (node (lf 84022336846697872777953286) (lf 116554004594746) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670172895966150788) (lf 138001460740158) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 958515) (lf 7231979454286396899370) (lf 958515) (lf 958515)) (lf 126457528025099)) (node (node (lf 53330676293657) (lf 136353133690956) (lf 53330676293657) (lf 53330676293657)) (node (lf 8707854107422429315212) (lf 7453250292487068925960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3211529) (lf 15302459416)) (node (node (lf 90673421238059478307602444) (lf 128658296356950) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 136904298930389) (lf 7010438369321756573716) (lf 136904298930389) (lf 136904298930389)) (lf 3227973) (lf 125354795253788)))) (node (node (node (node (lf 548899) (lf 819749696221659180) (lf 548899) (lf 548899)) (node (lf 1564843) (lf 16845283422) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 7674728321559367811092) (lf 6241820701) (lf 6241820701)) (lf 3424597)) (node (node (lf 253963) (lf 1008906378532094006) (lf 253963) (lf 253963)) (node (lf 1441187619047702576) (lf 137999447474208) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 59930564976683) (lf 7010555469509138186272) (lf 59930564976683) (lf 59930564976683)) (lf 85765799510027)) (node (node (lf 1269787) (lf 116561655005248) (lf 1269787) (lf 1269787)) (node (lf 119310502109321) (lf 7674476113383164837896) (lf 119310502109321) (lf 119310502109321)) (node (lf 974935) (lf 891817192172601406) (lf 974935) (lf 974935)) (lf 85765799510040)) (node (node (lf 12013887651) (lf 128658297127018) (lf 12013887651) (lf 12013887651)) (node (lf 15034097864) (lf 7010429357724455305228) (lf 15034097864) (lf 15034097864)) (lf 3162391) (lf 136354475016216))) (node (node (node (lf 4630683653) (lf 94564040310828) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 1130484879725854732) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 6494019608349008805910) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 1812127763) (lf 1117009268034928694) (lf 1812127763) (lf 1812127763)) (node (lf 14161600707) (lf 1130534359494672422) (lf 14161600707) (lf 14161600707)) (node (lf 893005) (lf 6494001601647080685604) (lf 893005) (lf 893005)) (lf 125355868651531)) (node (node (lf 85837127663780156267462668) (lf 125358553333824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13691871426) (lf 828744803935240200) (lf 13691871426) (lf 13691871426)) (lf 892989) (lf 100059853537304)) (node (node (lf 3288653861) (lf 1117021364139409484) (lf 3288653861) (lf 3288653861)) (node (lf 119311307530389) (lf 693631314737446924) (lf 119311307530389) (lf 119311307530389)) (lf 3277089) (lf 819740900128636956))) (node (node (node (lf 1122313) (lf 1117004869317263404) (lf 1122313) (lf 1122313)) (node (lf 105015777091751) (lf 1130494775867523092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214430691536) (lf 972859989193064470) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3408241)) (node (node (lf 10182728842672787832836) (lf 5771886650) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 125907840344261) (lf 1130514568956166192) (lf 125907840344261) (lf 125907840344261)) (node (lf 909421) (lf 855785095410728998) (lf 909421) (lf 909421)) (lf 5771886603)) (node (node (lf 2080595991) (lf 126458870366272) (lf 2080595991) (lf 2080595991)) (node (lf 114912724082829) (lf 6493992579054663139336) (lf 114912724082829) (lf 114912724082829)) (lf 210014640521278) (lf 116553870213144)) (node (node (lf 15772000427) (lf 126459139752020) (lf 15772000427) (lf 15772000427)) (node (lf 103367511405016791359471638) (lf 855785093665898508) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3506491) (lf 125357748617244))) (node (node (node (lf 80999653353768227677749252) (lf 1117021361991925804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11584834534455803985946) (lf 1130491477735243802) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 125909316706469) (lf 936833391197290522) (lf 125909316706469) (lf 125909316706469)) (lf 3383707)) (node (node (lf 1237138) (lf 136353669611578) (lf 1237138) (lf 1237138)) (node (lf 1468216364241534982) (lf 138001997611078) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 811091) (lf 855777393997496362) (lf 811091) (lf 811091)) (lf 125358553333771)) (node (node (lf 87046201075363972919787536) (lf 125358554284116) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6376005711) (lf 792708307516522504) (lf 6376005711) (lf 6376005711)) (lf 3178765) (lf 954875276826345496)) (node (node (lf 130303739125925) (lf 126458870366298) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232909840411) (lf 6493974571253223391252) (lf 52232909840411) (lf 52232909840411)) (lf 3211591) (lf 125354795286556)))) (node (node (node (node (lf 1597573) (lf 918828887084318764) (lf 1597573) (lf 1597573)) (node (lf 1958079) (lf 1130488177992351752) (lf 1958079) (lf 1958079)) (node (lf 15101304989) (lf 7010456384819777716246) (lf 15101304989) (lf 15101304989)) (lf 3359063)) (node (node (lf 2214731789) (lf 136351656181814) (lf 2214731789) (lf 2214731789)) (node (lf 1597507) (lf 1130500274499485732) (lf 1597507) (lf 1597507)) (node (lf 13355938164705535279146) (lf 7674638256163890004000) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 125354794778635)) (node (node (lf 85232590957989897477251082) (lf 15302459456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 972888033719779464) (lf 5903624711100845686792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712130743) (lf 8781532989073698357310) (lf 16712130743) (lf 16712130743)) (lf 85767946993688)) (node (node (lf 11611185315) (lf 8265096220299510841420) (lf 11611185315) (lf 11611185315)) (node (lf 6107619411) (lf 6051207673089068548108) (lf 6107619411) (lf 6107619411)) (lf 3326231) (lf 128658296356888))) (node (node (node (lf 11074084997) (lf 918844286689706028) (lf 11074084997) (lf 11074084997)) (node (lf 12416606373) (lf 1130494775330652172) (lf 12416606373) (lf 12416606373)) (node (lf 53332287299617) (lf 7969786155846221561878) (lf 53332287299617) (lf 53332287299617)) (lf 3375457)) (node (node (lf 82814444134824463330082835) (lf 1008906378532306998) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8338874188302428700867) (lf 1130512369530224682) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906726093) (lf 828759099465662500) (lf 15906726093) (lf 15906726093)) (lf 100061329932299)) (node (node (lf 121506572230797) (lf 6040502336) (lf 121506572230797) (lf 121506572230797)) (node (lf 15705137346) (lf 693629115714191368) (lf 15705137346) (lf 15705137346)) (lf 2056429) (lf 126456051449880)) (node (node (lf 401447) (lf 126458064978004) (lf 401447) (lf 401447)) (node (lf 121510330671253) (lf 7969714092754625363980) (lf 121510330671253) (lf 121510330671253)) (lf 3309867) (lf 125354795024412))) (node (node (node (lf 13422895236) (lf 1117009267363840044) (lf 13422895236) (lf 13422895236)) (node (lf 9076653869361651925158) (lf 1130514567077117972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214162190496) (lf 828753601236353050) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3252619)) (node (node (lf 117108525670547) (lf 15435563066) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377247941) (lf 1130534360165761072) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449747505) (lf 936849888703545382) (lf 7449747505) (lf 7449747505)) (lf 15301345291)) (node (node (lf 6375596055) (lf 128658162139200) (lf 6375596055) (lf 6375596055)) (node (lf 121510062301381) (lf 8781388844198808289288) (lf 121510062301381) (lf 121510062301381)) (lf 3187075) (lf 15301345304)) (node (node (lf 26941055131685) (lf 15301558358) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106603545) (lf 909804096851623948) (lf 48934106603545) (lf 48934106603545)) (lf 3408193) (lf 918820091930968092))) (node (node (node (lf 112710479093893) (lf 954863182198292534) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094124061) (lf 1130500273828397082) (lf 4094124061) (lf 4094124061)) (node (lf 125909249589412) (lf 6493992592248802672672) (lf 125909249589412) (lf 125909249589412)) (lf 3539327)) (node (node (lf 18143619768341) (lf 15435776058) (lf 18143619768341) (lf 18143619768341)) (node (lf 127007083520195) (lf 114357061795920) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023651) (lf 855785096081817648) (lf 2023651) (lf 2023651)) (lf 128649974693899)) (node (node (lf 1835169) (lf 15302459478) (lf 1835169) (lf 1835169)) (node (lf 7449731147) (lf 7305766411889671651336) (lf 7449731147) (lf 7449731147)) (lf 3326221) (lf 126458064961560)) (node (node (lf 130304007577741) (lf 16644866138) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765570287955624935450) (lf 6494001592850987663380) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162443) (lf 1026943870812553244)))) (node (node (node (node (lf 106663500726404) (lf 1008900880973905964) (lf 106663500726404) (lf 106663500726404)) (node (lf 4362477613) (lf 1130496974085505032) (lf 4362477613) (lf 4362477613)) (node (lf 53332690034775) (lf 7969714098252183502870) (lf 53332690034775) (lf 53332690034775)) (lf 3178841)) (node (node (lf 3288473609) (lf 918834385313693750) (lf 3288473609) (lf 3288473609)) (node (lf 6644359235) (lf 1130496976098770982) (lf 6644359235) (lf 6644359235)) (node (lf 129207851638955) (lf 855785095008075808) (lf 129207851638955) (lf 129207851638955)) (lf 94561892663303)) (node (node (lf 10470252690) (lf 954875276826345536) (lf 10470252690) (lf 10470252690)) (node (lf 58829979623499) (lf 828743704423596040) (lf 58829979623499) (lf 58829979623499)) (node (lf 141303956054201) (lf 936853182406590526) (lf 141303956054201) (lf 141303956054201)) (lf 819749693805658136)) (node (node (lf 15369347237) (lf 136353132757068) (lf 15369347237) (lf 15369347237)) (node (lf 14295916691) (lf 7453160222693544607756) (lf 14295916691) (lf 14295916691)) (lf 3375389) (lf 774704902110019612))) (node (node (node (lf 13221601413) (lf 136352865026092) (lf 13221601413) (lf 13221601413)) (node (lf 12349489300) (lf 1130507969470382092) (lf 12349489300) (lf 12349489300)) (node (lf 12986944727638820388896) (lf 7305766419586253045782) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3539297)) (node (node (lf 14161191059) (lf 136351656394806) (lf 14161191059) (lf 14161191059)) (node (lf 1459212463387459588) (lf 138000118562858) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906480301) (lf 7969849213937586257956) (lf 15906480301) (lf 15906480301)) (lf 112155286781963)) (node (node (lf 990879889489084564) (lf 128649974693952) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 59928551710789) (lf 6493974564656153624584) (lf 59928551710789) (lf 59928551710789)) (lf 1941725) (lf 116553870163992)) (node (node (lf 303113) (lf 125358553382996) (lf 303113) (lf 303113)) (node (lf 990909030104334484) (lf 828753600296828940) (lf 990909030104334484) (lf 990909030104334484)) (lf 3506477) (lf 85767947288604))) (node (node (node (lf 13422895236) (lf 136350985273388) (lf 13422895236) (lf 13422895236)) (node (lf 16711622839) (lf 1130491477466808342) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 8781415875692177211418) (lf 15369789635) (lf 15369789635)) (lf 3375485)) (node (node (lf 14295474325) (lf 15302459450) (lf 14295474325) (lf 14295474325)) (node (lf 8412670172896167502018) (lf 1130511271360757822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1657385143260282928) (lf 855775194974240806) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 116561655005195)) (node (node (lf 53328528777241) (lf 136355146186816) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854109071898132676) (lf 7969741112153366380552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3449251) (lf 116561655005208)) (node (node (lf 26941055082509) (lf 126458870366294) (lf 26941055082509) (lf 26941055082509)) (node (lf 1549287205854937112) (lf 5903633724897170210836) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3522881) (lf 1035944472997429276))) (node (node (node (lf 112160656171140) (lf 125356539854902) (lf 112160656171140) (lf 112160656171140)) (node (lf 1564735) (lf 1130514567479771162) (lf 1564735) (lf 1564735)) (node (lf 127008828350631) (lf 738678306127511584) (lf 127008828350631) (lf 127008828350631)) (lf 4295163915)) (node (node (lf 48930482233367) (lf 126458870366266) (lf 48930482233367) (lf 48930482233367)) (node (lf 114912455614661) (lf 5460866824533992112136) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056403) (lf 7674701315354766327856) (lf 2056403) (lf 2056403)) (lf 15435776011)) (node (node (lf 3422904355) (lf 123158724870234) (lf 3422904355) (lf 3422904355)) (node (lf 1712209) (lf 7453367386077380771848) (lf 1712209) (lf 1712209)) (lf 3260687) (lf 128649974693912)) (node (node (lf 1062946280693907596) (lf 126459139850336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510321755) (lf 7453250299084138692628) (lf 6510321755) (lf 6510321755)) (lf 3457357) (lf 1053968767111741468))))))
set_option maxRecDepth 524288 in
private def p20839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e5588267159107a629581e903a518362b485728b930ffc1cb841f07e9171e12382530b92171c6cd850109ea14dc6da8dad04ba083410381fe8b93094c52f82531b36091c28084fd0a6e14ac53c8df9034a171c0ad811d026208fc12f879b12be242c4fe886f149209e456c82831326175c33185c90c1a09b427384f108e60ae416889d508020e9a524c1070202292256cc27904360a5253cc013024129be1398283051d297e28085c7023a04c41204a4d8a6e292e1018a17840a08023bfc6630b911d6e12c821304b5171e129852b0b8e2b643a4875b04e61dfc0e0828e8eff14ac3a485d70bbe198c2f085c90cee09b4276877f0a9d171e6cd85c7020603f470645c79b36297c07c8a311499094e5378a4b04a636fc50b425384a629dc5378a4b03762b72129ca6f149636fc50b8a6f1496091c1048e0504a6140427a85c684a7091c1298a789c0b08241038e049bab18242e9857695b314ac56c45c784ae29cc0d885c695bb171c53c4a7183e63752537ca7915ba29c45378a171c0700dc02a4a6f95ba29c4123852b04be1e6c065853901f2040c52e8a6f04a629cc0da8a7702e2050c0f9822495bb032c280819504812b663a482830eb5299e6e88054917b2b7402948b5828a047a2e3c23b14e1091e12388951c11091e29582470a020a2c5338a7b1462295412085c70e91091e12388b505162b64533852b047629542e3875a916b1404120828b146229ea3c3c6710c53198c31445c7917a03e401b8a248b8b088c147424784e622d4113826d0ba2178433b828b1b061dfc139822704da172c32c85c50b8e19bc2ea8ad914ce380c1238291035e03dc54c823b14a91dfe2958787084a1dfa45ac28b116a2b9a45ec0f900aa289245ac52b117a109445a4d879bea171c3378d869c1f16040494a6794f6366c5334e0d94622922705c61d0c7a19d2700c6630c19225629588951c013826295889511b1381e5418549150138165398a7b0a0213d42958a5d04ba09144418895850e14ac14188949c0709cc6fa8563851e158c2e34e01850a220a6ffc50f0846153a6fecae306ee2baa6fdc52b03a637e600c81209bef02ec09a811e9beb089c143826c9be7069412045878b0e19742b34df194ea124453f4d579aae285a6f2c37906ea3792549c1bb152528c605d8120945f37c46f98a2f024a28c26f9c12b024e292a6f8ca4d14de04a45194a958392024c6d485b48b67196c2d94a35952a28d451c4def8a562ae46b58ab69bdb03e40734deb813e02645084a9583be076454a4de98b5a15a632b85689bcf14ac1bb837b1bcb2aa46b58aa681d701240498dbb01d5378e1e58aac9bc319bc2e34ddf889205da6eec0a3013e286251ac1d71469376e01a80569bb319742b84d4389e614cc6a186549baf153c336c5331a8619b26eac03d00f9374e019807c9ba314e4019803502852bb61bb837b15d915762fa80930aba160a2adc55b1b9f15f40494dcd81260bbc2be8dcb8cae17c26cec52b1b3937266da8a889b8f14ac1bb837b1b8b2b3c6b58acc9b8735ac5774dc1815e36e26dfc03500a936e66dc80929b7b195c2c94dbb8b26195c2be4db98afe359c0734db780c6019453a4db18272365a2c7c65b0b1d36660498add9b321592328c65115ba368e127828a8ca3194454e8db1155e06c46c88a2c8ca336c432881f315ae00f41098da3155d36d6099811c9b6706d456b4db18ca236b61048dac9b5f19742cd4dad8a6e083c0ff45ed8cb617b22abc36d009a054c04985790afa155c2ad86030be20e1420f82ec9b57166c6d4c65d0af519463288adc9b4f16a40b54da5836a2aba076c0b901d91946145824f155e19441078ac104122b5c0eb81d9153a291c01e8da380aa06d45164da182d2033c2d58d9f8cba161a6cec34f0665364601980548c87198c32146518ca236426cdc0c10241366632d85789b2f00ec03e4d938a560de41ba883f95e235ac57a4651851620fc29a84f504be148a2b0c5610ca120fe27e853708e620fc434852b10de0b3c1628d929b2b00e46aa4d93909e0cd418f8af49b232bf4431842510b5363e1668d8d88320ee20c6c18b031a14226c5c3e90a413626205815f0875361e2ea82909aff08b411f443d8a6610f46bf86608ac7158c2ea4d858baa158c3368d838a22153a6c0c5d50b8719bc2e14d7f8cc618e2124c0e5049135f62d1860f8cb2183a313c6270cde167a6bdc62f0c7a173a6bcc66f0c4d157e2af85c50491185e33786169aef144c1ec8d7581ca0f326b9c3e70aa61482326c66d0cde19326b8c4730a7e0ee2123c511050a091a6b7c01300360b826b6c2ad065d35ae15683369ad3154c2944d678c9616520c3c187031214226b2c5210a2a0bf26b1c31100ad358605f83a08a4f14542934d5f861e015a6aec0b901c5356e20a83689ab30fac2944445889a11142a04d57944e0fbc5154d53854e354a6aac30d00ad354e1a6832e9aa30c1c17c4d4f860e0e3a6a6c533051e198433185d69a97068c0cd801e9a9310742a04d4788060c7c2558d4587e614cc3138d438cde197a6a0c4ab063e125a69fc1e11a7b14cc2de86530ccd34ee25f8d39882a150269bc403063e0fe269ac0bf018e04fa699c66f0cd934c628184f9091208542424d2f873a0e7c00f4d2d844e0a04695c27304d50d162578409068934a610f84b103c1) (ReplayFast.packedGroup 6 0x27c1508ac9001f099c05a800f00a21d0a05ac0b504d2150c50686510426151c0da8de68a8709a4007852b0a8628346c98aa704ce23e42648afc959b0a344684aa784d228346c98ae6941b08545668aa714192b361348a0d036a36a2507c1d91039283605a8269141a123c1ba8ad4941b09a405a837915a9150e13480b50a86364c2a3879b06f60ddc47bc52b1b851e6e560820d1b49151e6e38ad68a8709a410885431bde0dd455f454386f22afa134c1c104d1124e19c838a84d302d41948268891f14ac6e2432984260ca2134c0b504d20a8a194c1b915410a8e5648e1f15ad09a610b80b5042a09a40a88a0e84d3018c02382a3012615ec32e859b0b6a0ca41348267036a2a92194c063008e02d4049857b0cba166c0e1800f0f36046405480af01de2992151c2a304222b32151c0b5054308445584269801e018c08c800b043a071a131cad50796299205ac2070412003c29580b504c6082c6fe81811c21098e05a8ae7016a2834552800f00c6011c295815304162bac049857b0cba166c2da85f903022b846b58ae3040a2acc0be84911b4623e40e48329001a0a84151826904c6150c25981150822350a0c0caeb09fa13d429582eb15b902d605a852b0416364c57e837b06ee386471640b584162bbc105800f0a5602d41758d6b03022bc4133854511f106060a88063008e024c2bd865d0bf216d42cd800f030220fc133817d06460c9408b81c7067201b409181d50106291a05ac00f09fa13d4295848b15b6003c47b818081670c9424784930a8e104405a80b31c4136ce32e85f891ef099c47b4afb83722a92578c549040a2afa577caad0a922aba56ec48b15b713144fc4ab5840a2aca555c0931b7603a2507c2171c61160e29583368ab708145604557807a02120f4c6710a950606560820d155e06c40f4400f8aae156c0c08a0f001e2b9c2c18ab4801f2aac031815104ce003a555c09501422bea007c52b1ad62bf4577837b008e024c2be86570be215ec32e85b51c0a003c26281cc941f156c55f820d141d06062ab855b15fa2bcc0c0809f15aa08245738205157e1244133820709fa13d42958487120d06062ad8af303022b9c5558ab595b62ab2555c55b0b0708242c141818aae156c57e837700c6011c0a880930af619742cd85b50bf22aac1068abf0922099c0c081cd0016044a555c5570ab62bf41bb806302a2011c049857b0cba16d45568aab157e1244133817d03992aae2ad8a0f955a08142c1c1b515a9156e2ab8aab156a156c5078add012a0284109858295bb2ad42ab8aab0ab6283c6c9815300c6011c29580930af215f432d86570ade180c2f88af104262b247158add1b66160a578c2070ab5283e0a98063040e382410385491b26011c049857d0cae17c42bc865b0c0615bc2958d6b15e22b5c56e852b141e36ce0ec8e2900e5156e55585571c6e156c04f80950142160c1048db28ab7155c5558e370a560cdc14b8d6b1b26054c0318047012615f432b85f11c7208242ad4e39808e0bbc7154e378a560cdc14b8d6b1b26054c03180471c6e024c04a80a10a92283a71bc5490afa195c2f88d93008e2bc421282ec95bb011c295842508420bb41c2829706720cd255acab515ba08341098ab295bb2ad456e820f040a38c65528af5836a2b22575c65115d52b7655a8ab3041238ca55acaab0aae364c0a98063008e14ac199833706720a5c1538add041a081c55a8ab1004e027c04985790cb6178c15e4add95ba081457a4e09813e02846d9ce351b3a2b4257ac5570a9236cc5574add8aae2b72039c02100e52aae1f78aab15c6084c1048e3095570fbc2ab854915e9155e2ab820b042a2b54553c1b51559155e2ab821504160fbc0a980630a562aac6b58d9d066e0a5c71a855b954e011c1bc855b1c1138d604f8095147938260238e089c672ac4566c1b5153d2aae10a820b1c61155e10a820b07de14ac7188d6b06660cdc19c82970aae2aac0da8ad08aaf155c553caa7036a2b32718cacf1c2b06d45544e1383b2384a2abc0630142155a6f2cafd079629b257dca451b3a2be2507ca471b3a2bea0e5c1cb15e9160e5738ae5147e0fbc70a45458a9237921f8ce1b15650c9e2c18092839715245794181880a099c24883ef07e20c8c0e581cd064e283c2a2827d030138be53583ef14d138b6578854915dd20fe295883e9c5714ac5708ae71ad60fbc5714e1b9c362b02714c3390665014e07c80529c4f03e40744181830205fc2598d429c4b171c6f8cdf11505368e248832a95b7368c56d4e238ad2181a710c27d1a850c8e133800d001e046419181cc9c3f152456a4e1d859211e270dc549157d38666b58af295db2bb4578837315e9385e2bc80929c2b36745714e13851a099c40a4e119ad62b826e1cdc315e5383653981b514ed38262f882ee9c0b011c1774879850a21e20f4cac103d22a726fcc04700a537de29c853500ca01840338a8514722ae46f78d9d0796115455d84350de537962488af29b5b00840118a371bee293a6d5c047004e014a6d4c52b1bc9364e1be8d9295bb152456048d9850e1af244acac9048a29922acc89511b1004600880931b52156231ac0b9047d16062c081c70b6f18d42db41e9830a07a22f3c6570bcd17d62e985f494f315ec0494a5f84ce024c6d581129493008c023809d024a014c4c9c587019d)) (q (ReplayFast.packedGroup 6 0x36440c0404b8422012a02bc1af1535012e059815100c6003c0298a2715522ae4025817d04ce364455c8acf0a6e07fc52081d9013220740e385b50cba15ec049842715e5014e0598113048a09a402b81cd1b22099c0a88063001e28746ab8a2b00960dd4029865d0af6024c11088d0839b099c059815100c614dc29581ff054607340ec8099103a1a7c41183ef06422ab4049817d0b010a8e0078d57141e284202bc267001e14dc27f8a2115aa0fbc70181fd152e20740ed8a3d006602046d880571aaa358c6c78a5315962b4c1d288e884d305440078a1f15622a7c55f804b06ea0fbc6c8800f143e2afc0318a390132024c2bf864b0c66299c0b9842f089210b455e83c7078a298c55b80ef00363542131c57f0125091605982451b2214e429b81ff0282098c133826905460fbc5478e1314890a8e468881d051a07645194269951228f456a812707de1ed2131cab114722a1455f8127051a0fbc3df4245801e287c5108a191aae099c56641138166044c6c885390a6e07fc1b2824504ce07341318ad115f207641f7881c839b14dc0ff8a3d148a0fbc0e6881c84c70cf440b88e303b20fbc56a42458a6e07fc5588a39157e2aec1f7833d108a07367018a34839702e4077411382a2018c0078a1d1452287c510804b014e0dac133817d012615ec32e859b0b6a071c0ea81d903ae284450d803d039636c4509807d015a048c08941cb84ce14d429c8455001e355c5158a29143210d447a4181801e28b408bc549145502ce10280b281d7005402a40b3801e02cc105811901d6045c0c08a2515c62bac24881cb001e2894175852b1c5607341838059006a00cc6e88a2f0fe5072e53381708303072c133850109ea0974295818104c623e42a18491048a2aba131c18107de38bc1228aac8303099c295887b11060fbc2488afc822f03ac105811909ea003c27e852b0916045c0c08a24822f13d410584fd091603ac08c8501016609741338117155229a41228880822f03ac10581190a0213d4059825d022d094e3d482850f61045e133811709ea13f4245852b04a62abc248855884a714ac1228543120d045e27a84fd09162202059c0eb041604640598116839b2b9c54585390a6a14ac22a8ae5086a27c20c0cae315c22bac0c08491120e044453387fe823337c41294117801e14ac5128a27145a099c2488d5711f102ce077801300a9014e2fc85b50b360fbc0078a1d144a282c0be82670646073402981190166045a075c20b07e102a6019805880bf00e402f4053838e002c0be811915520fbc55640518c96162a007c0510426003c29580e70151003e0288213001e171c0298051041e085c13186511c66124470a40a98b2a014e1048051801e14ac0288a7b0242006c47b800f00a2171c0298aa5041a2acc248821515d5014e2a28af500a3151400780530152083410a80510a5635ac00780eb01ce29f2075c52b01d6039c007804714ee29746db8a83013e0dec049857d0cae17c42c1829705da0f2c54040eb8b06006c07740a98a8a02a402940e78242006c19b40a9801e160c00d81211c19014e00785c714c202a41068a471b36156c53080a9041a291c09080bb0a8a293c6cd800f0b8e03ac0238053107e29a452b8ab9004603e403280e70992024a073c0471179014e53080a9041a291c09080bb0a8a293c6cd804700ce014c049837506ee2bf2029c00f0b8e08342a180470af2196c2b280e70922014c52840e78af2196c2b2804700a6296a054c00f00a2151407580a91c2a123a054ca610a8a165407381c30152151c1bb879a815337ec0ea8067024202ec054811d0246293c6cd8047012615e42be865b0cae15bc2c98269036a36b40378a3703da2a4a134c04714ca294c1948aa081cf039c15140eb94c2151400785c701d608345238d9b149e156c13442a1851a05a2134ca47024202ec0548d9b05d62bb400785c7008e0a8403380930afa195c2c9854304d212446f28e2714b509a60238a5104d22afa2a1c54314d90a860238ab914d2295c579806501f20f2c5554263959e2ac42488ad681d7003c0288a610a8a0a846cd8a4f024202a405d82eb15da011c13180930afa195c2c98a0d14c215141508d9b024202a452782eb15da06d4075426389ea0bac27e848b00ce29a457983cb0de903ae567889514ca098c03380ea94c308542a281b903822a82527c09d013e372471a4a0d94c2293c6f18e268b2b003c70640538046014a2a2c00f0b8e14ac105854514f62bac090801b0b2a124447bc33715c5165655a8545840e151410582a1040a003c02882a311ee039e09080bb0152366c00785c7008e019c1bb8491153e294453180f9048a039c2ca864b0afe024c04e8095150a36d451c42a3801e014409080bb0152366c0238ac115fa28340328d930b2a192c2bf82a301251516105800f0a56151419b801b0242381a2a2c20b05d6003c2e38aed0542081470d80650a8a04840548d9b001e01445368de5155e091407582a3813a02541514a47801e389247bc54911ed28360238a6d14b60ca4557455b82aa29b453485438922298a194c2451bd90a8e5488db5148d0a860078e0684d30f2c71340b58bda1592028c15502b229ac6cd8a80801f02d404f800f06520824007c0b5013e0144151820715f6003c05a809f00a20a8c55a805115e2156a028c20b016a) (q (ReplayFast.packedGroup 6 0x1841fd869900c604bc033855b0dea1c141fb86fe8deb0fec34c870d07ce289437841e58d620794378850b0dea1fcc1f846f5943e019c03286e1141a12bc38587070dce117416784728d131ac41fd89070d31079635883fb0d321c34031806103ca14bc40e83d307ce1c1437a86890846057c6c4812d0b2618e240ec1e5103a106445ec4af0dcd207650787068b7f0b341e041e58d621fcc1f88a1f0b7e019c03284e303ca22f2358c3fb0d32101437f41e58fe60184032870708ba11d40ca819f03ca1ac23f9ca1307f70fec38346c389ea15021fdc7f30e0a105c38685530d861bfc03180670a421bd427a8397084a0fec316853914411fce37086ff00c6019c03283ff07ee18b429985390fe61c1c506870b08ba11cc15c82cf068a1b9a3f9c4a70fe62072507c6e1141e0b4450dc3b90a0611ca36cc6e114361c1a361c6ff0db21c340318067145a1c141f386f50de2143c21287a10ab619d42a782830d8528b61e9806300ce0ffc21083f70c5218e421d81670d11287e507870685d309cc50f42df85be005c1744a2b8a4213dc23a4a298a0a11e22a3c54707e1289e2a98540944b03343444a23884a0fea506c4a9141928865078540943f0a0c1374a0f80ce019425384b5141d28760cf8240920f018c03089070259125e256836509e6125a50dc2d1078128661948539093116e627985b8942b0b5c23c4a138d32284613d86d8941f1c2c506c4c5092d172e30785ca94171174134490782be1a2247cc2d11ae123de230801e91c7134c2a543f788420fda468c60f075122f624c870a916b0e042578346912b118422f801e8f53102c3d447a188021e82441c0df048121ee10f81e2907f129c2a0482380c6019c1fe84130dfe1e84378481d8f6a1b9a3ffc55b07f11ed603380610f691fce25d87068f6b0e041a347a980c6018413d816502591e861ca83f88b570a9418082f882d305a42d5806e8f3700fc03f469f9bb217ba337c46304d119ae20b81448cd3009c17780b51bf1199e019807e8ccb030408d4457897e0d9a228c4570a7a1142331c0bb0262046a330c1a5045e08fa240c31100b90606235818088fb006c05e80bf05fa11f4240850888db11b428442b185620abc284465f80ca297a32ec4490711196e15582e0888b1114112807b07191966116823c8caf0dbc2c2465580420d0c6fc860d8c1a01c2329c4b7051919466c0828e8c9711742394645860e0162320c4190a8118f614c82f48c7703bc00d82f88c6705ac03885ab9bb216aa317c2ab05c91896206842c8c4716242b946219bd205aa30ec34300e1186e20c83ba8c2710dc0b54609846e1422300c1f90a8117fe00e82e28bf7061c0d245f98b0a369a2fbc3a501a117c615282fc8bd70a6417745e58b0210b22f0c6030709177e25b85408ba70d6404045d1854a0b922e3c42d0b020a42155c2ab055214222e0c03d03f20d7404045bd87e215c421c45bb8a8a0fc22dac38f02320e2a2d7c13902e1169e05083848b4b02b452445a186da3812039c06100e5072603281c8822b018c08a42f1809a0bc2177c04d05dd01be030806e85eb013417a42f3809a0bca074c04901d10c96033832480e30184038434587020d121d5c50b07550ea628583a88657019c19543a78a160e9a2cdc2791a5102de32c80b68b33196430d43778cc60dda2cac6630b75164e33185a08b17195c31045898cae16222c2c65b1c2d160e32d85f68b0317842ef457f8bc217422bec5e10b8115ee2f085a68af317842cc45718c7a18ea2adc63d0c5d156631e861c8a8f18f430945458c7a18022a1c63d0b4914e632986448a67194c2ff43218cde0c82279c66f0c8113262e98624894b174c30444a38ba617aa250c64b0c45124632585ae891f19742f2442d8cd614ca1f8c6690a650dde330853286cb197c29943298cce14ca191c6650a650c8632a84f2816f161405b42ed8a2a362a151c52b09450a3629584a484d314ac250425d855a0be2123c0391abd003e0078a2a848b003c5104221801e28620e6c00f1449071e084816a830311a400f417d8ca616f208cc35b0889044e25f835e81d712e40ff40b388462162049c5d30bf5012e089804b001e02cc090801300aa289c5128067023a04c40918db51b36003c5108a151bd62844509804902aa00a4075806f0ae219742bd809281d7003c0ea81d91bf6287a059c04b001e03ac025800f0232044c02580b31b36003c5108ddd142a28640aa828d1462284c07b800f1b3628540248067023a048c0b485af0c9615fc049c09306ea28aa08cc0b3144d044e10382050096366c28084f504ba0484009810f0226091a08bc00f1445044e02a800f144e287c248820b145903ae51280b38a7201546c88013006a22d2025c04b041a02cc10a8118816703ac02582071592003c512820d15662b8c29c85371c06015454c81fd006a00cc6e8803903ae295451f80b315bd03ae07585011c06015401a824081d7012c10a818081670d9c09483410f41015e0c181a480a700e402a404b8166012c53981b714ed012e02580b3154a06dc564404b8166003c0258a2715522b3c7018056809702cc025805302fa044c29b852b022e380c10180eb03a5045e007811682fb071c0078a2d1c0605f20e3c00f0a56288470181c7002a00cc52681d2838f003c02a8a2082fb2abc0d78a9c8227) (ReplayFast.packedGroup 6 0x26844cb45338a6618426d4c0810285369e00a801d05c1265e4cb840907fe26524cbc997080626f2383c45b0e0d3696288854c9b4708740f04d93880e10044f94d1f880e10044a145478726151a652c3ff138910de6528d1f086e32a2652c4330862329268ecca71a3a10d46914d8b82ee04fa6c4c21f051d34de1b28d791a6d295e2048a569b0b0a9c1984d578952355a6c0c0491b81219e25484b110cd21be254886e9aef14ec2904a8f951e15326b8c2f909112bce25d8af29ac713bc1428a8e95eb0e5c57a4d5f86ee175c14a46e787aa1b9a6accdd3062921be258886e9387101c1ff89c28c57108c6c445998c5616646bb4d57895e12c44264d558b3218aa50cc421143135461428dfe9a87146423385089a53109421089e093bb10944ee4c7d9b0a0a42623c2851a992fc645383ff1151214642883ff10a52fb65f683ff080a1f725f6c9bd08161f6a5dcc3950726276a5dac40f176904de09b820093e3100420389f0976b100420387ec974301141724b9d872a151a4d0c401081a101c4d04b918846152a194c40d065123de23d847505b623da5c7ca8f09dd2e0e2c08ad88a8f142c2a34b25898613ba539c33105670acc5394b0f807a01fa57ec1650b8d2a9614282908dcf108c55286e694a7108c5294afb855a0cc257cc3950726275a3c5c16502ba1e2a57ac42507e52ad628784251bad1ac635884388eaf1d5c3e04a198846275a316cab5052913be28882850a990ad615a8336893313bc27184e5093218b41fc44ef86ca28646bc84ee95e70b3c5344af188b62bbe28a848495db108421189b0948f0f6c5234aeb884a277a573c515090d2a8621183d5050605946ff86b115412b961c383eb089d293e16d81a1834211e23abc15f0ead291e1ea87608cbf054432f4823812e208a522ca471489071e04e81c68c3b026c30e4a23872e288a1fbc3ff07ed1ed625787b48cab026c32a45a582061692126c413149d062e0c5824c95830dac5604aaf80522aba53fc2851b051b9e20386e680e702540394a758aa63562245c0630a56019c53f8d6b00ca29d4106821109fa13d42454a0b896a282a571c49b06aa07c40408017066113be27783f88917122c0f24ae1870210e256fc3e5089d2b7669e81e295b70f9c2924ad78b2a078a126c24d03592b560c181ac95a7117425a847485e30a641784ad18802103c20687d6959f104c1dd498f898a263a566c0351ab92b2e233801e95930a9417c4ac185360cec1924abd818e0482018c03105792aee25b8469065a09a2556c419077d208e0148aac82df088c0b7443f904610fa0b4c12b012e05a255bc295087e2ad62b885dc956712ec6a44447869a0e2a220c44708821502558c157079603a2557c12b012e01c22cec5890b392ab609586328c4700a404b86229557140c1df4aa997060d045874aa788b611d2311c12b00e2188c0684aa59c0218e4550c40708752a7e0138df9057a123c2b3469f8d3e01c21d3c393074d2a7611182948cd30a643344a9b984e2d5407e8c7c95332cb407d8b1c952f123c15d4a9396ea03fc59746f1966a2d2407b8b248c6f1bc431b4a91850a360c547c28f1517160433b4a7d94fa35da1abc3570a812a2659d81b7167d2a160dc81c119012a0e58e81b917ed06c60da81b1196d28a625e819f145208f2540c45b091129f630b86368327140c283819294f70d4453bc2a7065d29ce15a85088bb3183c2ec462d8a7218b2313c627025929b61ce82e294d70fa46c74455882e115234cc4070d31050629f8141027e00ec0404a6988b611ca533c23101b209022ddc4090b760d120ffc4bf00f607fa532c2c505aa007a530c2851441297e01f808494bb103c0668a3e94b7296c5d0833b1739296e19e8341188d004614e801094af0e042de4a558a0e08fa529c82308752946216857f1be928de25e8a36949f0f941dc4a498a7e07fa523c1db03ae2f2a522cbb903b232e2124c513049128fe1c983d7075128f629c85cc946f067c100466d8cda1532517c275145d28d6194856109bd28ce28282408ce728d45198bf102522ed22afc55f0ce528d651a8c5491a3234419145478a8e0e9a51acbed02562eb2519c125024e2e3a518c03f010128be25681c506ca3784135418f831e06442844a2d8c5218e421d4a2580ce0dd42c24a2184f20a4250fc0450c5d284e19e833b1721284613c821f1a99283e7018240920f1e1c1fa48bd87c213242b648238ae20fc22fbc02f0bed207625b82a28b0f0e946fc858701a11fce1ad838c818b0314090470d808a007a385c4650e0f1464284470586f60bba37fc0c101e907de0fb80808deb107403d81448de334cc2a546e787260f541d4469987261a62370c4231bfe1b6621d86b18ae219d234cc3d51bfe0ea430786728d13104c1dc43fb8176046a0f2c3fb0d3228440f24347898a15320f2c1e50c8e1b9c0f28647068e1b84324857b00c601841fd86990d6204bc065855b0a721a2438288230db20ca428586f0868f079432386f50e19079638681e50fe60d1c37ac5530d121c121a3c1e5068e1b86358854300c20fec34c8063025a056c2ad86e70dc21a24382882308b20e1c45e46e78d621bd21a3c1e50ab615142a186b107f61a64031806700c204b40ad86ff0dc21a24382882308b20dfc1c383470dcd1a262a186888dff1ac40f286f58a86)))) (q (q (ReplayFast.packedGroup 6 0x39a6117823c9ccb0894727c4bd033e2a9a705c4bd08e92d1604f80a3014e2d12131c047013e098a696c50f1c16153a68ec3930a1e37fc21183d51c1532de0958029012e01bc2598aae987b00cc0404c27897611ea46bc41b077d224e46b8287112502fe0ed8341017d158e69682810ac5305e60b81bd0366332260bccb7036e32c2530c419078113be2778a8b14c12ea6285840f06ed00960128df895272a4c08480fd18792d565aa810901fa30da5aacb55165903a60748109184d2d5607f8b6c81d32d5407f8b28815f02bc0744115815e045258ec14b182d212e1e483dc90930bfc5644847804237e2421c4b11075128e00984a284db089c13648379cd2393c58e481780ca018c5d444a380360b8a018c343155e00c42518576901712f423947f9897238d23e1c7f90e36059c3e147518aa61162309c0a50c2510de21b8d1c8e4b0ab417e47158e4a059c0b287148e4b1d440af87bc8a8f12d473240bf909e151c42580bf101614542938523105214ec14282250446212441b8cf708b629a410983010911151e42580bf1016213c42488370a2a116c7148829108e088c392847508ee129c29d82b905a2148440b884107a6210c20385468e4b1c94414819b034608ec73e884105da34bc1f4853d077539f671488470a16101c73e8a69094e205c6234e7d880e0f6c15c8843074e39f4305481784e6205a73ecd331aa102fe427825f0cb2212c28c822d109e212441b825f0336148c29d853514d21c1c6bf80bf14c92a9613d8aa49c1308b47044e7b88320da273cc27706ed238e1a7838c8a6718e433888e308710d1620683d5068a14cc1d3455f8a22157c6c14e77897e08920c6c18d0359307e0ab83c7183d39d61bc863c9ce70dcc14e82f49ce302b40a381148b0f008c2c34e6f874a0aea736c34f1cd701fc00b832e9cd3040c07e8be29ccf326c64983cb1831399622e82a2984f03f46134e638a1e157c6ff45bb895e16ea730ca8b1c8d2b862048ae09cbf04442e44e5d9bd237e26dcc509075e0902572c41515c92fb607b8e5c88af01ec22b4bb5976a2fb2527c4bf149d285625d8a148f6b10243da49f3897a27ca1b1c0491b710d861b1853f06c100b60168299074a0afa72ec149183d396e0218d6f01c539661118d4c9caf010c1704c07895212bc4d74b75980e2dd407c8c3c9cab10846c14e5385062a3a728c45f059611ca5cec4011739393e08180f716591cb6141872c9c9b14642444aed85ba2bb2694c39f024127ce230819908e9276e69489db13e5392e21185bc9c8b068c722470b845a1c2a0f0c1c503c1392616b836899cb0b2c1ce83be998b29146728bc303be32d25eeccc517ba077c6854bf3850a0a0c4024be9850609b2599c20504160a8a30ec02b0c392c8e5998bf3164603f45f44c1f815603a2599cb471666040c60f4b4781ee03e45a341fd88ba07f26c4c2791b1127a628789e89c8f09cc1418290948f291c6044e459a96333472248978a322dbc2844885910a225a722c0d5047d21ce14188729c87008c6fc41bb815a197a0d8c1bb16a206c46584ced9a0232fc0eb8cec9c8324d414188ee84b7096c06185089c7f11d4282845f08c2090471cc0d5003d33361178231003d2bb61658aec96df08cc5b745d3807e174a0ddc1bb1c7107f60fe82a296df08d400f4b6196de33340e08b6096df06dc0dc8b6e95db037c71e489791b60a1c44b49b395da26ca71eca67048208bc00f41bb837606bc5ad4e3b81be090a06bc41b1a5e007c06b83ba9a57090c120822d04c121e61418878948f291c62049bd850634aa4d9c9b3084a26f2523c0f916f11de63bc8783084a1dea4b4ca4712d138e666481b116d138de4668287111522161428283110938d620b8a26817b02f405f85089aeb35d466481b916d1115e20e84569c67088c54841fd8972067c0fe4ab588062ad20fec20b03f938c62068d4c9aeb06dc0e08b5a8b6716cc2d44d55921e1d341eb89108a2700f4040431f8a260e5c18f8403084a35d46aa83f29c5f105c1668387078238bc29d836902721142717c417089d0bee15282fa9aeb10941cb8d749c5b09e46d9c511050a36ca6e3cdc706c938ae2878e0b0a9536ce262821f151d18166d986049c531454713c55307d61482483c50f084a0e5c483854a9c4b38942008403133538964e2840d1345388620d83ba9c3f100445b4d37880634da565c4651595386e6a1801e9c3300740d24e178a1e039453f8e0b9c160f326dbc2791b6d37c66f8828e9c2b16542eb4dd59baa0e12709c5830add2886130823e8bcb09e42f28a209c13097c7044b8f850a13145c74e1184be149a706c50f072e1094483854e8db31b642a74e0981be08fa703c0f9186d18de28784c50c6e10ea702c40710a102ce21080b28ef3108421187789bfb101c1ff89be9be3175c2ca81e085670acc19b4599872e107c2cc85c89bdf0ac417e496992d20f643af4ded92ea0f5c3b24deb82ce1c9a6f3c0c301e129f653e84389bcb142c5c14de38446209a6eec0f70875374e0658240946b087c13c8a34970709e40b38b830859276e21189da9ba3367c2f74dc984be35fa6e3cd7907e9371606d81a3048110fe1c0843e9b8736a401f81429b830e0426f4dbb85aa11da6dbc21b152136c62668cf883d30ddc0f44dad8a7611ea4d0c45b08ed265e19e84de8c23) (ReplayFast.packedGroup 6 0x3b1e0888e0c93a3142c4e84dcd80ca01840338bc49a370f9420983c09a3334bc1df4d09895e39fa625c3c9078e3422617cc2f07960f1c68c4c2f9a360f24691437b809a0dec6e64b9f874a16f2064c5030191296e52d8c2f173e0d0c6254c1587623582235c4b908d607441514b1d963a053c0a4815518a92c7658e814702a2307258ecb1d18293b16106820f04ad3b0e1e380ae9d83104420687c89d7f00e41734ebd94e2090a75dcd9b027930fe1e283c7187d3ae627d8505090d35ee6bd83f69b0f0a046c34eb7859e192a5f3cb2102022f9a58ac0ff162931f61428c7c84a7094c14182870f552bf62058afc819303245654eb585060d946eb8de109da22d2723c1671c8d32ae0b28e46993b327464b84d51955327626e84d319393ace0fd8eb1841a1eca3c9c4a90f253abe24f85088497092c1454e93850e37fa6c1c2871b052d360a38b4c9ceb10047494b918a1e2e420f0c4ad03c1098e03282629c5f0f947174e7186da18f22dfc4190b7d1fe629587f8908f02544234c1f81f6307a702c3c51ce9350e0928e7095cb154c572464b896a192a40bc061102d2fa629584f509fa13342448d6b042e012a12dc23504b528d62588a34968f03ec5a348b584e62fa2204c409116925fe2178e04846708cc6a1497392e6108c4bf4b4d812e2d32057c14f015d383e02481551c1d2e7620a84bb070e0fce167835e867f0fc45ce855b067e0fca756c42314fd3aae21182871bad3a9e0728ea69d530c6c2f883189d4f0a1c1138e6294ff059453f4ea5844e0922468c50b11a12a2e287828314de2a2c2a74ea39bce03b41dd4dc7880a04446e34ea184ba044a326c54d0c9a137a597c50b165d3a7e15c8a6894ff29fc5458aa49b4712c46d14ded8716113a69ec4c514112d965b28b72984309f403684111a7a079a5ccc50b12dd25b6146821104d125a64b48ded12d92a560328a9483af30840eb8b989d3b03946204d69990630a407e8b5a904f0a2c67b48098e46308c4138ddb044a2022611c25f0cb120261118809107203b40728c23037e2cb2622c3e71ad1289625a8a248abb01342ae4c27850637fa59ec097012a2cf2588c0fd01fe2c425c0c14902d51ec608285f68f3f0b3c613479d8f621e7c139879c8f6309e413a87b096ff2e0419e8b7e985f296c6224c2180d2075c61081df185d3a6e15882f89c7b005400c80e29c37006400e8da711ee0b922c5c0db01aa2b2a048c0430c5d022e1ee861f0b1617b42d682f50122022c0b545bd86f210cc1e282f51d120f7219fc33b067e16f22c3c0ad0b0d0106020803d028500460338010947b125451e826a996708b4385c70b1c35202e44a880a9577067c71e407f807601fa304c6090a45223643c888c945b268c259886887eb0ffc2108a2d07e91c1600e81d304222aea2aec70506f6157202dc0190026069201bc03700b52d8e44a847696772cec5b181bf19653a666668240946728cc23b4dbb85b22ab26c9c45b1b750da629e83689b0b036c1204ca582ba0a442c0841108592f9615c8a28965f103c5974b75881e1f32597c0cd11a127664ec842313dd2c7e5ba8b1f17ca041c5974b1f820203ec58f4b41897e0e2a549ca931681328611880d51439306e1668a60982312f423c4c0f8986151a5fbc5551a912e6e0ce80e104812e366c98ca513992e2e1b781590b091cb63968285050e1ce25c4c53d0289195e052865695ff08dc386448389062e245cd45eb86da17aa512c45d08f1224e0a68a2489072e341038b8b11262bfa23fc47f090614225f9c09d021237e25efc30904b92ef6252838485df37e400182ee95ff06e457f438f88820e3a2b1c2730ac51276231849d090d2e265de8e03171206f41038b8c977b224c5c54b9b83822bfa5cbc12302352e560328dce8e1b0aac3864b938606017a46ac34d1b0901661818058912706cc7018b88912307cc2e9487f90fe224414388d490ff0a14141887e9103224c142828311012d5e5f98807050e20525a0cca11682040460d4b51911e0a1c4694b4f8202041c0848bde83af2d3c0ed81d717352d3e5cb81d91845284e5098c0e96972d2c608834117292d2e1a1833b17251c1614c8704961302ac1b14b05808a0b9a006c00d05e92a2654481b903662d42544ccb1037e2d6a397c72f161206dc582472f837207045de472d8e5a1cba542ca8515112cee0d981b916ad2ce659d8c7503722ce259dc1bf03662cea583c283050a21f2541ca8317ee06dc58d47b396962c1c3d98b4b160e2d3a5acc7cb07ae1f22439c28510e52d2e0de81bf03662d623d9c1b7169518b613d82730f6510ee0b3862d08753a5e1418e7e9a6f12ac69b4e9582fa078a21fc409087d3a4e1ca80cd07513a4621685811c8d2fde0dc81c117ed3a3e28581e8995f12fc6a44c3b9af60fe25b8c4fb0a0a1212508c4b114212d9664f80fd18752c1e0dc81c1037e32ba008c37300212c0e5838b651606075c5844b6583b2076c5a74b4d824e05aa583cb07169a077c5b24b1396262dc40ef8b5691ef12ec47b45bf87d216fa746c4bb08e52aae20c82d7155628520d0c4bd05ba0682745c07f04013a262f6861e816b02d47394e87869e0e2a2f1c5ed0bc53a161ac879a8d3f026c739833d0d3d36ae0508daa9d0712e4740c463054539fe1398d4c9cfb0c7433741e184ea07822ffc0150bfd)) (q (ReplayFast.packedGroup 6 0xb92444cc0b195231ac2d28b7a85bb0b7450a487590ea0a1c14288ca90eb21d41418888997b0a2c6914bd3810204820edcce7197a076c5e94d2584ea09e446d488d904a09cc41a470593aa3bec47742b78a0e0ada329c873131e3492234c4690e0a194a43cc88d050e21e446747a784f209ec3d34e1d9c3a271420287e09c6f38dc141828510ed1dd628587749e7709f413c87c49e73057c0ae89529e6f12bc4d54f358f1e05943ae45258aa614923b8c4af0ee1177e29585de9a471cb46914f339e0e1d62691c7791a45194e19686529e6300dc6ed82409e2b3c540cb819d10e13bce4c784cd16753b9650e819f0a0a382a606c3b51cb52ede4c78b3a96bf2db40db8b5e96973b94541496d94ee25b2509cb4b142630325d1cf2f05be17fc06f8c151de60eea588cba316222eda797c41b083a0b7a796c1ad0f652d8e51980e116c53c3e283839d1cea09022afc287044e157a703c781084a1e22616cccd1e1d2ff666c810118510b9602182e4836b2ff40da8e0697fb2ff407c8c2c9c3338641724dc784ee371a795c01b002e038a47bc8f70711120e011802109053ca6021804504853ace75984c09e4f279421289f69e47376c01b82429e33090428383bc856f141415b4f0f9cea08fa77dc1c510ad387620784010fe909b613b826c949f1c941af483181522d6a31ac19f097e090431a85051c3918d60cf82411d32141452742db906209cc31a42c98a0a08c4117847905920b6c00f4dfd9e4637f420089ec9def27b420287f69453067c514823d058a0b546664eeb8e4a0c4a76cc1971d3123de77b8d4b11ed20c678c88309ca3067c168878a9c77088c5374e3985021712330ca550cc12aee10e882c95573b641028e3894ab29541658e44942b0b2c66646619c76037c3308a5493e712f423a85051b8a38fa405ca151df62aaa3c5ca67101630442828b9a8eaf12f472889f308f60b7455d47198e321e2c3ab894c93e3141c4f848f79dee23da576caed1e25305620d8eea85530aa460a4ef788be3c3a008c04d0021386e00a8e1a8b0f041c2c34657829a195a0fec4b903f939167228f14903303b477b47198f821c640b387f68e731ce4415827511991ce613c827310311c3e39c827b04e61c3a39cc71104ee1ce2792c04305cd387e7768f17110536ee1ff840b0fdd27c61178e751b7633324e1c851138627c40e288f49387270c0e288e991d20ffc4754bf197e2101c70f4f239bfa271a4e1c9c313953a961438ea49e430ee41e0839d1ce93c7e2628b909e27037c77688d703463c4a510c3e514413c7600d80f083e707cc0404f1b818e352c157c2af1a61371e1cb84251b8d364e0d18d9294332dc417b8ccc8f9309dc3e449dd94322772575c19b112927664ec842115d535663928d589e3309d44694f1785a60b0c6664f15847a090c06d8ccc96ff2dfc120487196fe333411f480590e209e4139880490e321c413a88069e27066c6974ce58836037c6728eeb07760e7c6a5483b907612b44c54f11897e1902782cacb090d25fe25e819f08f511be2378f0490a325fc428840110c13c3e1648e8c9e1b02f40714f0b88b62a041528d709df7117c77d475b83961d6a784c2250f652aee73a8aba912b299444a84729e0f1f0c0ae81650f193c161d685089df7118473a479d8f3a3bec13b827d10293c0e00e8017034927764ee89ec84af14640d582569df32e6c77c4f0185a60c6c01a83bc8c6b09e440f4251845a094431a80ee9dff140c2328efd877639d60708e749d833b044c54efb84f61e725bacb75130523d6200840711e93b062558962984312cc6104e7581b2007a597c21b14dd2ade1c98b2e8a6706a472644db880e108c51f8e010a6510fe257843e89b3136426d8ab69cc712c410f8e96959f09ec5d44a518176038a4b0ce751d8225824b9c973084210944ba4a2181be2884567496b81ca398a2afc0e5084a157a3e4c111080a29422e5c5cb0f92103c202896a90e721cc4438873050e2322620cc4116f203f46534ef3808a34ba313c62707f13b860eb810116052c3669783ba96170894646470d877e3b841cf839d033a065c00f462d8c5a3bcc46444a389461c32554c4af12c5050e5858aa906760d0c58641218242050a77cc1971a5d29b620d80df1dd63b2c567804514d932665aa8c989def1bfc6c54a2181be141c5104ef584f6057414a4ca584f63292779c27304ee1eea73ac40f081a1f1a5bac1670ecd172e2008b7484db044473a85cb04d938e625f807b0401297e0428a5f00760efa0c0c1810a1136360e18c0e858f0b1c6c64b7f81b638e2585cb7f16153bc614c82ba9ddf0e4c4684ee19dc20902776c0df1106141c46b4eeb81be220c28383ba854712e415143f389760fca774c23b1645381e7038c029dcf35cc1f384f9159d3b96542812b0e5d3b8e1b682f49dc3141c1df4edf964e03ec58b4edd81be3b2a76dc4b90a8130be6178c429db301ec25f82029daf0f2c61b4ed5829a05aa52ac0df14aa235a56fc41315bd3b4e209844e9da330bc6204b718a0a13ec244821516e1198602286609d9f09745054ecd859e3a3250dc2d107d2148429d853d143536b66d6852109ee11da765c41b078123e627b84f907d223e2764c461030611d23f6c7ed084a1f92170c2e505c212ec55342bd868600ac14c85eb0bc60af26c0c0631b01) (q (ReplayFast.packedGroup 6 0x2a0c3e880cd12e1046e02e811a843321cc286411b8202021423a847b04c2147c439828b043206b40b880150032007408d89f300fa143633987d088f7098428f8ddb1c7a06b410cc3ed173205c47848d3b12c21da43d98219167218b4439847b02ba353425787c688f7243479a8ab488eb098404283e708ea2b5401b8973051621cc23bccdf03722dea23ac05d04c202141f38101033506060c681811de503a673b87b2810b021413080e903be00dc3b4817101e62b6a237c4150bbd077e1de83c109f214f429040e984c23c6412084fb0a42154c4b4805d08a5021608082610476376c04280e903be154c23741df9bb6077c237c96908a70a2c4398cbf037e2de20efc52109ee38f40d68ddb1a7605c4229853f1de62ccc03f820281d304046ed823b04c203a42a9828b10e625cc66081bf16f503a66ed823b04c2148427c8689033502166ed80ed04760984074808509f235cc0cdc17912e61c640cd40e9844a376c71e8f2c810b08946ed823b01c21a241dc841902f2021440489730ece2f74074819b98fe06fc5a4410995262d3c37841018212017c13081010336147c28e88f915663cec1128da71ade06b457f87b283370404130846f096a38d422e81df02122b4c0cd823708ea14f428d8aff0a12031c6c54475896a1174559896c88df077c0808ce5021209841c484711c6a25a4286438996fe090423a84fb1aed077e0808ce5021208ec47c83888203042413081010a3e0d5c77281090202098428f851d044a077c1f68389034608dc07f865a83bf017c16e83ad08de077a1abc3b5181a03fc1f64101820211741ab819f1c150d5e0808ec90212017c130822506ae068c11d847b02f201f4079847688f712d422e855301fe25b223bcb4b150a1c4a1abcad3020304240808357033e12f431a879b14950d5e080810904c20d5c23b847108f6143614584cd0ca511ee4b4855301fe289c2908d5707fa14343ce828b099a263c4398ae90cd911de130810902020d5c1c4c22500be386c7964357899a017c773898f12e62e1c3b48c13020e349a080c4cd0212017c11d81010eae38f416bc1ad176d0406084823b00be0984112810105ae154c47b80191e590b5e16b8e5b09760d5a16bc2d7076e37b41c44101844a08ec084805f04c2040429d851b08ea140c0ef410181da08ec13081011cb612ec5154101844a133402f82d707620edc52f8809131e2c4c769898f099a25cc5ee876902023142084c64b099a042450e822508ee00dc4c7828b10e634140e08b7c88ef28cc084c23b1bb60984084851d08f611dc25e8503044a077e0c687b28213098411d8dac81ff12ec69c40e9821203fc0748b5503be2c025acc7630e261d94088873a943b28740cf850518212b6e5918d55169e2d640ae8ede950b2fbc5418a85038206dc07b8b2a922b050c4b247e382be057448a47658e621d943a6873b1dee1c4a292c5170a4911b60bb8b8888c33b6c23642d999a60de466d41998a2e0b620c7c199031e09320d0c4210fc5066625e8461033211e20c7c503034234ba0c3c187031d254628b85530a45186e28b861a8fcb2bcc1c38b9d09760b3c6ac8d5a8eb705743f2461b8aa62b6a16cc22d0eb635fa06ec07706c1035e16380d705b203741e042e38c360b8c1de436784ba2b241b3418f831e3a2a1fac39707e924ae68f892a926724cc20389508bc7178c77848978a56225a76dc52b1db524ae49583ff1259115e22b832d1e292a4e7748a929a53107409f8d2915593d161308c2c856f0bdc15b4adf870e2b7a3f1c4230fc53b6603f8a4a956b244455a8912912f118c44b4a1b838626f24f9c0151db123e60cf89f28f17067c3c542c7873a0b1a26dc8f91435095e1ec84da846b08d412b4a57895e295a75ac2731d693aae2878eaa956f0f5c55b4627880a189a128c25101e53bfe2338efe94db33945364d81829e36027a1c21d18413a6600d80d51d3120a625884af10513d0620d801301ba048279fc1c30a8d3cf616889a0869310441a44f39863a3ce2505cd6d14153ce62618a0a895712ac6524b7f8a0a117c2308b7e8c570f6431541818a5606025e9c121007a2f4a6f8c4bb08e92c161558b0495fb09ec57e4da984463ce2382c2791be1190e13d8eee88db061c2364041808236a21bdc0df0e1a0b4c1618ed9003d0a7e14f837a892b190c1bb850b09c62754382849483e700f40f94841896212bc4204f3b95da29546728f13046e11ba6c3c2731b0d3c962858a10960b3c9458282409e73087441a4757833e1d5a79ac4af12453bee77d87f508061f6277dc411080a268a50ccd931431032628280c89cd306b456a8e68985b2e6c11e819718593bde0b28d869d9312d476481ac9b7712c4257884e9b7336ec77b4ce799ce048260ccc190f8a09dc46d4bb9959636e2503c4a9140d0eae5dc83aa9dd7200420889ac983309ec13987b897df20dc5f78b3f01f230625f0c0fd17c139ee775835e99cf00fc5e94b5191a6101c4664b07960e2d423fdcf3919ce059c3fd4d23968603e460e47a79e761e9c41a4ce78eba3ce43e24c99859a39ea635c71d08161e3a52dcba90bad284e509810901fe2cc2509cb43020230720a1ca13028603e452d49bb933e10344dd4b11858639d254dc3b505c928565888a9b03be3262465cf350e392236692888c911325cc44442e59e56) (ReplayFast.packedGroup 6 0x12c12e8aef042a122201bc261010a14540c08091006e116c02282370336142429e85531e36362a022c219071100de0c082610122021401b80c90a2a08dc06e804501ae069402b81890359037646b81df0a06147c0cd40c991063bb4533822f16e20a9400f803f1e8100de13080850a2a03c401b8091030203241f685210a7a20640da40c984c2021428a80f1046e287c0c080910aa6066c07985150aa614840c68e350a06105c06481430212097406e85fa828721cc71a811b0a06105c14580370246145406481090bf601dc0ce81c102862f2c67f865519f506765b58b3116ee07d45bd41438382300407c8c328193118c2328037098206740fc80c9028a043c0ad833512c6050c39d87311b0e1d320fac3cb03b506d6145887301f61d9a08dc1f5044903c604281810482092c439824100ba03c41038101836a2dac0df8cb881e33ae410587b281230604130808501e2147c08d819b08b6040477380370121066e11b851504261822080c11b046e098404285151d360214130851501e2046c11b8d310a12118c1f6862d173221cc08085cb122e042441d8e5882030f4c3168b990b9621cc76081010b8e1f3c0cd873b04621cc208dc05d023609840c08ee70121046e02e818101e20214130811b043314545198f0b042a16ac578411b81e2098428f887307a60fb408085cb05162e64316811b0432105408485df107606d46a642318f921d8a10ccb990f9e086439d87310ec61dc43e4421982ba31e40df8b428237056c221883f0b8d03c60c08261010a145407882370a4214f408d83bb04273a6c698411b84c2021428a85210aa603c401b818112d2046a0edc2231575075e10d870481e3060413080850a2a148429e8553048205e42838231077603c402e896915b632f20c0c261010a08e40c085150b16142406f82af1ac106d60de81c116a503f66478c3301fa2daa0d6c509055e35c20c0c0ed047608e413080850a2a060428f81b5035a299c0708bb8836b08ec1ab89a0835b0fb479583d31bb6032c28a8b99036a0be42208d31094e142423181db042604241ad88091e12172c48b820d035a21cc0eb8b0301fa1792109c1db1bb601fc75941db968208920daca9b07da3cac6ed81b5043204244048f09041a084c10a817110e6365c1fd82f9148a076c40b8b1d178633a46788b3d0ab908667958ddb0a2a08643d9820d042a01fc17c81fb090a118c260421992c20fb479583d31bb6032c28a85411ac2110c28484631d8206b40cd87b3042a32720dac3ed1e560f4c6ed80cb0a2a081c1128d7102e2042423189611d8206b4103819b167106b63a687610ebe190c389419b83361eb43e587c70f9a0c7c3e9419b82ba221c488890d12260c7c48d41819bb608ec13080850a2a148429d8553154e066a042c08502831404798828b10e60732048c17910e618b4048897305162d6437f8c43181603dc654409190e60a2c048411b82f221cc316828b194e2de460481030b4a1d92080c8870e9a232448787bb04da244a07dca4717ce041c07d8b30812305e444440858202098404281410122046c06bc237008a065c06b851f0a3a32bc25140d79e5e2e8c06b8caf0a3618ba08dc23b008a2b5402f8261044a016c70c8767034a03c40c0818902350246042810101220502074c17702890246797805f04c20244120818b1e122aac5d1851f1db63bca048cf2f00be098411c80df01220b7c70d851b0d8606b4074418d9c6a11240c681f90cd5063671a84490cd60d6c289414181e602140808141047606341558ad504c206d428f83ed195e0862155c41b0e19086656a81b5006e38d420b87f903f207d44c784cd028a1cbc22488730516259468b83431a4106d601b81df036a25a43b38177152506d601b8e3503ea06043b3418d820202140a0823b006e2b541308225031a25cc5b0418d95aa016c2a9841710e60a2c0c685df131e13345be81b919c1063620b8bd283032a0c0c080fb020e2cb40db8b2a830306d45af414180ba05047768261030201743fc84cd131e2cec103821310e60aaa0c0c96907da114a0a0c225028209040c587b282831d9c1128eed04c203b440487b3041a084c439814102ee284c1f68cec8283089413088090f66084c43982151c6a060428e8219031a0aac4c784b7157a0502155ccc3037a341210cc225027221cc1458a450f66083458181bf196906060768767044a06043d9821308a621cc509418184c220240768767044a04e42298eb11dc1046e28f851d075a1822084c5531a750216042805f0202098408482df05ca046c0228ba1046e386400d82ab01e2146c28e8d3b02f22b6c3b3411b85ca0b7c02f8e1b035a1ecc73b820b167609044c7850516650426042805f0202098408d823b008a08dc77381790302065c697821905c63c7408442198a3e14741d982ab08c104260bc897302121d9a0c0cad5044a016c3b380f11509046e080808500be098408d8ee702f209040c58b390ece1f8c3e1411b8202021402f826104722a6c02180d9076e0ec408d81810a363c4476d85ff099a0b5a08dc08501da040402f8261044a1d9c40481710f6608346cb8ee114290216080808508ea046c11b823b04c2147428f80f3006e2b5423d8769051614345428a71023a0862286c3ed1a7600dc22484431db61804539891488f700dc56a82250ece))))) (q (q (q (ReplayFast.packedGroup 6 0xb466d8dbf16b6195466b844919060534251402b89660af401581230b1617cc2ba82f100e2334c19c83410905162e091803f085e00b46b38491015e2e0462b8131190514c642380950c19122604e866888f72d6c01688471aea2a245388bbe88eb07cc6ba4469814a00b4244400396b600b46e585691bf2000c2d0434386720d0c03f8bbe87bf10cc45e8bf286bb357461442bd878e336a0d8ce7100560d0c2f1418d878a336a0a8c43119b504ee12e8cd481df36ac19d829b152e159a01fc02d007d02d674483de80a702d4423403f8ef2336a016c02d16b6054401f8cd708d2377c641402d807e335c240803f19ae336c66c8d9519a201741838cd31c0a17bc2478dbf1c062fe40168cb0808311ec66e403f807e11a40b88c82807f11a4641817700a611a4641813917f211d45ad810719b204ec551844b0a820104668803f0b820d740fb81b08083014c2348c830266315c09c8bf908ea2d6c0838cd919b6112c217804119aa0fbc0c64041954611a464180530276150423a8b5b014204e45fc813318ae02b409180ef19a60db4026835515c6010466381b10cbe0af223acd9100a503be0298d9100a611a464180ef0b5e2fe2077cb5b01f230a4077801b05fa2d6c07c8c29046b03cc0778235088708246ba42bd8412333a029c0530416134c66e415199b22ff4083844280a7054466880531ae905465df82bd08ea0824667850116b6011c04d80610a62048c30e856f0b0a05540a884648a6311a46418209199e14045ad80470686026c03085310c062e2c66d45318a62169a23ac2bd08e901ce1a1857300e6135c0ec8cdd0422331a2a6cd7f01e50af65df8055006a2fe402e83430056140415e854d19a6179c18482c1074a33622a6c343013611a464185730c0e18741c281230a6310bc0b9450186de336a234c46916b6140461480f71b7e2fe2280cd9b08d22d6c2808bf9020a143666c84ef848e334462b8bf9024a336c02e83110612335c16c80a5086a13bc282cd91177d140623484fd9b7e2d6a234c04f02b611a20b7c14d086a0dbc131849102dd13be1a18dd50c3913a607287aa89830dac66a44b3839630a2251c621108d122602386070c0615a432b80011bf1121619c833d090735b466a447588ea2d6a23dc549199d11d60e08cc888d335a4081844288cb315c230cd9b1851110e0e58bf885df0db405083850c0e372c2b482ee87eb110c1fa846908c22d44716847a88c311a422181d507ea118410f89c30ac51186234822708860fd4499846108c90fd623484430a6224ac1fa8dfd0502144410d85631b1a2a3a234cbf10886075411284830a5611d4308844303aa2ed42348bf704be39146fe4483888624ac10d81d513862e3428b822d04be3b146714465838a09ae262852d0a6209ac51e857f09d2119223dc8ed080e240223ac611097637f2232c677068d1186143828516a1114e108848688872ed43088851076e37f21fac8f511d10fb628a852083f307e479943b7833e2aaa0f0c41b01be1c320eec90912ba0a0c0f0819503ba20041db886d140a2bb45bf89d30a1628442068df113590ede50281dd11f220020eec1dd07ea21b20eec3b70baa34cc2eb85950246077477589ad12ba0a0c139821b096601b45028e7903c613840e181c50a9a303c50443b79c7625720eeca0503ba0fb443641dd83c206544ae8273165e175c502877f1016274c5d481dd05d204444fd41e183c20edc40083f5940a0fb64ae828304e617142eb819f0eae274c5d484a915a628221dbc1e111f228120f0c86d12ba086c59785d70b2a0784504828304e6166c0e18a050a8e130c4f48a8e87670f641fa409181223b421d6c4230d622e421c4c20d0a8d0da621282de86af145429143359cc2309a16fc2df12f10ca612f8036863f0a1c51e42e38cee16042e242df92ee0b7c4888e4f1072086c4be82a9845a146422d825f044a2b1429187070a7611cc1548dc885bf393c4be89111072087428a889905be130c01b82790962148c2a989750a220a142778a91086a193216fc91105c6226416f8839063e38b44bd431f863e25f2171c97d05c60c7e4bb82e59d9e2bc2171c97b12fa244412f8223098a33e411282df9c9e25da16bc0370a450abe111821d10650aae48e828311c10a662418df884db108c54541b996e606e4667424b81e2341a118c231038206e4665423196d606dc5ae4219809a019c1b98dce842706cc65c40319c0636fc0188d2a807314ec1b44031842636445e78e031976017402a8039006a343460281051a2612041848d111a1e0a6401842139c0608646df821300ba09041848b708433084c28a85211b2214ec0ad8553154e1c646df8b888427097c0798e031b7e0904109818b03662fec07b8c2a84272fd407b8c2483f31f0c783815f129d07d664781b71909077e29d8a17044906d620d8e211d960e7c67341ad87aa108c2038393172238ac33886751c0215c46ee8a3e834b142c194419d85a23c4a0cdc3e5183506360c086051581062601e8601034906061b5833b0b4d00362c785ed07960de40068ab080831804020414381e2342a084c21d04461c82078cc4b18720f1461a40dd96462d3c06e8b47020a2c9a06ecb4f162a2c5a06bc223043a20aa064ca131881024661f8c2e810b1c543bd4045839e080201bc261010a145401b84fd0516) (ReplayFast.packedGroup 6 0x211a038c0b91726335c05d8cd9004a2fe4014802d19a601c4068858d0992336c1e2843107b901c607180b9054e01c419c83a31d7e0cc47018ad280e3335c669836d0176336404d802517f200a401680710ae615dc6e58589094a03441c283d505e5038e05d8cd7013600945fc8029005a335419e80710ae6162406880b9005a00945fc802919ae336466a833d0a622d6c04d80710aee12941b5838507aa1a7c5c98cd2817702ec5ad8cd7013600945fc802900d200b44c982988177091c05cccd719a218742b98589005a00945fc8029019e00945fc80af815602b423240a38602097204cc3510f360a9c78a8a3081130d34037865d190501fe0128bf918ae04a45ad8095005a334432a858719ae3364039c449071901be0378b5b06220e2a037c02517f20274037856b092201cc091812b1cda2efa039c38d005a10bc0b5814d19b501be04e802517f2008c0168df880b300b410582171992333c05182a0808310bc0128bf9005201646418449008202240ac8157199e30a410782090182331c66481d900e62e5c037407399b201cc2b9404199b2018403f80991992082c104804080ff0de40268dcf00e7372c7028d5319a101660308379009a00945fc802d029a025c09585f8809f00945fc806106f20134217802d02a604a40218cd90892320c04b85f8808700945fc80ad005a354c6688e051ba217da01fc3cb08c100d6184805c80570c2431d40279b56388c0c040258966013c66c802b005a009405d8c571b7e01cc23d4025804e315c01a84fd19060094668804f19b200ac01f842f005a014c2b58491169a2efc01d8d9700fe038c16389f1185900d666d802718ae013c66c802d1d86359c2b584fd004a3344015803f005a2a8c6d5884719ae2efc2268d971a7601fa013c66319b6013c66c83c70086334c0128cd1007e00b46418451006a2d6c01383de806b00d43224053804e2fca021c04f19b200fc217802d00860e8c0e58c291096187c006c00d19b5010e0158043177e00ec1ae8053007e013c66c802505d60f2416f83871b7e0c4a029c02b00fe2efc021c2eb00a630a416c804280a7013c66c802519a200ac0168acd16b6211c2b285ed0229010e0278cd9004a334401f842f005a0f2431e85f309420f82012c04f19b200ac016802519a6016466b8e85177e010c66a80af16b6063402940af80b20af2021c04f00b2335c6ca8b5b054e0d3446a802b1d0a2efc0128cd30086336401688470aca15ac2c784a102760e8c1738ad31a9602e405d8c2918ae0f24057413b809e336401f842f005a06341ee4059804a334c015802d00b2181c2b4813b19aa053c5df884709f9053e1a8807e80b300946698059029e013c1b6837f007e10bc6df8b5b01420e1419c83191cad053e0158f2a8277013c66c8dcb031a39ca02cc3a319a6013c66c836d007e10bc016818d07ba187c2f682f2804b009402c8b5a804b00944248cd6804b00945df8485005a211c2b684a5012a00fc217850107090096015802d1d0a335c02c8b5b014204ec3038569004a32c45388d74827700ac7428cd700fe00fc21780a1026104e61a88cd506d60c0c5ad80a10262161430140738aca163c7618cda809f00fc0a7816f00e6013c6688043076a0a942e88e57082a12ec1b3404f809e335c66d8dbf027233741be803f19b61124641814d1b7e2d6c0b78bbf004202540308047005a36646fc4139841635d2027c073029e36fc5ad804f06d604ea039cdbf16b605bc5df8021012a053c0168305060237e466b8cd10ad201cc09c416f807e00ac5518d9700fe12fc0b7844119ad05be01f802b00fe10546cb814f06fe05bc1f283b51d4105be6df8b5b02de3344280804e82df05bc01d814f054a0c0417082fa82df00fc015807f082a365c25f8dbf16b600b45518a7103da18046648cc70882336c2258b4519ae05bc641414f807e36fc5ad842f005a334c0a782f119ae0db40278cd1076a0d0c19c82ee8687013c66880a1005600fc217802d0f36395c5df82a7108e33542b6833d17790bc60a782f119a200ac7428bbf076a010c01f8cdb0892320c0168c0d14a20d3462b8cd5024e0fbc38b42f1807e11246418cdb029a36fc5ad809d05b2053c669804d005a009c6fc85690d02373a0a7ccd3007e36fc5ad802d028e335c224830b1906334416c8488828f137409cc4d31992082c66e404f805600fc217802d068636ac71185a68057013c668802b177e04e4641813518ae051c01f8123085e00b46df8b5b004e027472e816a822b381466d404f80562efc09c8c83026a315c0a38123007e013c1ac8115029e098e6ca8b5a829f10bc016809d02d616b42488569029e0094658414f8ba622440f68cc9198e0b64131404f80562efc09c8c83026a315c0a38063024600fc217802d19ae02940278cd3009a0db42fc404f809e2e4c5ad404f80562efc09c8c83026a315c0a3803f085e00b40918cd7014a05ac2d884a50b5a15a40278025196211d4098c33906a213041c2402b807e048c2178dbf16b600ac6418095005a211c2b58cdb09223b5208ac2ff071500ae6df802b19a2048c01f813118ae12cc016814f05e2112466d8cd91d8616446d7811507de354c66a42f196b6335c010802d0a620ce419e8a7719a901660218058857b365466b402b8056025427e402b8056336401f8123085e)) (q (ReplayFast.packedGroup 6 0x534033802517f200b46e785f91b7a048c0928c57007e00ac6688cdb004a2fe43328c29183e16ac66c403f99a6001466a829d0ad2372c0068cd7014a00945fc802d1dc600fc7218b5a8057000c0068029177e336c66b8435000a335401680271061000e66d800d19ae10d4052800519aa0dd40128bf9005a000c669802b19a200bc14d833b004e0e145ad86070612179c7378cd88057000c669800d00522efc66d8cd7086a05340028cd500ce00945fc8301060633645ad804700b204e40154003801a00a45df8cdb19ae10d4052814d000a3354016829d008633440018cd9078a3b8c2f98dcb0922181c02486128087001466a829d19b6003466b8435014a0dd4016833b004e0e145ad8607007e372c7714003801a00a45df8cdb19ae10d4052814d005a0c3c00185ad0c0e01240b5402b82461e6a006ccdb029a001466a802517f200b40378cd1005e010c0068311060a2d6c669809d1bf215a410c400d808601bc6688cdb029a001466a802517f200b4044800d177e025c1a08aaf00e615cc2b78dd9083e36f4449807f17da011c6698c2900562d6a006c081001a334a040c081008500360128bf900de33440178cdb029a001466a802d00190226021800519aa01bc668802517f200bc66d8375029a00b40448bbf0102334c006c00d0432372c2b48df91ce600fc5ad408195460202044c29b06822abc709832481030be400b838f06b62d04040407f800a335466d8375029a019c026800d14f101ce1a0882280e310941924043800a33540378cd119b60dd40a68067004a2fe466c83a500822d6c0388c5700e6010c3328ecb005a1d7a039c00519aa019c0378cd119b60dd40a6804116b600945fc83a5053600b418385bd19a501c6056812507de1ec42ce8d42807f336c01283c5007e1432037c263000a335466d802517f200b40238023013a37e4449856480b3008c5f98de9038d010e0128bf919b20e940028cd5005a30a405580a900862efa029c0471b322fca024c12302621e6a021c3410c450106023809d1b32014a019c0ad18ad00a60128bf9025601c2006c097013a20c45df400580662efc0148c83004a2fe40958071001a33440178005005a01bc19c84810a622d6a019c033069e335c0148c8319b610d41b7804119a6029419c800504ba0e14184846916b50106019834f19ae0034668836d0052320c0528339004a2fe40168cdb0082053421a816b070a04943038c571b9600fc73840338052320c0198cd7014a00b466d814d086a01040b581231cd501060068cd1000a00b42d685691b562d6c0208bdf19a50106016800d19a216b42b48dab16b6372c66d8029190600140128e71007e13ba019c029190601bc0024029800a00a45df8033069e01ca019c02d19ae00cc0208cd30e4a08d4614800d19a22d6c6d5856919ae2d6c05080470886333c0aa8d750a0208145ca8cc6808300b40068cd100662d6c6d585650bda17aa019c50500530094002800d17f200a462b812900e212045ad8cd1005e00b4298833900fd00a60068cd1004a2fe40168d9b185202ac66d80330082334c16c8028808302bc0024033800a366c6148cdb02ae00945fc80ab009201840068cd1005a335c038809b024600cc1b78cd304ba0c246cc847a80670db4014cab10796165c2fa863c801b00140128bf9005a02645df80a319a600a466b8071013604a462b824716b60a642b28d9b001a30a2014c00506160222002c029177e364466d800518ae00a45df8cd9063a010402c8cd7013e334c0198123008500ce1e2802517f200b47428cd1074a02d2002ccdb012a335c0148bbf19b20c740128bf9005a10c402c80a7017204cc641814d011602940b585ad1b7a307c61480c1000a33441a88033066100160528431005a05340b585ad0b1216a40128bf90f62001400386568173029c0148bbf063a025466b805919b210c40128bf90cce0d441a98cd114c20e943ee844f0aa61f82053c029177e0c7404a8cd700b23364218836f004a2fe4091866706720d44668802f074a029c1c286070bce0b02053c09519ae00a45df8123004a029c75e8cc880b32d6c0508040806712340198c3d003e07540e7817b08d6331c0e485b300b1022e219802517f200b414b82a7055a334466983a5078a022a04ac029177e336c1a78cd9004a2fe40168e6d14f635b4197813319a2334c14b8b9f190500a604a8c830052336a04ac0b9063a025466d40b9817602e4068c30700b902ee6698cd9004a2fe401680b91aa633441d28cdb078a02d605a8e04817301c4091817080530c7404a802517f200a466c802d012e053409584330c6601c40b583391aa616b46688dcb1c0a334c183838a812b2d6c04a8040813f0d3c743830716b6027c66481f3151102be182825c8083336466a802517f22d6c011802d0082335c218836f1bf215942b685ed094a0e1419c80af19a238146b68cd2815f33640208cd708622d6c1b7802d004a2fe40118df90ada12941c2833914ed013e0a38cd680832d6c020838d004a2fe4011802d06720d3c5df8531024604ac0ba8c82808333640128bf9005a01041c3834d14c233441d2875e80832d6c05784471aea2a2417f81f319a62efc020804f18ad02be2178cd9004a2fe4011802d19a20e946fc856b09420f8a038c02517f202bc0128bf9005200b40388b5b1326) (q (ReplayFast.packedGroup 6 0x12bc1c0842f0a1e09dc19c809f0136131c0198a571bae3aac21e83d905120d946f083f10a8a058c3da80411cf218641418323024601ac036816900a6002c0588011016e0f0c09c8665166e353c63641399892353c59a40b787a20a7c19040118846143c278822907a2157400885ba81630e6c11580b6808309dc091804100da049c6378665189a002e70783630b6e002c05881c904e1010619c834b17b601043338b84806700bc19c8381085e108c019409b8816108c287842f0135027e262809b83d200ce1c68af6805f00cc0178f1f0ce219d431485711cbe18ac3c2402f805e00cc04d8956805f00cc0178955005e309c04f8670805f026c0178463006609dc20589450222397c48386311af2130c2bf881d038609c427384cf06c9027e01986291cbe27d2019c033013e136c0178eb715e609dc20584230a1e04e40888e0d120e0a0c262895a827327e44e084a9098a3a3a04fc02f0066013e57981dc806700cc14181230846143c217804f0ce2152c78f84c3013e246c1728918809f18a472f80330506244a019cdff0cea15c43158020805f00cc04d802e806700cc6138922806719dc2c08cab124500be486803309b600bc4cc8aa1124900be01982770816013c1ea802f027218e43158682809f136c0278dff0cea15c4315876e809f136c141891e8067102c37589ab12ce0774017899b009e1dcc4d7815f006500be13b840b0846143c1ea81390c7219c431584390a9613446c1802e827338045d483a7094e3a7a09bc3d914f9049629f813680e301c43a5802109b61d12038c74b0e7e04943a487450e8204e4010874715e638a439e807307020f5403841398e7e10043a141258e8a192c15c873f0e9600843a38eb71c521d0439e807307ea0e041a283d51e720eb208ac4c3022900863b680210e460494398812900bd049639d874d044604943b582731c72158c2ea8769038634cc5928e8280431d3411181d5044a008439d874d0e620a04098c28b00bb0ca467b40218e9a088c0ea822504be2b0c39d827909622cbc02485d70b2a01745b48c23032a079c3b1840508060082092c1250e4613140988731001a1d32098c76d024a1c8c10e87690552017a094c19f184504963b481199c9e017a08ac2871b4903be06f8ee681c7136c05140d384be0662068c167066902ee25d82c8801b14440064021804214c205cce03154d011625c8044816b0b440c740af88360dea053c279014d02b623385328153143c12b40a7896221ea052c96b09e2385a051c32914a902863bf8a1a813f261c47087d5123a026e0b2833480bf245c4c6809b11be027c02f87ce813f026c04f855311be02842548aa908de262a04fc09b11be0a0c5ba825f0446017c0bc8c9f0412323204dc8df0136260c16f822304d9026e4c6809b0a2a262204dc55305ad017e04d884309522aa44c5898d04be382402f84568137263404f8e0907ea026a050c273131214644c68d730ece0b7c55b896e813f097c4a8409b9732012204cc4e1151d02560888c3b05d1022e1628a68811309cc216857f1d6a22d4174842709e205fc69b8a9480730b341c38adf1b2e00e2040cd8904f22b5c2eb407f9c9e2632039c8d311fa240c044881f0962086c16d807f00e621f404088dc8113237425e819f11f23b943cf8ed88103136c012850b188d01fe46e83f509b6240a039c90311fa237412f822314520aa447f405f84be145c116805f022e3ca43174071898a0eb2037c3e900de06743ca406f87d21e541f283e90f1e1e043c4841f05a231ac38e83d30f161cac258827d00e218a41bb806f0b9229640928173151901c63c0878f0f12107c31c8ae10ee62bcc3cc406f883e18a41bb85c91b2e05cc5218127151901461198e74809f0b44325404984463a5a023c50b06ed00a601482de8087117c23c403f904a0a0c41a403581da379c556403387b2108c31b402f8a1e108c1c983d50a16294c7778e4b07e207a46eb814b014a15641b88b09079900b60e2826b145d00a648e8a8b11c1009e0368a3a804b009442989c7097a067c55389c8804b24b44e3821b004a22a4475828104f2144454785630986070c0e285471395009647589cd043e07541fa825f044a2b0c731400d84f2086c1428a8e800b12b40e28227063d000e0018cd1001a009c17f804e800700bc66c802517f200a45ad80230006320c0028cd5005a2a8c1d280ef19ae06fc65880330ace211c23d8bbf1aea11140f981190fe500ce0128bf9005e33641d2802d00522d6c0028cd50536008c0df8cb10006320c2478d9f05760ce41a08bbf161e048c09980330bed00be013802916b600340028cd5005a0c141808cd719a2028419d829b153d009e66d802719ae00a45ad8003190600b4551802f108e16d45df402f85be001466a8375006a00bc668829b0aca160c0384035804e124c66b4027800a33540178cd100522d6c0168dab004e15942c18ac10842336a017cac9001900a60068b93006a33640148cd7000a33540128bf9005a3344017829b06760e9415d85e9094205441f14035806a0032015c5e900a2034a014c0d1001b0034012854c801b334c614802919a6001466a829d06e630a417a802517f202ac01685f31ace0032014c3cb19b500365588cda800700340148bbf000600ac02388308057336c0068cd7086a02940028cd506ea) (ReplayFast.packedGroup 6 0x2409381e30a5a04b42a185dd15b10026004800702ba19ec10d806100ca0a1425880808013001c13d800100b2012c031806100ca145c10f80a7044a05f42ed828f04fe097c1168c610cca0962000c00900c6019c00086fb0056167c6bc8a230de500ae0048001000e1bec20286d504f6018c030812d02ba1a12000c02b0dfa000402c8553000e018c033806100f61b3c13d8edb08261bbc1ca862702ba1a1a03dc6d700c6019c1cb840500c2019413d80950c4e05740384001800e018c033806500f6191c2ad808700021bf42028a230d9e09ec25484988003001c02c855300f6191c2ad80870a8a19242bd8539009603e404486d3000203fc3714089800e01ec323855b010e13cc0318067080a1e8451183f909ca022405a82de81131b3413d84a906c9021e03180670e02288c37b407b80ce01940158a0d0e11001e03d855b000d01ee025807b0d29001e2e7800680f7018c0338a230d25002602580090d221a54043868d00b2012c09486968013002413d86d70057393c0f240098816018c033806100121b4c1fb86310af604b40af867e8013016403180670f5205942cf85431af217741fb800902521bf2004c07b0521001e025806300ca1a3c1748690800312a400480070002018c033806104f610441a481a5025e04b40ae802b057d0166025869b0db6018c0308703080a09ec02c804b0d36101403180670b3e35e41fc83970df10166096815d0d15012e02586c7009601642e7855b0e06012c031806714461be202cc6db00c60194174404b80960162043c28500c6019c1fb87871ca901ee14286b880b3016412f805900f6018c033806117a2039c634405980f6016403380650516021c04486a10d660a14675821f040a33f2044c059010e018c03282e90afe19dc04486bb184e1ada044c06300ca0ba42bf86770b9a05f404486ad1aa21aa2044c06100ca029a043c0630d461af436a86b504ea37d42bf86771d261b3a03dc05900f60194044808d010e01845e381331916023c35e81670cf9023e032808d0112021c0308bc7026a023c6e4828b0d6a0a1c677408f80b20234043806100ca02245e3813319160314141808e818b1ab435181670cf1023602c806300ca023435686a30d420ba43bf85d71c8e19e2046c08d00e61084360408d80b201ec04684210da6023e031806504ea09bc3bf85d7165d02360448087018a023404780e7826a3722046c0c5011a023a062c28511b1023e35a82830d650236030806504be2f02044c08701ce127c108820d0119021e043821100b2021c106808903a60644046cae703c90226043806300c2126c24f8089175e31cc4718c6f1666135c6334089810e0834044820511c6018c0308ba7036e2eaa044c087093e126c031808918e22ccc26a8c648113016403d8435011a022421086d2811b1084355408980c2019409c4087810e01940318c5f102e0164471822518ba135c62c408780c6019440b88e318ba082c26e8c5880f7018c03080650daa01cc35682e90b9a05f4053405980b2021c030806700ca2f1403d820f17a901ee033808700c20164044807b17b1022602c808700c2019c03282111789021e02c8089010e205c10580eb01cd021e02c881700c2019451c808704120a2c06281ff01d6145c539408780b2021a044c0890422083c04680c5157a039c2958eae811b01640318061175e2ec42a48bac811314540f2408780c201945e48bc70a922f0a03dc54917ad016603d81d5010e0234047806300ce019402c86d50dca1bec03984af08060ba404485cf09ca1ffa02cc06300ce018403280590bfa102436586bf0dc635ec174405980c601946f080590da60ba436040599af2018c03383f68097048c0438007011e018c0338065085e154c20b813b0ff2012c6578e35028e18040f8814b18b604d40998bff1912053c0a68cf508b2041402c816b16ce16b418685890f6233ca0a7c3eb0652090a0a5c7f90096154c6578332828f154c3fc804b195e051c1998dcc828f018403381470ff2012c71a81ef177607ac0de8bcc828f1fe40258e3503de07ac0318061028e2eac5d2820d035e2e9a0a3c7f901cd012e03380610916012c0738a408097122c03d8db5028e083c199804a828f122c6cd806514c637dc55f413b8aa6019c03080650276122c6fd8a39157236d46ce84548277154c71a814b027638d4253814f07ce051a0a7ce35094e29b40a3414d882e04cc1c58750829738a40f2414780c2019436486a50dbe1b7413c821b1d2a069209dcab3096e019c03080650d5e1b5c38480a70b72283209cc0a7024f385456c40f9823a122a05bc32f051902c63fd88ca813f281c60383b710dd026e58d81b31631024e6c88e03040501b61b4898080d730dc07c8b6c80a7097c713803680831c540af84e8806708746f1402f833e08f2008c011036606f4640401198ee06dc63a400b84ee102c211850f085e00bc19c84af0702027c04d84c70066295c6e38dd71cf20d941f88eab087a0f6414482830c3215140b187b5001609940938d81016e10241cc832b01261b44193400b8846102c01784af070210bc28782770672027c04d84c70066295c6eb8eab087a0f6414483f10a8a058c3da85431cf218641ea83d31b8e002c204834b025e0ae42ae829b01962c241e8832b0722024c1de86ed064d002e211840b005e)))) (q (q (ReplayFast.packedGroup 6 0x28a01dc089059a106401d8a6b07d2145c27f850705660d7c29d83ed099900ee044806f059a106401d83bf09f213fc28382b301d634ac01e81771a5201f201dc089059a36fc18d8315075e35ac10a80eb17d200ec23e8cb30999022625b8c991b220224051c2cd07d20c6a044c2cd083212dc1af832d193236440448d8f155a00ec44b808181020c52044c2cd096e32646c88089075e0c6a044c419033615542ef4081859a10641828a4e80df38bc01c405f8a0e01ba01bc031193d0016010800500be136c01b8937017a02044a18089035a1d4a044c005006e130c262894712922bcc5058af0810300dc0028e29128d017e4a28037800a0224051803711720084714808100be26fc4eb8af913ba0f5470b878480bf001405180211c52022401b88b900be021c4ee8db710c500de00280a3015e017c07180b3050a14441fa8e4f016e00dc43040b7850a0fd46db8f25136502ce0448005014602bc45b8e4f101e12c445383f50a162e0c39a40af9c52039a051c089117627d402f80a311f22192051c00513ea017c6db8e2d13f214ac25a8e3513b102260698004810f037c1f480af073e388201bc42f0e4e2164059808907b21b62002c9f70146268c02f8005033e2bb44e28e25095e142c47d804912950016002886911f600dc4fe81c5098a09d40518a2d134608740438e25092a125c56e864f132d021e43488fb006e27f40e280a3145a017c576805d032a22140eb894a800b00dc4fe84c510d223ec13a850b09c62714002805d117d00de02f80870a162714330805d00c200da043c8fb129621a410f8275014628b401081dd08ba12d404580b70386021a051c9f701460b3c01040a393ee028c22d81dc81473a344fb408f8986023a03dcaf30041017e051802100f6017c3f780f9128a088c4fa8e291c2202046dc83d30f0a277421d40f9917202044a28ead13ad028e4fb807b80f6067c051879f0041028e03d84bd033e3b64772407b80be008403d88690fea0184258821d1c3a271428583230c1e07745798d93134630840ca89a105720b141d58ccd1ba501ee010805f09b601ec75b8af30fca219c1fa80a30a162702051c02f06ee19c44f78f1f13f101ee01084db00be01ec41487bf017a24dc55b875280f701ec01084db0146017c07c88450fae26542588a5b023103e603d802109b6017c25780f90fb6142c62387af05521fc207cc4af09b603e402c85810233136c07c850b1dea311c14a81650e6a097c4a8878281f3034c4d888a71d5a009471489c081472b444ca84110fb501b601483870a3208b41f28d8f059a13fc03382b3022500e601c819a80bf017c3f7805f04f6251202fc05f1c9e1fc413d894680bf017c13e827b105d017e3d282790f7d01760308028806709cc748402180be00cc036855301f203fc79181170a82104c16f8021014600a448c87d1113601744b840a3805200cc07c806d028238d202fc03301ce01b202ec15d14ba176455240338052017c439828b023201b4019822500b9017e02f898505be108c036889b1232354453f86710fa2380405183291b6e0fd44b8883d07aa2f941d34105843e394a07fc32900d903e607c84bd00bd03e61128033005201b4439813080db2474036827311c101b648e8029113a088c0368a9081d70b341b040bb812200ba021c1a10fd900be07589e3097a067c0ee802f0f16394402182dd065230b2017c9b70a161df449e89e301d6077409488b3050a067c017899d11f22b4c3f484ab13cd00be4f180eb033e02ec0ee802f0f3e0ca2075c9e303ba217449e877d096203ac4ef82df09b626dc1fa8de481d712c449e827901d6160416f84db15ca26dc02c899c81d724f459788f2817b24bc49a80bd04be24c405e807f121d02f605e890e81cf154c1948356818b116c1c48486818711742a3820d15cd02f649a80bd1c5224c205ec929111600943a78ea71199010e1658042816b2bcc0144067845a019c03740ad89763922000c0011715029e000858480ff06ac22d807f08e614dc32c851904b62a0417b8d4a80ff029c16282d516de146422d80ad0cb2380c08b847100fe2252053c5190cb2380c08b82c505aa2dbc383845b0602149c6a580c3017a2c7c025407f817a08fa014c0d300fe017c0cf803300da00a203fc07f1846264203fc0a7184601fa053c22d0482376c6118659044a1ecc12782ab020102560d58e4c811f3a040ee408d86ae14ec5534089905e37ac430408788ba2b4c3258ecd032a0b447128d3e810327d471489ec80f70874111882e80df2e6c6974067832e06a40e8819280c736140b8406185a2019c06c8063073a0182033c2d11ca2067468d806593b602c40bc8da9044a326a031c2d1049a06747288063047602c40bc8da91615018e79e81dc80c3352c5b1404b80e21d743c082230095016628586248097381c545402b80de306a004cadd034a125c2b08996800f12a41bb40018012000436680590dae136c3644001801219fc00380010d4609f40318061081e033409785a30c1e2974367400980120004003827b00c6018433c815d00561a7455285d70b2604b420286aa8057001c00080090cf2057413d805900c6018412f802b0d5a186c29286a707a61aa420780cd07260ea46be812c805700040048679000e1ea42bd863f0c561aa2004c00704f6018c03080650436) (q (ReplayFast.packedGroup 6 0x19442b800d008622bc05a81dc8013016c00484c5005302f401387e104f601ec07c88ef1c82088c04c80488013016c013807b0a1600240148c190f72001c016c5d7044601da014c8db0013016c07c80270a1601ec60c800700b219c42bd80290f8a00b400481c3038a099c01f809b025e01a451b804280131314285804303ba393c41a8da9001100b607783468053009c03d80f90091009e07580e70052009c03780f910ae213c01f8da90a1638c2014c02701ce20d2013c02d017a01bc49380f91a4a236c0d28539004e016c26281c51a820012013c06f03aa014401381dd008614ac231822d0a32142401484b500fe2a9c534808b047604446e1402d80ce02dc13c806f00b61314016804b11de1034472404b80b609e403784c5005a019c29d80f911de23942858059009628d42c08b8306fe2b64039815b08a9019e13c821f03aa01bc028802701f2019c02d84c5005208b40168225009623bc47280590086160403c8dc503ba2b6471f8a69013e08ec05c8dc3018220da033c27900de014401380f90a56019c47788e500b200a4116858115b2056c0ee851908c6142469a890515a6022c6a5406784f203e459785d70efe023c1bb84e109ce041403389bc811f0774231851904f226ec28781050986023c134820d093901be03780508003143c2a5842900021782028c8850516039c6d4822500a1044606383a081f301940ee8da9096220d46dd84a900b6010c29684a70a5e2bcc0148813050a358c2e284c30bae19bc314831d000a2bd442f406580ca010a077c50f002d038e64f8b7316ca040c0768c0481c3061c00f40678386023a013c027095e1074493802701de03ac79b8dbb180e067c0fe8ca11c6628940e888a314ca00a2013c005083a105c20d80eb01de038403380bd124e009c4a940e181de03ac20b800508361074472807311de009e28580e1004d019e14180ef01d6001420d841d07fa019c07184e105c6153a071c3fd1bae038c4f4406780ce266a071c3fd06ca34cc6eb84eb01c503be0758417000a106c20e83fd0842254c4d38073004a0a0c28584af1cb103ae44680e791f2010a071c3fd0a7e351c6a28551098639f402d407980fe01e2070c3db009502de25a804281471c6c3c68afd0eb100ee05b803b0a2a35cc051802081771f9c3db87f704da1f0205bc04305a20082059c2d3162237ca052c3d908460a1405240b187d2008201dc0210076028e007838c8077028c16880b1140a255471384f5001e104c0778a27094e00bc4d487fd0f220a14111827b194a139c01d40b181460b44056ca051c4e145c46240a383ba0ca4622403599ca00d204fc1a315d5004e0098e9880c3136c0304009881a0022016c10505061384276802c813703340254095956e012a03dcefb00f63872044ccfd18c60fbc68140819672020408180f7165206cc5954081813606fc5f0407d9cce00ba03dc00f0041016e010805b00c2010a03ccd3d1b6101de77a804a80df0774014806d95e6010a033c50b0091016e02d800480cb393c0ee405b92162754200850b12be016c401809f0091016e4ea840112be0a0c76389ea80a3098467b404788c6083426582a280872564482822313ca3c9c545401d803a27ca01dc651049100d606f8edd182a38840da8ba31e2e3be2013c395080e0cfa00bc93b006a005c4168275119d005e49d894100762504013893f098a12a405e8017124206942b0802f1c9e02bc0ed8dc11271009e00b80430c9e248402387bd15a6067c2ab8051105a08940ed802680a306540cf8f431059011e4a084af096a14ac71a80e3127202f41c0805915a615f40ca819f105a076c6d18d8d09bd010e4a08921095e12d429580430f7a38d407180bd07ea011a021c941095e2ea405e803b89b6008201cce29005d00d6727802e802f01ec017400f802e0fa4572800f059a00d42df80df09b600141fd803908420a2c0bc803b0e5a094c43c815f07b232b201dc179007500e6145817900e62c1c01c803b8e3232a201cc0050ef2010c064811100623152015c28b110202ea00bc0390056005a01cc2cd049a141c1f282c70056003c7a280388057003c510819d08320b3406f83bf073e0e441e083d30056003c01a8123000a276c09080771a32387c0c2803b118e27941ff80e51d4e16647158d2d026e2fac61886c506e20e0c0dd403b80e6230c2af89e0802f003c4ed8261016205e4651400f81a6003c1c3803b002e019201dc19d002e003c1c382cd0832037c7048e1f077e155402d84ff0c820d6c090401b98fe314c1f78c7a802f003c1c382cd0832078438680e11ca2015406981790aaa3c4438c8220801f005c25f8c991b220b3420c800f010239ea007c017097e326403c8d9108320b34089806d0e1a006c1f4800e80370ee418980671ad5003e06c822d075e1c2c4ed800e802f005c044841900360cdc1f9401b80fa02241668095002e00ec166841906be03ac29b853b0036014420c80a3035201ba051c1891e1d01be2818519090d014616680511559006e0378a04802f01bc02e807d01120b3420c8017012a0d7a00bcf0301460e7403e82cd0a6e0d5400b8315003613ec11e82551e11006e29b822d1bdd005e00b801b056e1c2a051c07d01120b341b080959ad60c5203ec06f01120b346c8836108320ad46b580ad012a2812037c5bf1b7e) (ReplayFast.packedGroup 6 0x66007800d002a009445580a513690056010800f0032005c05e800d002a201c00d8a3f0c16170c7528814802b003c00c8017017a003425880270056201400a4027801e12c400b850f017a0f5c1c980e50036005451f827d0c16185430b8579079a0f3c085810d084610a4215804d013a05b405385a88037003c05e83f5081a02d400089248033003c0068019003612c410f8027005a36cc6b18039005e130c1fa807b018a311c28589b8805b003c452802d07ea103405a889e805b003c452850b09622e0c01c88b0804f003c00d821f096200640068027005a00ac00a8e368057003c1fa80b5001e0fd4000842f00561034450402d8a1e0a3c2ea8d3300ce153a015c00f004a00044564027843e019c548401b84460064112800d004e2034288801a804f003411280190a1e006a00ec00f15a61e7c6ab885500b2213200dc00f05162d5c1478c01158e2a3c2eb806f098a133c1bb8ad30f3e2154206884c8033003400c801b000209cc13c8820803709cc039401984e609e440280a5103500561c983d711a10046080806f006e3002007c00d002a10bc007805d00a60082007c02100f200541458019001e01a400a400f800a008403c80150516006c021800f086e0044064400f804201e400d8043002a003c43c83d9004e313c0b380350081006e010801505161cb403c8019803a10da008c079005a0044186801a802b008400c8b070056005403a8011012613e401d824c80570064583807508260044010802b0037006c1dc40198042004404d8019005d00760168011012613e401d83b8803713e404940198022008404d805d00860a2c0578090802b0044209807508b10046010853d00ee004400a80210a6a022c169801d003201fc06c83b11596142200cc00d00320074010807701be00ac021801100c2023c00d401d8042006403b802b001a010c008800f00c214f404783bb1a6200d400dc225055e03ac042807c8033008429e807700320b4c00d801d1619006e01082c305a6021c0078535011614ec06c83b101c1006600880210a7a01dc00ac3c11b7e0c5a008c077015e008417b80e3001e018429e8535011e022c03b805f044a3bfc0598015003208bc2848005065e037476e83c1010601bc008820d023e1c6400d81bd192232545d980bf190d004611280e30e32004206ec08f000a003403b8043044a008403083030762090406e805700522d82059c02100c214f403b8f211e2e02ca02fc02105ee003c29e808b0a7601dc0438eff0222017c77e4111802a065c745820d08a504160b388c081ff12e403d8e83008e127433740b18e5a38dc1ed8b06805700ac029c179001e00d2015c02b005a0eec27c80b080570b0c07182fd0055000e029800281f3062c001408d811a000a045c08b000503c611b800280ff08e4001407780ee000a015c02101e201fc0e580e3005503c6058817681df12a4500403f807e1e8a075c24b028603c476b40e980f62dc4582831481cf00a423b40d381a62dc2071c00102ed034e17b80208187023c0bc853d103103062e28710810b005c04287150eb501b61128205024a01b205cc53f01d1002e0058016816f00fc3ef409986120262057c02d05fa17c41ce83b8800302bc0004087810e0002029c053000102d657280008163389c00040a19c6a000204fce290001026e176800081333594000409587d60002049c5210001023e2a98000811b1474000408b8a36000203fc517000101ee28a800080f30fa400040778a3e000203ac3e7000101be11d800280db32bc0a2854100ea07da01cc039000101a6211887880c70034145405580aa380c031400b8e22002c3aa405d8162000201fc0bd00ba003403480251d5a009421183f5017a09ec399803f044610ea034c001001a01a400180ff1c5222b2034c001000603fc714877700ba02f413d815d18fa019e212800480cb000425e8553000603fc0cf83eb1455017605e827b136a003402dc001114a02f41118b8f1ac626e426180c3005d013e0188b30806f070459040038002034c145800100b6013c02e851502ee148c01b853b00ca000c1038cf7021207040498b7280cb069c0d981b91c0632ea02ec05b009e34540bb80370f1a108c0174029884a00a201bc05b006e038a02dc00d10fe016c0258a29044a01747348e03182d017600083570a7602e202dc00110fe045c0108a2909b608946ba8e690a2a0d5c0468a1908b6364c29d8183047e3c34045887080a32bcc56a879e809f008453a8000809703fc7914043805a3a8a01fc3d907ae0092016c41908260e34000853d0a4214540168ea9004100b6000853d0a4213e429480ff1e020152014c4210ef5009e1ec841f1959003606980008013000406980f2800f05e40fc8b388003000402187570002010c030805d1b52089413082ab104d0006000802700f603e400380bd044623bc014804914de130c27389d10bae02842a34007804e01ec07c850b000e1f1402487b8800f009c07c800700ca1e9c04a8016800f03e4567802c80030004004892703ba01b4010400180b61314032800d0a16016c013807b0f4e001c33880090042010c00087eb0fb22e4457987e514050006013807b001a142c02d80650f4e001c327867101f2010c6d484df0042175c004804f0dd2267c5c885c5153a0584000400d8012016c05e899b098a))) (q (ReplayFast.packedGroup 5 0xac0318881004d00ae071800d01f22b5412040278462332c7018212804b088c00980090a16003400a80cb004e0a2c012800f044600340158bef0dfe04fc20b841d160e02c443a8167087e09e40168b56805700346c8866b027a2c1c002810f02ce0ecc43c40278446004c00a8009019a00341458253191e040c0188b6a8027005400480cd019608947728027002600ac12084fb000602ea015c00d002a082400480cd1c06094c079802e802708940168012804f003400a80cb02ee05c400180f3011a13d427d802b0481004e006801501960894103828b0dea009c00981f31d7600be69180f70206013a009c00d0102004c07a4027844a364470181df149a01b409e4025804e00941184027802a032c0138241020203e45b88d910096034c5c48098804f003400a8e0301e6348c07e81c101ee013a012c03103e9002600780bd0446003c00a80cb004e3b9400688ab001e002405e802502ce0a1414985d51a6639540024009801e005406580010006023427a84fb0012090405b802b8142046c701802a804f003c00a80cb044a035c01080270006025427d8009141e00ae065802a804f003c06b8225001a00540658027011a13ec1208e0301e600ae03581071531009e007802b017a00940b3822501ae008400680150196009c6c8846d012603cc188830f061205dc5d98c971922324c73381b08057003c05e802502ce0fd406b8225007e05e454384b11705009e00780bd004a059c06b8225001a0054065802707a6041c54c809301862cfa013c00f01ae089412280bd004a059c00783f501ae089405e800d1c6e0a2c39c8d01158e35346478077094e21046a481788037003c05e83d7002d006668e80f70dc10056010801500320004032801b001e00e41eb89ce8037006400a8065012a0004006828b1102302407680ad1d3a00e200cc0190036003400a802b004d00b6006802b90fe393c4404027801e02f434c8016803700544a78e4f12990066006801900e62c1c0078015004a142c1fa800d0446006c6848e4f12fe0b3c4d2401b801e0094285827307ea171402485d501de34cc46089ff022a03fa00cc019001e003400d8877014a239a00dc00f001a09cc068805b136900660b386e7001e0fd400a83db0a16059c00c802f1c9e23c200cc27309b200ca00ac015004200341128019012a027c00d80ad0072039401383d7180603b461b4027801e0894006802717c6094471b8c00804f003c05e809f015a089400680ed00c60a14619401b802a0aba00cc0150032003c05e894d0152005a00cc00d002a006428582af0036204443580a510b5006e00783f5096209e462381051abd) (q (ReplayFast.packedGroup 4 0x2c0ff838d01d20ac423f8afb003e031c0028029011207045bd400b801e0fd40048071001a1cb438783770bae17140054011807a0034289805700a20082003c00f001a000c004872d0516081c0808ad500020fd4037802b002201c4003810918662b1c5b58c8f179602ac0a48023012e04ac0678da10b1239fc2b98cb6800f003c00680090e5a0a2c103810115aa00041fa806f005608340238a49033e1e4c0a287750e1e0ddc2eb80c1023a19ca001c009001a1cb400780090026001c3ba8225002a005c6c88e03040a082c022824104021e4c27d8eb9000602e405140178026001c004879100260004104800901ce001200ac013000e00240378dbf0f2201ec071800116721c6406d80d504163c12003c2251dca067c7328e0b11f236fc27b8003000d004e004800d0e5a0a2c0098001001200140148d03036e337a009c00d001201c400982730e6e088c5c78d630ac61e5c2618f3f0f21004e3ac800980c6002400680f300420054065800d005a08945ab887f1102087450c80e30482380c5f740098026005400680cb0012000c04684fb002e03cc07d4017803600c402a8ca68013004c00d800d01e6004c00b8015001a002400c80e5004a00c40bb8c1c8033003c1fa8019111d009600a8177005d004e00a800d0196088c009802501c6) (ReplayFast.packedGroup 2 0x340798009001a000c10680710e5a0a2c10380011b22012c70181fb198a0424390871f04e60a3c6b184c50e52160400e40018006081c006828b00121cb40808007007a00440078009001a1cb414582070202067c3ba8ad50306011c3c9800100f603c40e6820d0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20839 : (runProg 6 (evenMask 217) (s20839,get4 s20839 0) p20839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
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
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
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
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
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
  have good : Claims4 f s20839 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5049 u51 51) u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1127 u94 94),(R Z5839 u50 50),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u62 Z2354 62),Z7119,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3677⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5426 u51 51) u93 93),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1554,(R Z6284 u111 111),Z1554,Z1554⟩,⟨Z2656,Z7412,Z2656,Z2656⟩,(R (R Z4003 u36 36) u76 76)⟩,⟨⟨Z555,(R Z5568 u93 93),Z555,Z555⟩,⟨Z1846,Z6714,Z1846,Z1846⟩,⟨(R u121 Z2960 121),Z7701,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4635 u109 109)⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5685 u36 36) u60 60) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u56 Z2044 56),Z6858,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3388,(R (R (R Z4874 u60 60) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5230 u51 51) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1199 20),Z5988,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u63 Z2404 63),Z7203,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3727⟩,⟨⟨(R u7 Z341 7),(R Z5459 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1677 1),Z6408,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2766,(R Z7449 u28 28),Z2766,Z2766⟩,(R Z4199 u93 93)⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R Z5599 u96 96) u107 107),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1885,Z6739,Z1885,Z1885⟩,⟨(R (R Z3118 u116 116) u122 122),Z7790,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,(R (R Z4771 u76 76) u96 96)⟩,⟨⟨Z909,(R Z5725 u109 109),Z909,Z909⟩,⟨(R (R Z2131 u107 107) u109 109),Z6912,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3452,Z4926⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5258,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6080,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2491,Z7261,Z2491,Z2491⟩,Z3801⟩,⟨⟨(R u65 Z424 65),(R Z5488 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1738 u36 36) u50 50),Z6492,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R Z2821 u120 120),(R Z7536 u111 111),(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5623 u60 60) u96 96) u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1931,(R Z6783 u28 28),Z1931,Z1931⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z4817 u76 76) u93 93) u107 107)⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R (R Z5763 u51 51) u109 109),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R Z2188 u122 122),(R Z6972 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3534,(R (R Z4985 u50 50) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5285 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6184,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u121 Z2542 121),(R Z7343 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3874⟩,⟨⟨(R u90 Z486 90),(R (R (R Z5530 u36 36) u60 60) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1760,Z6576,Z1760,Z1760⟩,⟨(R u57 Z2933 57),Z7604,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4495 u36 36) u51 51)⟩,⟨⟨Z772,(R Z5653 u36 36),Z772,Z772⟩,⟨Z1972,(R Z6815 u111 111),Z1972,Z1972⟩,Z3335,(R (R (R Z4840 u36 36) u76 76) u107 107)⟩,⟨⟨Z1098,(R (R Z5800 u60 60) u107 107),Z1098,Z1098⟩,⟨(R (R Z2267 u36 36) u60 60),Z7039,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3620,(R Z5019 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5210 u36 36),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5864 u51 51) u60 60),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u62 Z2362 62),Z7141,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3696⟩,⟨⟨(R u7 Z304 7),(R Z5432 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u63 Z1569 63),Z6308,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2663 u116 116),Z7428,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4031 u51 51) u76 76)⟩,⟨⟨Z564,(R (R (R Z5579 u51 51) u60 60) u93 93),Z564,Z564⟩,⟨Z1853,Z6720,Z1853,Z1853⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7715 u111 111),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4679 u50 50)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5693 u36 36) u50 50) u51 51),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6887,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3415,(R (R (R Z4881 u60 60) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5236 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1253 57),Z6012,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u63 Z2418 63),(R Z7217 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3735⟩,⟨⟨Z387,Z5466,Z387,Z387⟩,⟨(R u65 Z1694 65),Z6428,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7458 u111 111),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4219 u107 107)⟩,⟨⟨Z657,(R (R Z5608 u96 96) u107 107),Z657,Z657⟩,⟨Z1895,Z6750,Z1895,Z1895⟩,(R (R Z3123 u116 116) u122 122),(R (R Z4778 u50 50) u76 76)⟩,⟨⟨Z958,(R (R Z5738 u50 50) u51 51),Z958,Z958⟩,⟨Z2159,Z6920,Z2159,Z2159⟩,Z3469,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5262 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1364 u28 28),Z6104,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2498,(R Z7275 u111 111),Z2498,Z2498⟩,Z3809⟩,⟨⟨Z436,(R (R (R Z5509 u36 36) u93 93) u96 96),Z436,Z436⟩,⟨Z1744,Z6500,Z1744,Z1744⟩,⟨(R u63 Z2839 63),(R Z7578 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4423 u36 36) u96 96)⟩,⟨⟨(R u7 Z710 7),(R (R Z5628 u96 96) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1949,(R Z6790 u111 111),Z1949,Z1949⟩,(R u63 Z3231 63),(R (R Z4822 u76 76) u93 93)⟩,⟨⟨(R Z1046 u23 23),(R Z5769 u51 51),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2198,Z6981,Z2198,Z2198⟩,Z3591,(R Z4992 u36 36)⟩⟩,⟨⟨⟨Z247,(R (R Z5290 u60 60) u109 109),Z247,Z247⟩,⟨Z1464,Z6212,Z1464,Z1464⟩,⟨(R u121 Z2550 121),(R Z7356 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3878⟩,⟨⟨Z515,(R (R Z5543 u93 93) u109 109),Z515,Z515⟩,⟨Z1764,Z6597,Z1764,Z1764⟩,⟨(R u57 Z2939 57),Z7653,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4545 u60 60)⟩,⟨⟨Z779,(R (R Z5663 u36 36) u107 107),Z779,Z779⟩,⟨Z1976,(R Z6829 u28 28),Z1976,Z1976⟩,Z3353,(R (R (R Z4844 u36 36) u51 51) u76 76)⟩,⟨⟨Z1103,(R (R (R Z5809 u51 51) u60 60) u107 107),Z1103,Z1103⟩,⟨Z2282,Z7049,Z2282,Z2282⟩,Z3637,(R (R Z5024 u51 51) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5216 u50 50),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5956,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u62 Z2368 62),Z7158,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3712⟩,⟨⟨(R u7 Z315 7),(R (R Z5437 u50 50) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6348,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2735,Z7436,Z2735,Z2735⟩,(R Z4071 u96 96)⟩,⟨⟨Z609,(R (R (R Z5589 u36 36) u96 96) u107 107),Z609,Z609⟩,⟨Z1862,Z6727,Z1862,Z1862⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7736 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5700 u36 36) u51 51) u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,Z3424,(R (R (R Z4889 u50 50) u51 51) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5240 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6040,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2459,(R Z7235 u111 111),Z2459,Z2459⟩,Z3741⟩,⟨⟨(R u1 Z401 1),(R Z5474 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1701 65),Z6452,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7491 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4235 u51 51)⟩,⟨⟨Z679,(R (R Z5612 u51 51) u96 96),Z679,Z679⟩,⟨(R (R Z1920 u69 69) u103 103),Z6755,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u62 Z3193 62),(R (R Z4801 u36 36) u76 76)⟩,⟨⟨(R u20 Z973 20),(R (R Z5753 u107 107) u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2171,Z6931,Z2171,Z2171⟩,Z3475,(R (R Z4966 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5269 u109 109),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1373,Z6124,Z1373,Z1373⟩,⟨(R Z2502 u111 111),(R Z7291 u111 111),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3829⟩,⟨⟨Z462,(R (R (R Z5513 u93 93) u96 96) u109 109),Z462,Z462⟩,⟨Z1752,Z6516,Z1752,Z1752⟩,⟨(R u56 Z2881 56),(R Z7589 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R (R Z4437 u96 96) u109 109)⟩,⟨⟨(R u7 Z719 7),(R Z5634 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1957,(R Z6796 u28 28),Z1957,Z1957⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨Z1056,(R (R Z5777 u50 50) u60 60),Z1056,Z1056⟩,⟨Z2215,(R Z6995 u28 28),Z2215,Z2215⟩,Z3596,(R (R Z4997 u36 36) u51 51)⟩⟩,⟨⟨⟨Z269,(R (R Z5418 u93 93) u96 96),Z269,Z269⟩,⟨(R Z1472 u61 61),Z6240,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2605,Z7391,Z2605,Z2605⟩,Z3882⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z5553 u50 50) u93 93) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1789 u36 36) u51 51),Z6652,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R u57 Z2947 57),Z7659,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4571 u51 51)⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R Z5667 u36 36) u51 51),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R u7 Z1987 7),Z6838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3373,(R (R Z4853 u50 50) u76 76)⟩,⟨⟨Z1112,(R Z5819 u109 109),Z1112,Z1112⟩,⟨Z2313,Z7073,Z2313,Z2313⟩,Z3645,(R (R Z5031 u51 51) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5225 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,Z5972,Z1182,Z1182⟩,⟨(R u126 Z2391 126),Z7191,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3718⟩,⟨⟨(R u7 Z337 7),(R (R Z5445 u36 36) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1663 1),Z6368,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2744 u61 61),Z7440,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4103 u51 51)⟩,⟨⟨Z625,(R (R (R Z5593 u36 36) u51 51) u96 96),Z625,Z625⟩,⟨(R Z1869 u116 116),Z6734,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z3059 121),Z7778,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4745 u50 50) u76 76)⟩,⟨⟨Z897,(R Z5712 u51 51),Z897,Z897⟩,⟨(R u57 Z2097 57),Z6905,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3439,(R (R (R Z4896 u51 51) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5249 u36 36) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1317 90),Z6056,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2475 u64 64),(R Z7245 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3759⟩,⟨⟨(R u65 Z415 65),(R (R Z5482 u50 50) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,⟨(R u126 Z2807 126),Z7513,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4339 u109 109)⟩,⟨⟨Z689,(R (R Z5618 u96 96) u107 107),Z689,Z689⟩,⟨Z1924,Z6779,Z1924,Z1924⟩,(R u126 Z3198 126),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R Z5757 u107 107),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z2183 u122 122),Z6950,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3527,(R (R Z4977 u60 60) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5277 u107 107) u109 109),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1390,(R Z6157 u111 111),Z1390,Z1390⟩,⟨Z2506,Z7332,Z2506,Z2506⟩,Z3861⟩,⟨⟨(R u90 Z476 90),(R (R Z5517 u93 93) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1756,(R Z6536 u28 28),Z1756,Z1756⟩,⟨(R u56 (R u52 Z2890 52) 56),(R Z7593 u28 28),(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩,(R (R Z4451 u51 51) u96 96)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5641 u50 50) u60 60) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1963,Z6807,Z1963,Z1963⟩,Z3319,(R (R (R Z4833 u51 51) u76 76) u96 96)⟩,⟨⟨Z1079,(R (R (R Z5791 u51 51) u107 107) u109 109),Z1079,Z1079⟩,⟨Z2249,Z7026,Z2249,Z2249⟩,Z3616,(R Z5010 u60 60)⟩⟩,⟨⟨⟨Z292,(R (R Z5422 u93 93) u107 107),Z292,Z292⟩,⟨(R u62 Z1515 62),(R Z6256 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2611 u122 122),Z7402,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z3983 u76 76)⟩,⟨⟨Z548,(R (R Z5562 u93 93) u109 109),Z548,Z548⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z6680 u111 111),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2956 121),(R Z7696 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4615 u60 60) u107 107)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z5675 u36 36) u51 51) u107 107),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u7 Z1995 7),Z6852,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3382,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨Z1121,(R (R Z5828 u51 51) u109 109),Z1121,Z1121⟩,⟨(R Z2320 u61 61),(R Z7097 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3663,(R Z5037 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5052 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1128 u94 94),(R (R Z5845 u51 51) u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u62 Z2356 62),Z7124,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3689⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5427 u93 93),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u63 Z1557 63),Z6292,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2659,(R Z7413 u28 28),Z2659,Z2659⟩,(R Z4007 u76 76)⟩,⟨⟨Z557,(R (R Z5570 u60 60) u93 93),Z557,Z557⟩,⟨Z1848,Z6717,Z1848,Z1848⟩,⟨(R u121 Z2961 121),(R Z7702 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4643 u60 60) u109 109)⟩,⟨⟨(R u65 Z840 65),(R (R Z5687 u36 36) u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u56 Z2050 56),Z6869,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3390,(R (R Z4876 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5231 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5992 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u63 Z2407 63),Z7204,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3729⟩,⟨⟨(R u7 Z342 7),(R Z5462 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1678 1),(R Z6412 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2767,(R (R Z7450 u28 28) u111 111),Z2767,Z2767⟩,(R Z4203 u96 96)⟩,⟨⟨Z652,(R (R Z5602 u50 50) u96 96),Z652,Z652⟩,⟨Z1888,Z6744,Z1888,Z1888⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7791 u111 111),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R (R Z4772 u36 36) u76 76)⟩,⟨⟨(R u90 Z910 90),(R (R Z5730 u60 60) u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2136,Z6913,Z2136,Z2136⟩,Z3454,Z4927⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5259 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6089 u111 111),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2493,(R Z7262 u111 111),Z2493,Z2493⟩,Z3803⟩,⟨⟨(R u65 Z428 65),(R Z5492 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1740,(R Z6493 u28 28),Z1740,Z1740⟩,⟨Z2825,Z7538,Z2825,Z2825⟩,(R (R Z4403 u51 51) u93 93)⟩,⟨⟨(R Z703 u94 94),(R (R Z5625 u96 96) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1937,Z6784,Z1937,Z1937⟩,(R u63 Z3228 63),(R (R (R Z4818 u76 76) u93 93) u109 109)⟩,⟨⟨Z1023,(R Z5764 u109 109),Z1023,Z1023⟩,⟨Z2191,Z6973,Z2191,Z2191⟩,Z3572,(R (R Z4986 u51 51) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5286 u50 50) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1455,Z6188,Z1455,Z1455⟩,⟨(R u121 Z2544 121),Z7344,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3875⟩,⟨⟨(R Z488 u76 76),(R (R Z5534 u93 93) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1761,Z6580,Z1761,Z1761⟩,⟨(R u57 Z2935 57),(R Z7633 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4523 u109 109)⟩,⟨⟨Z773,(R (R Z5657 u36 36) u50 50),Z773,Z773⟩,⟨Z1973,Z6817,Z1973,Z1973⟩,Z3341,(R (R (R Z4841 u36 36) u76 76) u109 109)⟩,⟨⟨Z1100,(R (R (R Z5802 u50 50) u51 51) u107 107),Z1100,Z1100⟩,⟨(R (R Z2268 u36 36) u60 60),Z7042,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3632,(R (R Z5021 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5874,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u62 Z2364 62),(R Z7142 u111 111),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3707⟩,⟨⟨(R u7 Z306 7),(R Z5433 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),Z6316,(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2665,(R Z7431 u111 111),Z2665,Z2665⟩,(R (R Z4043 u60 60) u76 76)⟩,⟨⟨(R Z569 u28 28),(R (R Z5582 u60 60) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1855,Z6723,Z1855,Z1855⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7727 u111 111),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4695 u51 51)⟩,⟨⟨(R u65 Z851 65),(R (R Z5694 u36 36) u50 50),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6888,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3417,(R (R Z4883 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5237 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1254 57),(R Z6020 u111 111),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 Z2420 63),Z7218,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3737⟩,⟨⟨(R u1 Z389 1),(R Z5467 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1695 65),Z6432,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2780 62),Z7482,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4223 u109 109)⟩,⟨⟨Z663,(R (R Z5609 u96 96) u109 109),Z663,Z663⟩,⟨Z1897,Z6751,Z1897,Z1897⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R u87 Z961 87),(R (R Z5741 u50 50) u60 60),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2161,Z6921,Z2161,Z2161⟩,Z3470,(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5263 u51 51),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1368,Z6108,Z1368,Z1368⟩,⟨Z2499,Z7278,Z2499,Z2499⟩,Z3823⟩,⟨⟨Z440,(R (R Z5510 u93 93) u96 96),Z440,Z440⟩,⟨Z1746,Z6504,Z1746,Z1746⟩,⟨(R u87 Z2864 87),Z7579,(R u87 Z2864 87),(R u87 Z2864 87)⟩,(R Z4427 u96 96)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5630 u60 60) u96 96) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1950,Z6793,Z1950,Z1950⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4824 u60 60) u76 76) u93 93)⟩,⟨⟨(R Z1047 u23 23),Z5770,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2207,Z6983,Z2207,Z2207⟩,Z3593,(R (R Z4993 u36 36) u107 107)⟩⟩,⟨⟨⟨Z265,(R Z5292 u50 50),Z265,Z265⟩,⟨(R Z1469 u61 61),(R Z6224 u111 111),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u121 Z2551 121),(R Z7367 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3879⟩,⟨⟨Z519,(R Z5544 u93 93),Z519,Z519⟩,⟨Z1765,Z6600,Z1765,Z1765⟩,⟨(R u57 Z2940 57),Z7654,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4547 u60 60)⟩,⟨⟨Z780,(R (R Z5664 u36 36) u109 109),Z780,Z780⟩,⟨(R u7 Z1981 7),Z6830,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3355,(R (R Z4845 u36 36) u76 76)⟩,⟨⟨Z1106,(R (R Z5812 u60 60) u107 107),Z1106,Z1106⟩,⟨Z2285,(R Z7050 u111 111),Z2285,Z2285⟩,Z3641,(R (R Z5027 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5220 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5960,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u126 Z2386 126),(R Z7171 u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3713⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5438 u51 51) u96 96),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6352,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2738,Z7437,Z2738,Z2738⟩,(R Z4087 u107 107)⟩,⟨⟨Z620,(R (R (R Z5590 u36 36) u96 96) u109 109),Z620,Z620⟩,⟨Z1866,Z6730,Z1866,Z1866⟩,⟨(R u57 Z3034 57),(R Z7737 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4739 u36 36) u76 76)⟩,⟨⟨Z859,(R (R Z5703 u36 36) u60 60),Z859,Z859⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3425,(R (R Z4890 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5241 u50 50) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),Z6044,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2461,Z7239,Z2461,Z2461⟩,Z3754⟩,⟨⟨(R u1 Z404 1),(R (R Z5476 u51 51) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1703 65),Z6460,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2792 62),Z7500,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4315 u93 93)⟩,⟨⟨Z680,(R Z5613 u96 96),Z680,Z680⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z6760,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4803 u76 76)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R Z5754 u107 107),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2173,Z6935,Z2173,Z2173⟩,Z3517,(R (R Z4967 u36 36) u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5270,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1375,Z6128,Z1375,Z1375⟩,⟨(R Z2503 u111 111),Z7293,(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3830⟩,⟨⟨(R Z464 u26 26),(R (R Z5514 u93 93) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1753,Z6520,Z1753,Z1753⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z7590 u28 28),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,(R (R Z4439 u96 96) u109 109)⟩,⟨⟨(R u7 Z720 7),(R (R Z5636 u60 60) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1959,Z6797,Z1959,Z1959⟩,(R u126 Z3302 126),(R (R (R Z4830 u76 76) u96 96) u109 109)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5781 u51 51) u60 60),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2242,Z7001,Z2242,Z2242⟩,Z3613,(R Z4998 u36 36)⟩⟩,⟨⟨⟨Z270,(R (R Z5419 u36 36) u93 93),Z270,Z270⟩,⟨(R u62 Z1504 62),Z6244,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7396 u111 111),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3883⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R Z5554 u51 51) u93 93) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R (R Z1790 u36 36) u51 51),(R Z6664 u111 111),(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7661,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4595 u107 107)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z5672 u36 36) u107 107) u109 109),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1990 7),(R Z6839 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3375,(R (R Z4857 u60 60) u76 76)⟩,⟨⟨Z1114,(R (R Z5821 u60 60) u109 109),Z1114,Z1114⟩,⟨(R Z2316 u61 61),Z7078,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3647,(R Z5032 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5226 u93 93) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1193 20),Z5976,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u126 Z2393 126),(R Z7192 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3719⟩,⟨⟨(R u7 Z338 7),(R (R Z5449 u36 36) u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1666 1),Z6380,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2755,(R Z7441 u111 111),Z2755,Z2755⟩,(R Z4115 u60 60)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5594 u36 36) u96 96),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R Z1870 u116 116),Z6735,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3104,(R Z7779 u111 111),Z3104,Z3104⟩,(R (R Z4746 u51 51) u76 76)⟩,⟨⟨(R u90 Z899 90),(R Z5715 u60 60),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u57 Z2099 57),Z6906,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3443,(R (R Z4899 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5252 u36 36) u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1328 90),Z6057,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2477 u64 64),(R Z7248 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3762⟩,⟨⟨(R u65 Z418 65),(R (R Z5483 u51 51) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1734 u36 36),Z6476,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2815 126),(R Z7522 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4343⟩,⟨⟨Z693,(R (R (R Z5619 u50 50) u96 96) u107 107),Z693,Z693⟩,⟨Z1925,Z6780,Z1925,Z1925⟩,(R u126 Z3201 126),(R (R (R Z4814 u36 36) u76 76) u93 93)⟩,⟨⟨(R u20 Z982 20),(R (R Z5759 u60 60) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2185 u122 122),Z6953,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3528,(R (R Z4979 u36 36) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5279 u50 50) u107 107),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1391,Z6168,Z1391,Z1391⟩,⟨(R u121 Z2535 121),Z7337,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3866⟩,⟨⟨(R u90 Z483 90),(R (R (R Z5519 u60 60) u93 93) u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1757,(R (R Z6560 u28 28) u111 111),Z1757,Z1757⟩,⟨(R u56 (R u52 Z2891 52) 56),(R (R Z7594 u28 28) u111 111),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩,(R (R Z4463 u60 60) u96 96)⟩,⟨⟨Z758,(R (R Z5643 u51 51) u96 96),Z758,Z758⟩,⟨Z1966,(R Z6808 u28 28),Z1966,Z1966⟩,Z3322,(R (R Z4834 u76 76) u96 96)⟩,⟨⟨Z1082,(R (R (R Z5794 u60 60) u107 107) u109 109),Z1082,Z1082⟩,⟨Z2255,(R Z7028 u111 111),Z2255,Z2255⟩,Z3617,(R Z5013 u109 109)⟩⟩,⟨⟨⟨Z293,(R (R Z5423 u93 93) u109 109),Z293,Z293⟩,⟨(R u62 Z1516 62),Z6260,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7405,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R Z3991 u76 76)⟩,⟨⟨Z550,(R (R (R Z5564 u60 60) u93 93) u109 109),Z550,Z550⟩,⟨(R (R Z1815 u67 67) u107 107),Z6688,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2957 121),Z7697,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4623 u109 109)⟩,⟨⟨Z811,(R (R Z5676 u36 36) u107 107),Z811,Z811⟩,⟨(R u7 Z1996 7),(R Z6853 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3384,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z5830 u51 51) u60 60) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2321 u61 61),Z7098,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3670,(R Z5040 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5208 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5855 u50 50) u51 51) u60 60),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u62 Z2358 62),(R Z7128 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3690⟩,⟨⟨(R Z298 u69 69),(R (R Z5429 u60 60) u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u63 Z1560 63),Z6304,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2660 u116 116),Z7414,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4023 u76 76)⟩,⟨⟨Z559,(R (R (R Z5575 u50 50) u60 60) u93 93),Z559,Z559⟩,⟨Z1849,Z6718,Z1849,Z1849⟩,⟨(R u121 Z2962 121),Z7704,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4655 u51 51)⟩,⟨⟨(R u65 Z843 65),(R (R Z5688 u36 36) u51 51),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2052 u36 36),(R Z6875 u111 111),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3405,(R (R (R Z4877 u50 50) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5233 u60 60) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),Z5996,(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u63 Z2413 63),Z7206,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3732⟩,⟨⟨(R u7 Z343 7),(R Z5464 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1689 65),Z6416,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2770,Z7456,Z2770,Z2770⟩,(R Z4207 u36 36)⟩,⟨⟨Z653,(R (R Z5603 u51 51) u96 96),Z653,Z653⟩,⟨Z1893,(R Z6745 u111 111),Z1893,Z1893⟩,⟨(R Z3120 u122 122),Z7793,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4773 u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5733 u51 51),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2151,Z6918,Z2151,Z2151⟩,Z3456,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5260 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1358,(R Z6092 u111 111),Z1358,Z1358⟩,⟨Z2495,Z7266,Z2495,Z2495⟩,Z3806⟩,⟨⟨(R u65 Z430 65),(R (R Z5494 u50 50) u51 51),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1741,(R Z6496 u28 28),Z1741,Z1741⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7561 u111 111),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R Z4413 u60 60) u93 93)⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5626 u50 50) u96 96) u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1945,Z6788,Z1945,Z1945⟩,(R u63 Z3229 63),(R (R (R Z4820 u50 50) u76 76) u93 93)⟩,⟨⟨Z1032,(R (R Z5766 u60 60) u109 109),Z1032,Z1032⟩,⟨Z2194,Z6976,Z2194,Z2194⟩,Z3575,(R (R Z4989 u60 60) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5287 u51 51) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1459,Z6192,Z1459,Z1459⟩,⟨(R u121 Z2547 121),Z7348,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3876⟩,⟨⟨Z503,(R (R Z5540 u60 60) u93 93),Z503,Z503⟩,⟨Z1762,Z6584,Z1762,Z1762⟩,⟨(R u57 Z2936 57),Z7634,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4527⟩,⟨⟨Z774,(R (R Z5658 u36 36) u51 51),Z774,Z774⟩,⟨Z1974,Z6818,Z1974,Z1974⟩,Z3351,(R (R Z4842 u36 36) u76 76)⟩,⟨⟨Z1101,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1101,Z1101⟩,⟨Z2279,(R Z7043 u28 28),Z2279,Z2279⟩,Z3633,(R Z5022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5213 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5918,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u62 Z2365 62),Z7146,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3708⟩,⟨⟨(R u7 Z307 7),(R (R Z5434 u96 96) u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1614,(R Z6337 u111 111),Z1614,Z1614⟩,⟨Z2719,(R Z7434 u28 28),Z2719,Z2719⟩,Z4063⟩,⟨⟨(R Z570 u28 28),(R (R Z5587 u36 36) u96 96),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1857,Z6725,Z1857,Z1857⟩,⟨Z3018,(R Z7733 u28 28),Z3018,Z3018⟩,(R (R Z4703 u51 51) u60 60)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5696 u36 36) u50 50) u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6890,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3420,(R (R Z4884 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5238 u96 96) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6028,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2423,Z7223,Z2423,Z2423⟩,Z3738⟩,⟨⟨(R u1 Z392 1),(R Z5468 u51 51),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),(R Z6440 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2781 62),(R Z7483 u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4227⟩,⟨⟨Z676,(R Z5610 u96 96),Z676,Z676⟩,⟨Z1903,Z6753,Z1903,Z1903⟩,(R u62 Z3191 62),(R (R Z4799 u76 76) u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5745 u51 51) u60 60),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2164,Z6923,Z2164,Z2164⟩,Z3471,(R Z4954 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5264,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1369,Z6112,Z1369,Z1369⟩,⟨Z2500,(R Z7284 u111 111),Z2500,Z2500⟩,Z3826⟩,⟨⟨Z453,(R (R Z5511 u93 93) u96 96),Z453,Z453⟩,⟨Z1749,Z6508,Z1749,Z1749⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z7585 u111 111),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,(R Z4431 u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z5632 u50 50) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1951,Z6794,Z1951,Z1951⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4826 u36 36) u76 76) u96 96)⟩,⟨⟨(R Z1049 u23 23),(R Z5772 u60 60),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2212,Z6986,Z2212,Z2212⟩,Z3594,(R (R Z4994 u36 36) u109 109)⟩⟩,⟨⟨⟨Z267,(R (R Z5305 u51 51) u60 60),Z267,Z267⟩,⟨(R Z1470 u61 61),Z6232,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2556,(R Z7380 u111 111),Z2556,Z2556⟩,Z3880⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5547 u93 93),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1787 u36 36),Z6632,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2941 57),Z7656,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4557 u109 109)⟩,⟨⟨Z782,(R Z5665 u36 36),Z782,Z782⟩,⟨(R u7 Z1984 7),Z6835,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3359,(R (R (R Z4847 u36 36) u60 60) u76 76)⟩,⟨⟨Z1108,(R (R Z5817 u50 50) u109 109),Z1108,Z1108⟩,⟨(R (R Z2290 u76 76) u107 107),Z7059,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3642,(R Z5029 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5222 u93 93) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5964,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u126 Z2388 126),Z7173,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3715⟩,⟨⟨(R u7 Z335 7),(R Z5439 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6356,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2741 u61 61),Z7438,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4091 u109 109)⟩,⟨⟨Z621,(R (R Z5591 u36 36) u96 96),Z621,Z621⟩,⟨(R Z1867 u116 116),Z6731,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z3046 121),(R (R Z7738 u28 28) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z864,(R Z5709 u109 109),Z864,Z864⟩,⟨(R u57 Z2089 57),Z6896,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3427,(R (R (R Z4892 u50 50) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5245 u60 60) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),Z6048,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2463,Z7241,Z2463,Z2463⟩,Z3756⟩,⟨⟨(R u1 Z405 1),(R Z5477 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1704 65),Z6464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2803 126),Z7503,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4319 u96 96)⟩,⟨⟨Z683,(R (R Z5615 u60 60) u96 96),Z683,Z683⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z6761 u111 111),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u126 Z3195 126),(R (R Z4805 u76 76) u109 109)⟩,⟨⟨(R u20 Z976 20),(R (R Z5755 u50 50) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2177,Z6937,Z2177,Z2177⟩,Z3519,(R (R Z4971 u93 93) u109 109)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z5273,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1376,Z6136,Z1376,Z1376⟩,⟨(R Z2504 u111 111),Z7298,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3833⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5515 u50 50) u93 93) u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1754,(R Z6524 u111 111),Z1754,Z1754⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z7591 u28 28),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,(R Z4443 u96 96)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5638 u50 50) u51 51) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1960,Z6802,Z1960,Z1960⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R Z4831 u76 76) u96 96)⟩,⟨⟨Z1076,(R Z5784 u60 60),Z1076,Z1076⟩,⟨Z2243,Z7003,Z2243,Z2243⟩,Z3614,(R (R Z5000 u36 36) u60 60)⟩⟩,⟨⟨⟨Z290,(R Z5420 u93 93),Z290,Z290⟩,⟨(R u62 Z1509 62),Z6248,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7398,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3885⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5559 u93 93) u109 109),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R Z1791 u51 51),Z6672,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u121 Z2954 121),Z7674,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4603 u51 51) u107 107)⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5673 u36 36) u107 107),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u7 Z1992 7),(R Z6844 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3376,(R (R Z4862 u50 50) u76 76)⟩,⟨⟨Z1115,(R (R (R Z5823 u50 50) u51 51) u109 109),Z1115,Z1115⟩,⟨(R Z2318 u61 61),Z7086,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3651,(R (R Z5034 u60 60) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5227 u93 93) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5980,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u126 Z2394 126),Z7193,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3722⟩,⟨⟨(R u7 Z339 7),(R (R Z5452 u36 36) u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1672 1),Z6400,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2761,Z7443,Z2761,Z2761⟩,Z4195⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R Z5596 u36 36) u60 60) u96 96),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1871,Z6737,Z1871,Z1871⟩,⟨Z3107,Z7787,Z3107,Z3107⟩,(R (R Z4749 u60 60) u76 76)⟩,⟨⟨(R u90 Z907 90),(R (R Z5720 u51 51) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2117 121),Z6909,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3445,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5253 u36 36) u51 51),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6060,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2478 u64 64),(R Z7253 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3763⟩,⟨⟨(R u65 Z421 65),(R Z5484 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6480,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u126 Z2816 126),Z7531,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4371 u93 93) u96 96)⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5620 u51 51) u96 96) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1928,Z6781,Z1928,Z1928⟩,(R u126 Z3202 126),(R (R Z4815 u76 76) u93 93)⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R Z5761 u109 109),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R Z2186 u122 122),Z6960,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3531,(R (R Z4982 u96 96) u107 107)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5280 u51 51) u107 107),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1393,Z6172,Z1393,Z1393⟩,⟨(R u121 Z2538 121),Z7338,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3868⟩,⟨⟨Z484,(R (R Z5525 u36 36) u93 93),Z484,Z484⟩,⟨Z1758,(R Z6568 u28 28),Z1758,Z1758⟩,⟨(R u56 (R u52 Z2897 52) 56),(R Z7596 u28 28),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,(R Z4471 u36 36)⟩,⟨⟨Z770,(R (R (R Z5645 u51 51) u60 60) u96 96),Z770,Z770⟩,⟨Z1969,Z6809,Z1969,Z1969⟩,Z3328,(R (R (R Z4836 u60 60) u76 76) u96 96)⟩,⟨⟨Z1083,(R (R Z5796 u50 50) u107 107),Z1083,Z1083⟩,⟨(R Z2264 u36 36),(R Z7031 u111 111),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3618,Z5014⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5424 u93 93),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u62 Z1520 62),Z6268,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2651,Z7407,Z2651,Z2651⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z551,(R (R Z5566 u50 50) u93 93),Z551,Z551⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6708 u111 111),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2958 121),Z7699,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4627 u50 50) u109 109)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5678 u36 36) u60 60) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),Z6855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3385,(R (R (R Z4871 u51 51) u76 76) u107 107)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5833 u60 60) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2348,Z7103,Z2348,Z2348⟩,Z3671,(R (R Z5042 u50 50) u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5209 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5858 u50 50) u60 60),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u62 Z2360 62),(R Z7133 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3691⟩,⟨⟨(R u7 Z302 7),(R (R Z5431 u36 36) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u63 Z1566 63),Z6305,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2661 u116 116),Z7423,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4027 u50 50) u76 76)⟩,⟨⟨Z561,(R (R Z5577 u51 51) u93 93),Z561,Z561⟩,⟨Z1851,Z6719,Z1851,Z1851⟩,⟨(R u121 Z2963 121),Z7714,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4675 u50 50) u51 51)⟩,⟨⟨(R u65 Z845 65),(R (R Z5691 u36 36) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2067,(R Z6882 u111 111),Z2067,Z2067⟩,Z3413,(R (R Z4879 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5235 u36 36) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),Z6008,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2415 63),Z7211,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3733⟩,⟨⟨(R u7 Z344 7),(R Z5465 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),Z6424,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2772,Z7457,Z2772,Z2772⟩,Z4215⟩,⟨⟨Z654,(R (R Z5606 u60 60) u96 96),Z654,Z654⟩,⟨Z1894,Z6749,Z1894,Z1894⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7850 u111 111),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R (R Z4776 u76 76) u109 109)⟩,⟨⟨Z917,(R Z5736 u60 60),Z917,Z917⟩,⟨Z2157,Z6919,Z2157,Z2157⟩,Z3458,(R Z4935 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5261,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1363 u28 28),Z6100,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2497,Z7267,Z2497,Z2497⟩,Z3808⟩,⟨⟨(R u65 Z431 65),(R (R Z5497 u50 50) u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1743,Z6497,Z1743,Z1743⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7568 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R (R Z4415 u60 60) u93 93)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5627 u51 51) u96 96) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1948,Z6789,Z1948,Z1948⟩,(R u63 Z3230 63),(R (R (R Z4821 u51 51) u76 76) u93 93)⟩,⟨⟨(R Z1044 u23 23),(R Z5768 u50 50),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2196,(R Z6979 u111 111),Z2196,Z2196⟩,Z3589,(R Z4991 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5288 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,Z6200,Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R Z7350 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3877⟩,⟨⟨Z514,(R (R Z5542 u93 93) u107 107),Z514,Z514⟩,⟨Z1763,(R Z6592 u111 111),Z1763,Z1763⟩,⟨(R u57 Z2937 57),Z7652,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4535 u51 51)⟩,⟨⟨Z777,(R (R Z5661 u36 36) u60 60),Z777,Z777⟩,⟨Z1975,Z6823,Z1975,Z1975⟩,Z3352,(R (R (R Z4843 u36 36) u50 50) u76 76)⟩,⟨⟨Z1102,(R (R Z5807 u51 51) u107 107),Z1102,Z1102⟩,⟨Z2280,Z7044,Z2280,Z2280⟩,Z3635,(R (R Z5023 u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5214 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5942 u111 111),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u62 Z2367 62),Z7147,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3710⟩,⟨⟨(R u7 Z308 7),(R Z5436 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6340 u111 111),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2729,Z7435,Z2729,Z2729⟩,(R Z4067 u93 93)⟩,⟨⟨Z599,(R (R Z5588 u36 36) u96 96),Z599,Z599⟩,⟨Z1859,Z6726,Z1859,Z1859⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7734 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z5698 u36 36) u51 51),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6892,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3422,(R (R Z4887 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5239 u96 96) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6032,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2454,Z7227,Z2454,Z2454⟩,Z3739⟩,⟨⟨(R u1 Z398 1),(R Z5471 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1700 65),Z6448,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7490,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4231 u50 50)⟩,⟨⟨Z677,(R (R Z5611 u50 50) u96 96),Z677,Z677⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z6754 u28 28),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u62 Z3192 62),(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R u20 Z971 20),(R Z5748 u60 60),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2166,(R Z6929 u111 111),Z2166,Z2166⟩,Z3472,(R Z4958 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5266 u60 60),Z141,Z141⟩,⟨Z1372,Z6120,Z1372,Z1372⟩,⟨(R Z2501 u111 111),(R Z7287 u111 111),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3827⟩,⟨⟨(R Z461 u26 26),(R (R (R Z5512 u93 93) u96 96) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1750,Z6512,Z1750,Z1750⟩,⟨(R u56 (R u52 Z2879 52) 56),(R Z7588 u28 28),(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R u7 Z716 7),(R (R Z5633 u51 51) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1954,Z6795,Z1954,Z1954⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u87 Z1053 87),(R (R Z5774 u50 50) u51 51),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2213,(R Z6992 u28 28),Z2213,Z2213⟩,Z3595,(R (R Z4996 u36 36) u50 50)⟩⟩,⟨⟨⟨Z268,(R Z5308 u60 60),Z268,Z268⟩,⟨(R Z1471 u61 61),Z6236,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2596,(R Z7389 u111 111),Z2596,Z2596⟩,Z3881⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z5549 u60 60) u93 93),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z6644 u111 111),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R u57 Z2945 57),(R Z7657 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4567 u50 50)⟩,⟨⟨Z783,(R (R Z5666 u36 36) u50 50),Z783,Z783⟩,⟨(R u7 Z1986 7),(R Z6836 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3372,(R Z4849 u76 76)⟩,⟨⟨Z1109,(R (R Z5818 u51 51) u109 109),Z1109,Z1109⟩,⟨Z2310,Z7071,Z2310,Z2310⟩,Z3644,(R (R Z5030 u50 50) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5224 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5968,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u126 Z2390 126),Z7179,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3716⟩,⟨⟨(R u7 Z336 7),(R (R Z5441 u60 60) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1659,Z6360,Z1659,Z1659⟩,⟨(R Z2743 u61 61),Z7439,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R Z4099 u50 50)⟩,⟨⟨Z623,(R (R (R Z5592 u36 36) u50 50) u96 96),Z623,Z623⟩,⟨(R Z1868 u116 116),Z6733,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z3048 121),Z7775,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R u90 Z895 90),Z5710,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u57 Z2095 57),Z6903,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430,(R (R Z4894 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5247 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1316 90),Z6052,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2472,Z7244,Z2472,Z2472⟩,Z3758⟩,⟨⟨Z410,(R Z5481 u109 109),Z410,Z410⟩,⟨Z1706,Z6468,Z1706,Z1706⟩,⟨(R u126 Z2806 126),(R Z7512 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4335 u107 107)⟩,⟨⟨Z687,(R (R (R Z5617 u96 96) u107 107) u109 109),Z687,Z687⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z6776 u111 111),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R u126 Z3197 126),(R (R Z4808 u51 51) u76 76)⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R (R Z5756 u51 51) u107 107),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2180,Z6942,Z2180,Z2180⟩,Z3524,(R (R Z4973 u50 50) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5275 u60 60),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1389,Z6148,Z1389,Z1389⟩,⟨(R Z2505 u111 111),(R Z7322 u28 28),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3854⟩,⟨⟨Z473,(R (R (R Z5516 u51 51) u93 93) u96 96),Z473,Z473⟩,⟨Z1755,Z6532,Z1755,Z1755⟩,⟨(R u56 Z2888 56),(R Z7592 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4447 u50 50) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R Z5639 u50 50) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1961,Z6805,Z1961,Z1961⟩,Z3318,(R (R (R Z4832 u50 50) u76 76) u96 96)⟩,⟨⟨Z1077,(R (R (R Z5790 u50 50) u107 107) u109 109),Z1077,Z1077⟩,⟨Z2246,(R Z7024 u111 111),Z2246,Z2246⟩,Z3615,(R Z5004 u109 109)⟩⟩,⟨⟨⟨Z291,(R Z5421 u93 93),Z291,Z291⟩,⟨(R u62 Z1510 62),Z6252,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7400,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3886⟩,⟨⟨Z547,(R (R (R Z5561 u51 51) u93 93) u109 109),Z547,Z547⟩,⟨Z1794,(R Z6677 u111 111),Z1794,Z1794⟩,⟨(R u121 Z2955 121),(R Z7688 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4607 u107 107)⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R Z5674 u36 36) u50 50) u107 107),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R u7 Z1993 7),Z6849,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3380,(R (R Z4863 u51 51) u76 76)⟩,⟨⟨Z1118,(R (R (R Z5826 u50 50) u60 60) u109 109),Z1118,Z1118⟩,⟨(R Z2319 u61 61),Z7096,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3661,(R Z5036 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5228 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u56 Z1197 56),Z5984,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2402,Z7198,Z2402,Z2402⟩,Z3725⟩,⟨⟨(R u7 Z340 7),(R Z5455 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1675 1),Z6404,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2764,(R Z7444 u28 28),Z2764,Z2764⟩,(R Z4197 u93 93)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5598 u96 96),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1879,(R Z6738 u28 28),Z1879,Z1879⟩,⟨Z3116,(R Z7788 u111 111),Z3116,Z3116⟩,(R Z4769 u76 76)⟩,⟨⟨(R u90 Z908 90),(R (R Z5723 u60 60) u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2119 121),Z6911,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3451,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5256 u36 36) u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6068,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2480 u64 64),Z7258,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3764⟩,⟨⟨(R u65 Z422 65),(R (R Z5486 u60 60) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z6484 u111 111),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u126 Z2818 126),Z7535,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4379 u93 93)⟩,⟨⟨(R Z701 u94 94),(R (R Z5621 u96 96) u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1930,Z6782,Z1930,Z1930⟩,(R u126 Z3207 126),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R u52 (R u20 Z986 20) 52),(R (R Z5762 u50 50) u109 109),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z2187 u122 122),(R Z6961 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3533,(R (R Z4983 u96 96) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5283 u60 60) u107 107),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1424 90),Z6176,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2541 121),Z7342,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3873⟩,⟨⟨(R u90 Z485 90),(R (R (R Z5526 u36 36) u50 50) u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1759,Z6572,Z1759,Z1759⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7602 u111 111),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4475 u36 36)⟩,⟨⟨Z771,(R (R Z5648 u60 60) u96 96),Z771,Z771⟩,⟨Z1971,Z6814,Z1971,Z1971⟩,Z3333,(R (R Z4839 u36 36) u76 76)⟩,⟨⟨Z1088,(R (R Z5797 u51 51) u107 107),Z1088,Z1088⟩,⟨(R (R Z2266 u36 36) u60 60),Z7038,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3619,(R Z5016 u51 51)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5425 u50 50) u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1553,Z6272,Z1553,Z1553⟩,⟨Z2655,(R Z7408 u111 111),Z2655,Z2655⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨Z553,(R (R Z5567 u51 51) u93 93),Z553,Z553⟩,⟨Z1845,Z6713,Z1845,Z1845⟩,⟨(R u121 Z2959 121),Z7700,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4631 u51 51) u109 109)⟩,⟨⟨(R u1 Z828 1),(R (R Z5680 u36 36) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2030,Z6857,Z2030,Z2030⟩,Z3386,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5838 u50 50) u51 51),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u62 Z2351 62),Z7112,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3675,(R Z5047 u51 51)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20839 ok20839)
